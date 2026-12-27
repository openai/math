module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Split tori and descent

Here quotient means group-scheme quotient as in FpqcExact.
If X→Y is a quotient by a split torus, then it's surjective on points over rings
with trivial Picard group. This uses triviality (up to coboundary) of unit cocycles on
faithfully flat covers of such rings, itself from concrete module descent
(`isBaseChange_comodule` of AffineDescent).
We also use descent of affineness to see tori are affine and quotients by tori affine maps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open scoped TensorProduct
open CommRing

/-- A multiplicative descent cocycle on a ring map R→S. -/
structure UnitCocycle (R S : Type) [CommRing R] [CommRing S] [Algebra R S] where
  c {T : Type} [CommRing T] [Algebra R T] (i j : S →ₐ[R] T) : T
  self {T : Type} [CommRing T] [Algebra R T] (i : S →ₐ[R] T) : c i i = 1
  trans {T : Type} [CommRing T] [Algebra R T] (i j k : S →ₐ[R] T) : c i j * c j k = c i k
  map {T U : Type} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
    (i j : S →ₐ[R] T) (f : T →ₐ[R] U) :
    f (c i j) = c (f.comp i) (f.comp j)

namespace UnitCocycle

variable [Algebra R S] [Algebra R T] [Algebra R U]
variable (g : UnitCocycle R S)

def opp : UnitCocycle R S where
  c i j := g.c j i
  self := g.self
  trans _ _ _ := (mul_comm ..).trans (g.trans ..)
  map _ _ _ := g.map ..

open Algebra.TensorProduct (includeLeft includeRight)

def δ : S →ₗ[S] S ⊗[R] S :=
  LinearMap.toSpanSingleton S _ (g.c includeLeft includeRight)

lemma δ_formula (x : S) :
    g.δ x = (includeLeft : S →ₐ[R] S ⊗[R] S) x * g.c includeLeft includeRight :=
  Algebra.smul_def _ _

def fill (i j : S →ₐ[R] T) : S ⊗[R] S →ₐ[R] T :=
  Algebra.TensorProduct.lift i j (fun _ _ => Commute.all _ _)

@[simp] lemma fill_left (i j : S →ₐ[R] T) : (fill i j).comp includeLeft = i :=
  Algebra.TensorProduct.lift_comp_includeLeft ..

@[simp] lemma fill_right (i j : S →ₐ[R] T) : (fill i j).comp includeRight = j := by
  ext; simp [fill]

lemma fill_δ (x : S) (i j : S →ₐ[R] T) : fill i j (g.δ x) = i x * g.c i j := by
  rw [δ_formula, map_mul, g.map, fill_left, fill_right]
  exact congrArg (· * g.c i j) (DFunLike.congr_fun (fill_left i j) x)

lemma injective : Function.Injective g.δ :=
  Function.LeftInverse.injective (g := fill (.id R S) (.id R S)) (fun x => by
    rw [fill_δ, g.self, mul_one]; rfl)

lemma coassoc (x : S) :
    (g.δ.restrictScalars R).baseChange S (g.δ x) =
      (TensorProduct.mk R S S 1).baseChange S (g.δ x) := by
  let i : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := includeLeft
  let r : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) := includeRight
  let j := r.comp includeLeft
  let k := r.comp includeRight
  have hmul (a : S) (t : S ⊗[R] S) : a ⊗ₜ[R] t = i a * r t := by
    change _ = (a ⊗ₜ[R] 1) * (1 ⊗ₜ[R] t)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have lhs y : (g.δ.restrictScalars R).baseChange S y = fill i j y * g.c j k := by
    induction y with
    | add y z hy hz => rw [map_add, hy,hz,map_add,add_mul]
    | tmul a b =>
      rw [LinearMap.baseChange_tmul]
      change a ⊗ₜ[R] g.δ b = (i a * j b) * _
      rw [hmul, δ_formula, map_mul, g.map, mul_assoc]; rfl
  have rhs y : (TensorProduct.mk R S S 1).baseChange S y = fill i k y := by
    induction y with
    | add y z hy hz => rw [map_add, hy,hz,map_add]
    | tmul a b => rw [LinearMap.baseChange_tmul, hmul]; rfl
  rw [lhs, rhs, fill_δ, fill_δ, mul_assoc, g.trans]

/-- The invariant submodule (descended line in the faithfully flat case). -/
def fixed : Submodule R S :=
  (g.δ.restrictScalars R).eqLocus (TensorProduct.mk R S S 1)

lemma fixed_eq {x : S} (hx : x ∈ g.fixed) (i j : S →ₐ[R] T) :
    i x * g.c i j = j x := by
  have he : g.δ x = (includeRight : S →ₐ[R] S ⊗[R] S) x := hx
  rw [← fill_δ, he]
  exact DFunLike.congr_fun (fill_right i j) x

variable [Module.FaithfullyFlat R S]

lemma isBaseChange : IsBaseChange S g.fixed.subtype :=
  isBaseChange_comodule _ g.injective g.coassoc

lemma top_mul : ⊤ * g.fixed = ⊤ := by
  have surj : Function.Surjective (g.fixed.subtype.liftBaseChange S) := g.isBaseChange.2
  refine top_unique (fun x hx => ?_)
  clear hx
  obtain ⟨y,rfl⟩ := surj x
  induction y with
  | add y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | tmul a b =>
    rw [LinearMap.liftBaseChange_tmul]
    exact Submodule.mul_mem_mul Submodule.mem_top b.2

lemma submodule_one (M : Submodule R S) (hl : M ≤ 1) (ht : ⊤ * M = ⊤) : M = 1 := by
  let I : Ideal R := M.comap (Algebra.linearMap R S)
  let J := I.map (algebraMap R S)
  have le : ⊤ ≤ J.restrictScalars R := by
    rw [← ht, Submodule.mul_le]
    intro x _ y hy
    rw [Submodule.one_eq_range] at hl
    obtain ⟨r,rfl⟩ := hl hy
    exact J.mul_mem_left x (Ideal.mem_map_of_mem _ (show r ∈ I from hy))
  have h : (1:R) ∈ I := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) I]
    exact le Submodule.mem_top
  change algebraMap R S 1 ∈ M at h
  rw [map_one] at h
  exact le_antisymm hl (Submodule.one_le.mpr h)

lemma mul_opp : g.fixed * g.opp.fixed = 1 := by
  apply submodule_one
  · rw [Submodule.mul_le, Submodule.one_eq_range]
    intro a ha b hb
    apply (Algebra.IsEffective.of_faithfullyFlat R S (a*b)).mp
    rw [Algebra.TensorProduct.includeLeftSubRight_apply]
    apply sub_eq_zero.mpr
    let i : S →ₐ[R] S ⊗[R] S := includeLeft
    let j : S →ₐ[R] S ⊗[R] S := includeRight
    change i (a*b) = j (a*b)
    have h : j b * g.c i j = i b := g.opp.fixed_eq hb j i
    rw [map_mul, map_mul, ← h, ← g.fixed_eq ha i j, mul_assoc, mul_comm (j b)]
  · rw [← mul_assoc, top_mul, top_mul]

def fixedUnit : (Submodule R S)ˣ :=
  ⟨_,_,g.mul_opp,(mul_comm ..).trans g.mul_opp⟩

/-- Triviality, up to coboundary, of unit cocycles when every invertible module on the base is free. -/
lemma coboundary [Subsingleton (Pic R)] :
    ∃ x : Sˣ, ∀ {T} [CommRing T] [Algebra R T] (i j : S →ₐ[R] T), i x * g.c i j = j x := by
  obtain ⟨x,hx⟩ := (Submodule.mulExact_unitsMap_spanSingleton_unitsToPic R S g.fixedUnit).mp
    (Subsingleton.elim ..)
  have he : Submodule.span R {(x : S)} = g.fixed := congrArg Units.val hx
  have hm : (x : S) ∈ g.fixed := he ▸ Submodule.subset_span rfl
  exact ⟨x,fun i j => g.fixed_eq hm i j⟩

end UnitCocycle

namespace GS

/-- A Čech one-cocycle for Spec S→Spec R. -/
structure Cech (G : GS R) (S : Type) [CommRing S] [Algebra R S] where
  c {T : Type} [CommRing T] [Algebra R T] (i j : S →ₐ[R] T) : G.pts T
  trans {T : Type} [CommRing T] [Algebra R T] (i j k : S →ₐ[R] T) :
    c i j + c j k = c i k
  map {T U : Type} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
    (i j : S →ₐ[R] T) (f : T →ₐ[R] U) :
    G.mapPts f (c i j) = c (f.comp i) (f.comp j)

namespace Cech

variable {G H : GS R} [Algebra R S] [Algebra R T]

lemma self (g : Cech G S) (i : S →ₐ[R] T) : g.c i i = 0 := by simpa using g.trans i i i

def push (g : Cech G S) (f : G ⟶ H) : Cech H S where
  c i j := f.onPts _ (g.c i j)
  trans i j k := by rw [← map_add, g.trans]
  map i j k := by rw [← f.onPts_mapPts, g.map]

def Coboundary (g : Cech G S) : Prop :=
  ∃ x, ∀ {T} [CommRing T] [Algebra R T] (i j : S →ₐ[R] T),
    G.mapPts i x + g.c i j = G.mapPts j x

lemma of_iso (g : Cech G S) (e : G ≅ H) (h : (g.push e.hom).Coboundary) : g.Coboundary := by
  obtain ⟨x,hx⟩ := h
  refine ⟨e.inv.onPts S x,?_⟩
  intro T _ _ i j
  have eq : e.inv.onPts T ((g.push e.hom).c i j) = g.c i j :=
    congr($(e.hom_inv_id).app (algebraMap R T) (g.c i j))
  rw [← e.inv.onPts_mapPts, ← e.inv.onPts_mapPts, ← eq, ← map_add, hx]

lemma of_pi {ι : Type} [Finite ι] {J : ι → GS R} (g : Cech (pi J) S)
    (h : ∀ i, (g.push (piπ J i)).Coboundary) : g.Coboundary := by
  choose x hx using h
  exact ⟨x, fun i j => funext (fun k => hx k i j)⟩

private abbrev gmVal (x : (Gm R).pts T) : T := (Additive.toMul x : Tˣ).val

variable [Module.FaithfullyFlat R S] [Subsingleton (Pic R)]

lemma gm (g : Cech (Gm R) S) : g.Coboundary := by
  let u : UnitCocycle R S :=
    { c := fun i j => gmVal (g.c i j)
      self := fun i => congrArg gmVal (g.self i)
      trans := fun i j k => congrArg gmVal (g.trans i j k)
      map := fun i j f => congrArg gmVal (g.map i j f) }
  obtain ⟨x,hx⟩ := u.coboundary
  exact ⟨Additive.ofMul x, fun i j => Additive.toMul.injective (Units.ext (hx i j))⟩

lemma split (h : G.Split) (g : Cech G S) : g.Coboundary := by
  obtain ⟨_,⟨e⟩⟩ := h
  exact g.of_iso e (of_pi _ (fun _ => gm _))

end Cech

variable {D G H : GS R} {i : D ⟶ G} {p : G ⟶ H}

namespace FpqcExact

variable (h : FpqcExact i p)
include h

lemma exists_cech [Algebra R S] (x : G.pts S) (y : H.pts R)
    (e : p.onPts S x = H.extend R S y) :
    ∃ g : Cech D S, ∀ {T} [CommRing T] [Algebra R T] (a b : S →ₐ[R] T),
      i.onPts T (g.c a b) = G.mapPts b x - G.mapPts a x := by
  have ex {T} [CommRing T] [Algebra R T] (a b : S →ₐ[R] T) :
      ∃ z, i.onPts T z = G.mapPts b x - G.mapPts a x := by
    apply (h.exact _ _).mp
    change p.onPts T _ = 0
    rw [map_sub, p.onPts_mapPts, p.onPts_mapPts, e, mapPts_extend, mapPts_extend, sub_self]
  choose c hc using @ex
  refine ⟨⟨c,?_,?_⟩,hc⟩
  · intro T _ _ a b d
    apply h.injective (algebraMap R T)
    change i.onPts T _ = i.onPts T _
    rw [map_add, hc, hc, hc]; abel
  · intro T U _ _ _ _ a b f
    apply h.injective (algebraMap R U)
    change i.onPts U _ = i.onPts U _
    rw [hc, i.onPts_mapPts, hc, map_sub, mapPts_mapPts, mapPts_mapPts]

lemma descends_lift [Algebra R S] (ff : (algebraMap R S).FaithfullyFlat)
    (x : G.pts S) (y : H.pts R) (e : p.onPts S x = H.extend R S y)
    (cob : ∀ g : Cech D S, g.Coboundary) : ∃ z, p.onPts R z = y := by
  obtain ⟨g,hg⟩ := h.exists_cech x y e
  obtain ⟨t,ht⟩ := cob g
  have eq {T} [CommRing T] [Algebra R T] (a b : S →ₐ[R] T) :
      G.mapPts a (x - i.onPts S t) = G.mapPts b (x - i.onPts S t) := by
    rw [map_sub,map_sub, ← i.onPts_mapPts, ← i.onPts_mapPts, ← ht a b, map_add, hg]; abel
  obtain ⟨z,hz⟩ := Sch.descend_ff (X := G.space) (f := algebraMap R R)
    ff (g := algebraMap R S) rfl (x - i.onPts S t) (by
      intro T _ k a b ha hb _
      algebraize [k]
      exact eq ⟨a,DFunLike.congr_fun ha⟩ ⟨b,DFunLike.congr_fun hb⟩)
  refine ⟨z,H.map_injective_ff ff (g := algebraMap R S) rfl ?_⟩
  have zero : p.onPts S (i.onPts S t) = 0 := (h.exact _ _).mpr ⟨t,rfl⟩
  change G.map (algebraMap R S) (g := algebraMap R S) rfl z = x - i.onPts S t at hz
  rw [NatHom.onPts, ← p.naturality, hz]
  change p.onPts S _ = H.extend R S y
  rw [map_sub, e, zero, sub_zero]

lemma surjective_of_coboundary (cob : ∀ (S : Type) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (g : Cech D S), g.Coboundary) :
    Function.Surjective (p.onPts R) := by
  intro y
  obtain ⟨S,_,a,ha,x,e⟩ := h.fpqcEpi (f := algebraMap R R) y
  algebraize [a]
  have := RingHom.faithfullyFlat_algebraMap_iff.mp (show (algebraMap R S).FaithfullyFlat from ha)
  exact h.descends_lift (S := S) ha x y e (cob S)

lemma surjective_of_split (a : R →+* S) [Subsingleton (Pic S)]
    (hd : (D.bc a).Split) : Function.Surjective (p.app a) :=
  (h.bc a).surjective_of_coboundary (fun _ _ _ _ => Cech.split hd)

end FpqcExact

lemma SmoothExact.surjective_split {K : Type} [Field K] {D G H : GS K} [d : D.IsSplitTorus]
    {i : D ⟶ G} {p : G ⟶ H} (h : SmoothExact i p) (a : K →+* S)
    [Subsingleton (Pic S)] : Function.Surjective (p.app a) :=
  h.fpqc.surjective_of_split a (d.split.bc a)

/-! ## Affineness of tori -/

private lemma affine_iso (e : G ≅ H) (h : IsAffineHom H.scheme.hom) :
    IsAffineHom G.scheme.hom :=
  (Sch.prop_model_iff (@IsAffineHom) (modelOfIso e H.model) G.model).mp h

lemma Split.affine (h : G.Split) : IsAffineHom G.scheme.hom := by
  obtain ⟨n,⟨e⟩⟩ := h
  apply affine_iso e
  refine pi_property (fun G => IsAffineHom G.scheme.hom) affine_iso ?_ ?_ _ ?_
  · apply (Sch.prop_model_iff (@IsAffineHom) (Sch.trivialModel R) (trivial R).model).mp
    change IsAffineHom (𝟙 (Spec (.of R)))
    infer_instance
  · intro G H _ _
    apply (Sch.prop_model_iff (@IsAffineHom) (Sch.prodModel G.model H.model)
      (G.prod H).model).mp
    change IsAffineHom (pullback.fst G.scheme.hom H.scheme.hom ≫ G.scheme.hom)
    have : IsAffineHom (pullback.fst G.scheme.hom H.scheme.hom) :=
      MorphismProperty.pullback_fst _ _ inferInstance
    infer_instance
  · intro i
    have := Gm.isAffine (R := R)
    exact inferInstanceAs (IsAffineHom (Gm R).scheme.hom)

section

variable {K : Type} [Field K]

lemma IsTorus.affine (D : GS K) [d : D.IsTorus] : IsAffineHom D.scheme.hom :=
  let a := algebraMap K (AlgebraicClosure K)
  Sch.descend_hom (@IsAffineHom) (X := D.space) (ff_field a)
    (d.geometric_split a).affine

lemma IsTorus.isAffine (D : GS K) [D.IsTorus] : IsAffine D.scheme.left :=
  letI := IsTorus.affine D
  isAffine_of_isAffineHom D.scheme.hom

lemma SmoothExact.affine {D G H : GS K} [D.IsTorus] {i : D ⟶ G} {p : G ⟶ H}
    (h : SmoothExact i p) : IsAffineHom p.scheme.left :=
  h.fpqc.prop (@IsAffineHom) (IsTorus.affine D)

end
end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

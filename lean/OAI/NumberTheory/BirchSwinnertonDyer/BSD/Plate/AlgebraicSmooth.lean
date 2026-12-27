module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DeRham

/-!
# Passage to smooth forms

For empty boundary. Holomorphic forms include in smooth forms.
Algebraic forms map to smooth forms on each complex fiber.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}

namespace Boundary

variable {D : Boundary X} {r : R →+* ℂ} {x : X.space.pt r} {α : X.Raw}

lemma Valid.good_slice_inner (h : D.Valid (.hol r) α x) (hx : ⟨r,x⟩ ∈ D.Inner) :
    (X.space.scene r).Good (X.slice r α) x :=
  (X.fresh_iff r _ _).mp (h.fresh hx)

lemma Valid.good_slice (h : (none X).Valid (.hol r) α x) :
    (X.space.scene r).Good (X.slice r α) x :=
  h.good_slice_inner (mem_inner_none _)

lemma Valid.good_slice_alg (h : (none X).Valid .alg α ⟨r,x⟩) :
    (X.space.scene r).Good (X.slice r α) x :=
  h.of_alg.good_slice

end Boundary

namespace QP

variable (X)
variable (r : R →+* ℂ)

/-! ## Holomorphic to smooth -/

lemma slice_null (x : X.space.pt r) (a : (View.hol r).Paper X) :
    ((Boundary.none X).pre (.hol r)).Null a x ↔
      (X.space.scene r).pre.Null (X.slice r a.un) x := by
  change X.Match _ _ _ ↔ (X.space.scene r).Agree _ _ _
  rw [Boundary.punct_none, ← map_zero (X.slice r)]
  exact X.thread_match r x _ _

lemma slice_isMap :
    ((Boundary.none X).pre (.hol r)).IsMap (CMap.id _) (X.space.scene r).pre 0
      (fun a => X.slice r a.un) :=
  .mk₀ (fun _ _ => Boundary.Valid.good_slice)
    (fun x a => (X.slice_null r x a).mp)
    (fun _ _ => map_add (X.slice r) _ _)
    (fun _ _ => X.slice_part r _ _)
    (by
      intro x a _
      change (X.space.scene r).pre.Rel x ((X.space.scene r).d (X.slice r a.un))
        (X.slice r (X.d a.un))
      rw [slice_d])

/-- Inclusion into smooth forms. -/
def holSmooth :
    ((Boundary.none X).forms (.hol r)).Hom (X.space.scene r).deRham :=
  (X.slice_isMap r).map

lemma holSmooth_injective : (X.holSmooth r).Injective :=
  fun x => (X.slice_isMap r).map_injective x (fun a _ => (X.slice_null r x a).mpr)

lemma holSmooth_germ {x α} (ha : (Boundary.none X).Valid (.hol r) α x) :
    X.holSmooth r x ((Boundary.none X).germ (.hol r) x α) =
      (X.space.scene r).germ x (X.slice r α) :=
  (X.slice_isMap r).map_germ x ha.pre_good

lemma holSmooth_linear : (X.holSmooth r).Linear ℂ := by
  intro x c a
  obtain ⟨α,ha,rfl⟩ := (Boundary.none X).exists_germ (.hol r) a
  change X.holSmooth r x (c • (Boundary.none X).germ (.hol r) x α) = _
  erw [← ha.germ_smul c, X.holSmooth_germ r (ha.smul (View.Reg.val (v := .hol r) c)),
    X.holSmooth_germ r ha]
  exact (X.space.scene r).pre.germ_smul ha.good_slice c

lemma holSmooth_mul (x a b) :
    X.holSmooth r x ((Boundary.none X).mul (.hol r) x a b) =
      (X.space.scene r).deRhamCup x (X.holSmooth r x a) (X.holSmooth r x b) := by
  obtain ⟨_,ha,rfl⟩ := (Boundary.none X).exists_germ (.hol r) a
  obtain ⟨_,hb,rfl⟩ := (Boundary.none X).exists_germ (.hol r) b
  rw [ha.mul_germ hb, X.holSmooth_germ r (ha.mul hb),
    X.holSmooth_germ r ha, X.holSmooth_germ r hb,
    Stage.deRhamCup_germ _ ha.good_slice hb.good_slice, map_mul]

lemma holSmooth_one (x) :
    X.holSmooth r x ((Boundary.none X).one (.hol r) x) = (X.space.scene r).germ x 1 := by
  rw [Boundary.one_apply, X.holSmooth_germ r .one, map_one]

lemma holSmooth_sec (α) (ha) :
    (X.holSmooth r).Γ ((Boundary.none X).sec (.hol r) α ha) =
      (X.space.scene r).dRToΓ ⟨X.slice r α, fun x => (ha x).good_slice⟩ :=
  Sheaf.Γ.ext fun x => X.holSmooth_germ r (ha x)

variable {X} in
lemma holSmooth_naturality (u : X ⟶ Y) :
    (X.holSmooth r).comp
        ((Boundary.none X).formsPull _ (.hol r) u ((Boundary.none X).mapsTo_none u)) =
      ((X.space.scene r).deRhamPull _ (u.hom.hol_app r).smooth).comp (Y.holSmooth r) := by
  have h := (Boundary.none X).actsPull _ (.hol r) u ((Boundary.none X).mapsTo_none u)
  ext x b
  obtain ⟨β,hb,rfl⟩ := (Boundary.none Y).exists_germ (.hol r) b
  change X.holSmooth r x ((Boundary.none X).formsPull _ (.hol r) u _ x _) =
    (X.space.scene r).deRhamPull _ (u.hom.hol_app r).smooth x
      (Y.holSmooth r _ _)
  erw [h.germ hb, X.holSmooth_germ r (h.valid hb), Y.holSmooth_germ r hb,
    Stage.deRhamPull_germ _ _ (u.hom.hol_app r).smooth hb.good_slice, slice_raw]

/-! ## Algebraic to smooth -/

/-- Passage to smooth forms on a fiber. -/
def algSmooth : ((Boundary.none X).forms .alg).Map (X.fiberAll r) (X.space.scene r).deRham :=
  (X.holSmooth r).comp ((Boundary.none X).formsHol r)

lemma algSmooth_semilinear : (X.algSmooth r).Semilinear r :=
  Sheaf.Map.Semilinear.comp (X.holSmooth_linear r) ((Boundary.none X).formsHol_semilinear r)

lemma algSmooth_germ {x α} (ha : (Boundary.none X).Valid .alg α ⟨r,x⟩) :
    X.algSmooth r x ((Boundary.none X).germ .alg ⟨r,x⟩ α) =
      (X.space.scene r).germ x (X.slice r α) := by
  change X.holSmooth r x ((Boundary.none X).formsHol r x _) = _
  erw [((Boundary.none X).actsHol r).germ ha]
  exact X.holSmooth_germ r ha.of_alg

lemma algSmooth_sec (α) (ha) :
    (X.algSmooth r).Γ ((Boundary.none X).sec .alg α ha) =
      (X.space.scene r).dRToΓ ⟨X.slice r α, fun x => (ha ⟨_,x⟩).good_slice_alg⟩ :=
  Sheaf.Γ.ext fun x => X.algSmooth_germ r (ha ⟨_,x⟩)

lemma algSmooth_mul (x a b) :
    X.algSmooth r x ((Boundary.none X).mul .alg ⟨r,x⟩ a b) =
      (X.space.scene r).deRhamCup x (X.algSmooth r x a) (X.algSmooth r x b) := by
  change X.holSmooth r x ((Boundary.none X).formsHol r x _) = _
  erw [((Boundary.none X).actsHol r).mul, X.holSmooth_mul]
  rfl

lemma algSmooth_one (x) :
    X.algSmooth r x ((Boundary.none X).one .alg ⟨r,x⟩) = (X.space.scene r).germ x 1 := by
  rw [Boundary.one_apply, X.algSmooth_germ r .one, map_one]

variable {X} in
lemma algSmooth_naturality (u : X ⟶ Y) :
    (X.algSmooth r).comp
        ((Boundary.none X).formsPull _ .alg u ((Boundary.none X).mapsTo_none u)) =
      ((X.space.scene r).deRhamPull _ (u.hom.hol_app r).smooth).comp (Y.algSmooth r) := by
  have h := congrArg ((X.holSmooth r).comp)
    ((Boundary.none X).formsHol_naturality r u ((Boundary.none X).mapsTo_none u))
  have k := congrArg (fun l => Sheaf.Map.comp l ((Boundary.none Y).formsHol r))
    (holSmooth_naturality r u)
  exact h.trans k

end QP

/-! ## Characterization by functions -/

namespace Boundary

variable (X) (v : View R)

/-- The ordinary de Rham complex is generated locally as a differential
ring by functions. -/
lemma ordinary_induct {x : v.site X}
    (P : ((none X).forms v).stalk x → Prop)
    (fn : ∀ {f}, v.Reg f x → P ((none X).germ v x (X.fn f)))
    (add : ∀ {a b}, P a → P b → P (a+b))
    (mul : ∀ {a b}, P a → P b → P ((none X).mul v x a b))
    (d : ∀ {a}, P a → P ((((none X).forms v).stalk x).d a)) (a) : P a := by
  obtain ⟨α,ha,rfl⟩ := (none X).exists_germ v a
  refine (ha.induct_none (fun β => (none X).Valid v β x ∧ P ((none X).germ v x β))
    (fun hf => ⟨.fn hf,fn hf⟩) ?_ ?_ ?_).2
  · rintro _ _ ⟨h,p⟩ ⟨k,q⟩
    exact ⟨h.add k,(h.germ_add k).symm ▸ add p q⟩
  · rintro f _ hf ⟨h,p⟩
    refine ⟨(Valid.df hf).mul h,?_⟩
    rw [← (Valid.df hf).mul_germ h, ← QP.d_fn, ← (Valid.fn hf).d_germ]
    exact mul (d (fn hf)) p
  · rintro _ _ ⟨h,p⟩ e
    rw [← punct_none] at e
    exact ⟨h.congr e,((none X).germ_congr v e).symm ▸ p⟩

variable {X v}
variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V]
variable {M : Stage W} {N : Stage V}
variable {p : CMap W (v.site X)}

/-- A comparison to smooth forms along a map of spaces fits if it is
multiplicative and on functions given by composition. -/
structure Fits (g : ((none X).forms v).Map p M.deRham) : Prop where
  mul (y a b) : g y ((none X).mul v (p y) a b) = M.deRhamCup y (g y a) (g y b)
  fn (y f) (hf : v.Reg f (p y)) :
    M.Good (M.fn (fun t => f (v.atPt (p t)))) y ∧
    g y ((none X).germ v (p y) (X.fn f)) =
      M.germ y (M.fn (fun t => f (v.atPt (p t))))

namespace Fits

variable {g g' : ((none X).forms v).Map p M.deRham}

lemma eq (h : Fits g) (k : Fits g') : g = g' := by
  ext y b
  refine ordinary_induct X v (fun a => g y a = g' y a) ?_ ?_ ?_ ?_ b
  · exact fun hf => (h.fn _ _ hf).2.trans (k.fn _ _ hf).2.symm
  · intro a b e s
    rw [map_add, map_add, e, s]
  · intro a b e s
    rw [h.mul, k.mul, e, s]
  · intro a e
    rw [← DG.Hom.d_apply₀, ← DG.Hom.d_apply₀, e]

lemma rebase (h : Fits g) {p'} (e : p = p') : Fits (g.rebase e) := by subst p'; exact h

lemma pull (h : Fits g) {i : V → W} (hi : N.Smooth M i) :
    Fits ((N.deRhamPull M hi).comp g) where
  mul y a b := by
    change N.deRhamPull M hi y (g (i y) _) = _
    erw [h.mul, N.deRhamPull_cup]
    rfl
  fn y f hf := by
    obtain ⟨k,e⟩ := h.fn (i y) f hf
    have l := k.pull (hi y)
    rw [Stage.pull_fn] at l
    refine ⟨l,?_⟩
    change N.deRhamPull M hi y (g (i y) _) = _
    erw [e, N.deRhamPull_germ M hi k, Stage.pull_fn]

lemma bc (a : R →+* S) {q : CMap W (X.bc a).space.All}
    {u : ((none (X.bc a)).forms .alg).Map q M.deRham} (h : Fits u) :
    Fits (u.comp ((none X).formsBC a)) where
  mul y _ _ := (congrArg (u y) (((none X).actsBC a).mul _ _ _)).trans (h.mul _ _ _)
  fn y _ hf :=
    let k := h.fn y _ (Sch.AlgAt.proj a hf)
    ⟨k.1, (congrArg (u y) (((none X).actsBC a).germ (.fn hf))).trans k.2⟩

end Fits
end Boundary

namespace QP
variable (X)
variable (r : R →+* ℂ)

lemma fits_holSmooth : Boundary.Fits (X.holSmooth r) where
  mul := X.holSmooth_mul r
  fn _ _ hf :=
    let h := Boundary.Valid.fn (D := .none X) hf
    ⟨h.good_slice,X.holSmooth_germ r h⟩

lemma fits_algSmooth : Boundary.Fits (X.algSmooth r) where
  mul := X.algSmooth_mul r
  fn _ _ hf :=
    let h := Boundary.Valid.fn (D := .none X) hf
    ⟨h.good_slice_alg,X.algSmooth_germ r h⟩

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer

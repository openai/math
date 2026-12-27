module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Weir
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Ell

/-! # The pointwise readout, and some lemmas on functions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false
open Cross Pin AlgebraicGeometry _root_.Topology Topology Hodge Function Drop

section
variable {R : Type} [CommRing R] {K L : Type} [Field K] [Field L] {Y B : QP R}
  {f : Y ⟶ B} {i : R →+* K} {j : R →+* L}
  (v : K →+* L) (hv : v.comp i = j)

lemma map_inj : Injective (Y.space.map v hv) :=
  Y.space.map_injective_ff (by let := v.toAlgebra; exact inferInstanceAs (Module.FaithfullyFlat K L)) hv

lemma bij_tan_map_iff (x : Y.space.pt i) :
    Bijective (f.hom.tangent (Y.space.map v hv x)) ↔ Bijective (f.hom.tangent x) := by
  rw [← f.hom.tangentLocus_contains, ← f.hom.tangentLocus_contains,
    Sch.OpenSub.contains_map_local_iff]

end

section
variable {Y : QP ℚ}
variable {K L : Type} [Field K] [Field L] {i : ℚ →+* K} {j : ℚ →+* L}

lemma val_map {S T : Type} [CommRing S] [CommRing T] {i : ℚ →+* S} {j : ℚ →+* T}
    (g : Y ⟶ QP.ga ℚ) (v : S →+* T) (hv : v.comp i = j) (x : Y.space.pt i) :
    val g (Y.space.map v hv x) = v (val g x) :=
  g.hom.naturality v hv x

lemma read_eval_map (r : RatForm Y) (v : K →+* L) (hv : v.comp i = j)
    (x : Y.space.pt i) (u : Y.space.Tangent x) :
    r.eval _ (Y.space.tangentMap v hv rfl u) = v (r.eval x u) := by
  simp only [RatForm.eval,RatForm.coeff,dval,Sch.tangentMap_val,val_map,map_mul,map_div₀]
  rfl

end

abbrev iceK (p : Nat.Primes) := algebraMap ℚ (PadicAlgCl p)
abbrev noK (p : Nat.Primes) :=
  (algebraMap (PadicAlgCl p) (Cp p)).comp (iceK p)

variable {p : Nat.Primes} {B : Vista ℚ} {Y : QP ℚ}

local notation "K" => PadicAlgCl p
local notation "C" => Cp p

/-- Dual-exp readout of a sheet on a curve:
the cyclotomic-log coefficients agree with this differential
when tested on tangents at algebraic points (in a good open). -/
def Contains (s : Intake B (noK p)) (z : Gp p → Stack p B.emb Y) (r : RatForm Y) : Prop :=
  ∀ x : Y.space.pt (iceK p), Bijective (r.j.hom.tangent x) → val r.b x ≠ 0 →
    ∀ t, Strain (fun g => s.drip (z g) x t) (r.eval x t)

abbrev InkRing (p : Nat.Primes) (Y : QP ℚ) := (Y.space.bc (iceK p)).Func

variable {R : Type} [CommRing R] (i : PadicAlgCl p →+* R)

abbrev applies (x : Y.space.pt (i.comp (iceK p))) : InkRing p Y →+* R :=
  (Y.space.bc (iceK p)).eval (f := i) x

def ink (f : Y.bc (iceK p) ⟶ QP.ga K) : InkRing p Y :=
  (Y.space.bc (iceK p)).mkFunc (fun x => val f x) (fun _ _ _ => f.hom.naturality ..)

lemma applies_ink (x : Y.space.pt (i.comp (iceK p))) (f : Y.bc (iceK p) ⟶ QP.ga K) :
    applies i x (ink f) = val f (i := i) x :=
  Sch.eval_mkFunc ..

lemma applies_map (x : Y.space.pt (i.comp (iceK p))) (f : InkRing p Y)
    {S : Type} [CommRing S] (v : R →+* S) {j : K →+* S} (hv : v.comp i = j) :
    applies j (Y.space.map v (Subsingleton.elim ..) x) f = v (applies i x f) :=
  Sch.eval_map_apply (X := Y.space.bc (iceK p)) v hv x f

lemma applies_cst (x : Y.space.pt (i.comp (iceK p))) (c : K) :
    applies i x (algebraMap _ _ c) = i c :=
  Sch.eval_algebraMap ..

lemma ink_fin [Y.space.Aff] (f : InkRing p Y) :
    ∃ (I : Type) (_ : Fintype I) (c : I → K) (a : I → Y.space.Func),
      ∀ {S : Type} [CommRing S] (j : K →+* S) (x),
        applies j x f = ∑ t, j (c t) * Y.space.eval x (a t) := by
  classical
  obtain ⟨f,rfl⟩ := (Y.space.tensorFuncBc K).surjective f
  obtain ⟨s,rfl⟩ := TensorProduct.exists_finset f
  refine ⟨s,inferInstance,fun t => t.val.1,fun t => t.val.2,fun {_} _ j x => ?_⟩
  rw [map_sum,map_sum,← Finset.sum_attach]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Sch.tensorFuncBc_tmul, Algebra.smul_def, map_mul, applies_cst]
  exact congrArg _ (Sch.eval_funcBc (iceK p) (b := j) x _)

lemma applies_fixed [Y.space.Aff] (f : InkRing p Y) (x : Y.space.pt (i.comp (iceK p)))
    (v : Gp p → R →+* R)
    (h : ∀ c, ∀ᶠ g in 𝓝 1, v g (i c) = i c)
    (hx : ∀ᶠ g in 𝓝 1, Y.space.map (v g) (Subsingleton.elim ..) x = x) :
    ∀ᶠ g in 𝓝 1, v g (applies i x f) = applies i x f := by
  obtain ⟨I,_,c,a,e⟩ := ink_fin f
  filter_upwards [eventually_all.mpr fun t => h (c t),hx] with g h hg
  rw [e,map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul,h,← Sch.eval_map_apply _ (Subsingleton.elim ..),hg]

local notation "ι" => algebraMap K C

def Separates (Y : QP ℚ) (ρ : C →+* R) {J : Type} {i : ℚ →+* R}
    (x : J → Y.space.pt i) : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → Y.space.Func) (c : I → C),
    (∀ j, ∑ t, ρ (c t) * Y.space.eval (x j) (a t) = 0) →
    ∀ y : Y.space.pt (algebraMap ℚ C), ∑ t, c t * Y.space.eval y (a t) = 0

lemma Separates.test [Y.space.Aff] {ρ : C →+* R} {J : Type}
    {x : J → Y.space.pt ((ρ.comp (ι)).comp (iceK p))}
    (h : Separates Y ρ (J := J) x) (f : InkRing p Y)
    (hf : ∀ j, applies (ρ.comp (ι)) (x j) f = 0)
    (y) : applies (.id K) y f = 0 := by
  obtain ⟨I,_,c,a,e⟩ := ink_fin f
  apply (ι).injective
  have hy := h I a ((ι) ∘ c) (fun j => (e _ _).symm.trans (hf j))
    (Y.space.map (ι) (Subsingleton.elim ..) y)
  simpa [e] using hy

section
variable {L : Type} [Field L] {j : ℚ →+* L} (f : Y ⟶ QP.ga ℚ)

lemma dval_scale (x : Y.space.pt j) (b : L) (u) :
    dval f x (b • u) = b * dval f x u := by
  rw [Sch.Split.smul_eq_post,dval,dval,Sch.Split.post_val,val_map]
  rfl

lemma dval_map (x : Y.space.pt j) (u) {M : Type} [Field M] {m : ℚ →+* M}
    (v : L →+* M) (hv : v.comp j = m) :
    dval f _ (Y.space.tangentMap _ hv rfl u) = v (dval f x u) := by
  rw [dval,Sch.tangentMap_val,val_map]
  rfl

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

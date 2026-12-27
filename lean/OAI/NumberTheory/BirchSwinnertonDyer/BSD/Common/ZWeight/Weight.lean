module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightGrid
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# Lattice weights via determinants

For a rational frame, `weight` computes a relative determinant in either description:
torsion correction plus valuation of the relative determinant (in a basis induced
from the lattice); or lifting after scaling the frame and taking an index.
These links give the calculus of weights under change of basis and change of lattice.
For compatible frames, `Based.index` identifies the target weight minus the
source weight with the length of the cokernel minus the length of the kernel.
For an application to Selmer groups, see the
[contraction formula](../../P4/Strict/Gate.lean).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight
open Function

open Module hiding Finite
variable {p : Nat.Primes}
  {M N : Type} [AddCommGroup M] [Module ℤ_[p] M]
    [AddCommGroup N] [Module ℤ_[p] N]
  {E F : Type} [AddCommGroup E] [Module ℚ_[p] E]
    [AddCommGroup F] [Module ℚ_[p] F]
  {ι κ : Type}
  {f : M →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] E} {b : ι → E}

local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]


section
open Submodule

-- Adapted from TateCompare (itself like ℤ determinant argument
-- in Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient).
private lemma associated_card {x : R} (hx : x ≠ 0) :
    Associated x (Nat.card (R ⧸ Ideal.span {x})) := by
  have h : Associated x ((p : R) ^ x.valuation) :=
    Associated.symm ⟨PadicInt.unitCoeff hx, by rw [mul_comm, ← PadicInt.unitCoeff_spec hx]⟩
  rw [Ideal.span_singleton_eq_span_singleton.mpr h, ← PadicInt.ker_toZModPow,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _)).toEquiv,
    Nat.card_zmod, Nat.cast_pow]
  exact h

private lemma associated_det_card [Fintype ι] [DecidableEq ι]
    (G : Submodule R M) (t : Basis ι R M) (e : Basis ι R G) :
    Associated (t.det (G.subtype ∘ e)) (Nat.card (M ⧸ G)) := by
  have h := (e.equiv t (.refl _)).finrank_eq
  let u := smithNormalFormTopBasis t h
  let v := smithNormalFormBotBasis t h
  have hs : G.subtype ∘ v = fun i => smithNormalFormCoeffs t h i • u i :=
    funext (smithNormalFormBotBasis_def t h)
  rw [Basis.det_comp_basis]
  refine (LinearMap.associated_det_comp_equiv _ _ (u.equiv v (.refl _))).trans ?_
  rw [← Basis.det_comp_basis, hs, AlternatingMap.map_smul_univ, u.det_self, smul_eq_mul,
    mul_one, Nat.card_congr (G.quotientEquivPiSpan t h).toEquiv, Nat.card_pi, Nat.cast_prod]
  exact Associated.prod _ _ _ fun _ _ => associated_card (smithNormalFormCoeffs_ne_zero t h _)


lemma valuation_associated {x y : R} (h : Associated x y) :
    (toK x).valuation = (toK y).valuation := by
  change (x : K).valuation = (y : K).valuation
  rw [PadicInt.valuation_coe,PadicInt.valuation_coe,Int.ofNat_inj]
  by_cases hx : x = 0
  · rw [h.eq_zero_iff.mp hx,hx]
  have hy := mt h.eq_zero_iff.mpr hx
  obtain ⟨a,ha⟩ := h.dvd
  obtain ⟨b,hb⟩ := h.symm.dvd
  apply le_antisymm
  · rw [ha,PadicInt.valuation_mul hx (right_ne_zero_of_mul (ha ▸ hy))]
    exact Nat.le_add_right ..
  · rw [hb,PadicInt.valuation_mul hy (right_ne_zero_of_mul (hb ▸ hx))]
    exact Nat.le_add_right ..

lemma valuation_det_eq_alog [Fintype ι] [DecidableEq ι] (t : Basis ι R M)
    {x : ι → M} (hx : LinearIndependent R x) :
    (toK (t.det x)).valuation = alog p (M ⧸ span R (Set.range x)) := by
  have h := valuation_associated (associated_det_card _ t (Basis.span hx))
  rw [show (span R (Set.range x)).subtype ∘ Basis.span hx = x by ext; simp,
    map_natCast,Padic.valuation_natCast] at h
  exact h

end

section
variable [Module.Finite ℤ_[p] M] [Fintype ι] [DecidableEq ι]

omit [Module.Finite ℤ_[p] M] in
lemma det_lift (hf : InvertsP f) (t : Basis ι R M) (x : ι → M) :
    toK (t.det x) = (hf.basis t).det (f ∘ x) := by
  rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
  congr 1
  ext
  rw [Basis.toMatrix_apply,comp_apply,hf.basis_repr]
  rfl

lemma LiftWeight.det_free (hf : InvertsP f) (t : Basis ι R M)
    {b : Basis ι K E} {w} (hw : LiftWeight p f b w) :
    w = ((hf.basis t).det b).valuation := by
  obtain ⟨r,hr,x,hx,rfl⟩ := hw
  rw [← valuation_det_eq_alog t ((based hf b).lift_indep hr hx),
    det_lift hf,show f ∘ x = fun i => r • b i from funext hx,
    AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, smul_eq_mul,
    Padic.valuation_mul (pow_ne_zero _ hr) (((hf.basis t).isUnit_det b).ne_zero),
    Padic.valuation_pow, Nat.card_eq_fintype_card]
  ring


lemma LiftWeight.det (hf : InvertsP f) (t : CleanBasis p M ι)
    {b : Basis ι K E} {w} (hw : LiftWeight p f b w) :
    w = tors p M + ((washedBasis hf t).det b).valuation := by
  obtain ⟨v,hv,index⟩ := (based hf b).index_for_liftWeight
    (Submodule.torsion R M).mkQ LinearMap.id (fun _ => rfl)
    (based (washed_invertsP hf) b) hw
  have e : v = ((washedBasis hf t).det b).valuation :=
    LiftWeight.det_free (washed_invertsP hf) t hv
  have e' : v - w = -tors p M := index.uniq (.mkQ _)
  omega

lemma weight_det_free (hf : InvertsP f) (t : Basis ι R M) (b : Basis ι K E) :
    weight p f b = ((hf.basis t).det b).valuation :=
  (based hf b).spec.det_free hf t

lemma weight_det (hf : InvertsP f) (t : CleanBasis p M ι) (b : Basis ι K E) :
    weight p f b = tors p M + ((washedBasis hf t).det b).valuation :=
  (based hf b).spec.det hf t

lemma weight_washed (hf : InvertsP f) (t : CleanBasis p M ι) :
    weight p f (washedBasis hf t) = tors p M := by
  rw [weight_det hf t, Basis.det_self, Padic.valuation_one, add_zero]

lemma weight_change (hf : InvertsP f) (b c : Basis ι K E) :
    weight p f c = weight p f b + (b.det c).valuation := by
  obtain ⟨t⟩ := (based hf b).exists_cleanBasis
  rw [weight_det hf t, weight_det hf t, add_assoc,
    ← Padic.valuation_mul (Basis.isUnit_det ..).ne_zero (Basis.isUnit_det ..).ne_zero,
    Basis.det_mul_det]

end

namespace Based

variable [Finite ι] (h : Based p f b)
include h

lemma basis_liftWeight {w} : LiftWeight p (tight f) h.basis w ↔ LiftWeight p f b w := by
  rw [← liftWeight_comp_iff (ambient f).subtype Subtype.val_injective,
    show (ambient f).subtype ∘ h.basis = b from funext h.basis_apply]
  rfl

lemma weight_eq {w} (hw : LiftWeight p f b w) : weight p f b = w := by
  classical
  let := Fintype.ofFinite ι
  have := h.fg
  obtain ⟨t⟩ := h.exists_cleanBasis
  exact ((h.basis_liftWeight.mpr h.spec).det h.tight_invertsP t).trans
    ((h.basis_liftWeight.mpr hw).det h.tight_invertsP t).symm

lemma weight_of_lifts {r : K} (hr : r ≠ 0) {x : ι → M}
    (hx : ∀ i, f (x i) = r • b i) :
    weight p f b = alog p (M ⧸ Submodule.span R (Set.range x)) -
      Nat.card ι * r.valuation :=
  h.weight_eq ⟨r,hr,x,hx,rfl⟩

lemma weight_of_lifts_one {x : ι → M} (hx : ∀ i, f (x i) = b i) :
    weight p f b = alog p (M ⧸ Submodule.span R (Set.range x)) := by
  rw [h.weight_of_lifts one_ne_zero (x := x) (fun i => by rw [hx,one_smul]),
    Padic.valuation_one,mul_zero,sub_zero]

lemma weight_comp (i : E →ₗ[K] F) (hi : Injective i) :
    weight p (i.comp f) (i ∘ b) = weight p f b :=
  (h.comp i hi).weight_eq ((liftWeight_comp_iff i hi).mpr h.spec)


lemma weight_basis : weight p (tight f) h.basis = weight p f b := by
  have := h.fg
  exact (based h.tight_invertsP h.basis).weight_eq (h.basis_liftWeight.mpr h.spec)

lemma index {g : N →ₛₗ[toK] F} (a : M →ₗ[R] N) (u : E →ₗ[K] F)
    (hu : ∀ x, g (a x) = u (f x)) (k : Based p g (u ∘ b)) :
    Index a (weight p g (u ∘ b) - weight p f b) := by
  obtain ⟨v,hv,i⟩ := h.index_for_liftWeight a u hu k h.spec
  rwa [k.weight_eq hv]

omit [Finite ι] in
lemma reindex (e : κ ≃ ι) : Based p f (b ∘ e) :=
  ⟨h.fg,(Nat.card_congr e).trans h.card,h.indep.comp _ e.injective,fun i => h.spans (e i)⟩

lemma weight_reindex (e : κ ≃ ι) : weight p f (b ∘ e) = weight p f b := by
  obtain ⟨r,hr,x,hx⟩ := h.lifts
  have : Finite κ := Finite.of_equiv _ e.symm
  rw [(h.reindex e).weight_of_lifts hr (x := x ∘ e) (fun i => hx (e i)),
    h.weight_of_lifts hr hx,Nat.card_congr e,Set.range_comp,e.surjective.range_eq,Set.image_univ]

end Based


/-- Transportation to another realization; the lattice modules are
isomorphic, the family maps compatibly and remains independent. -/
lemma Based.transport {g : N →ₛₗ[toK] F} (h : Based p f b)
    (e : M ≃ₗ[R] N) (u : E →ₗ[K] F) (hu : ∀ x, g (e x) = u (f x))
    (hi : LinearIndependent K (u ∘ b)) :
    Based p g (u ∘ b) := by
  have := h.fg
  refine ⟨Module.Finite.equiv e,h.card.trans e.finrank_eq,hi,fun i => ?_⟩
  suffices ambient f ≤ (ambient g).comap u from this (h.spans i)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact Submodule.subset_span ⟨_,hu x⟩

lemma Based.weight_transport [Finite ι] {g : N →ₛₗ[toK] F} (h : Based p f b)
    (e : M ≃ₗ[R] N) (u : E →ₗ[K] F) (hu : ∀ x, g (e x) = u (f x))
    (hi : LinearIndependent K (u ∘ b)) :
    weight p g (u ∘ b) = weight p f b :=
  sub_eq_zero.mp ((h.index e.toLinearMap u hu (h.transport e u hu hi)).uniq
    (.of_bijective e.bijective))

lemma fredholm [Module.Finite R M] (hf : InvertsP f)
    (a : M →ₗ[R] M) (u : E →ₗ[K] E)
    (hu : ∀ x, f (a x) = u (f x)) (bi : Bijective u) :
    Index a (LinearMap.det u).valuation := by
  have := hf.finite
  let b := finBasis K E
  let c := b.map (LinearEquiv.ofBijective u bi)
  have eq : ⇑u ∘ b = c := by ext; simp [c]
  have h := (based hf b).index a u hu (by rw [eq]; exact based hf c)
  rwa [eq,weight_change hf b c,add_sub_cancel_left,← eq,Basis.det_comp,
    Basis.det_self,mul_one] at h

namespace Based
variable [Fintype ι] [DecidableEq ι] (h : Based p f b) {c : ι → E}
include h

lemma weight_change (k : Based p f c) :
    weight p f c = weight p f b + (h.basis.det k.basis).valuation := by
  have := h.fg
  rw [← k.weight_basis, ← h.weight_basis]
  exact ZWeight.weight_change h.tight_invertsP h.basis k.basis

omit [DecidableEq ι] in
lemma toMatrix (k : Based p f c) (A : Matrix ι ι K)
    (hA : ∀ j, c j = ∑ i, A i j • b i) :
    h.basis.toMatrix k.basis = A := by
  ext i j
  have eq : k.basis j = ∑ i, A i j • h.basis i := by
    ext; simp [basis_apply,hA]
  rw [Basis.toMatrix_apply,eq]
  exact congrFun (h.basis.repr_sum_self (fun i => A i j)) i

lemma change_matrix_iff (A : Matrix ι ι K) (hA : ∀ j, c j = ∑ i, A i j • b i) :
    Based p f c ↔ A.det ≠ 0 := by
  constructor
  · intro k
    rw [← h.toMatrix k A hA,← Basis.det_apply]
    exact (Basis.isUnit_det ..).ne_zero
  · intro ne
    let z (j) := ∑ i, A i j • h.basis i
    have li : LinearIndependent K z := by
      by_contra hn
      apply ne
      have eq : h.basis.toMatrix z = A := by
        ext i j
        exact congrFun (h.basis.repr_sum_self (fun i => A i j)) i
      rw [← eq,← Basis.det_apply]
      exact AlternatingMap.map_linearDependent _ _ hn
    rw [show c = (ambient f).subtype ∘ z by ext; simp [z,basis_apply,hA]]
    exact ⟨h.fg,h.card,li.map' _ (Submodule.ker_subtype _),fun i => (z i).prop⟩

lemma change_matrix (A : Matrix ι ι K) (hA : ∀ j, c j = ∑ i, A i j • b i)
    (nd : A.det ≠ 0) : Based p f c ∧
      weight p f c = weight p f b + A.det.valuation := by
  have k := (h.change_matrix_iff A hA).mpr nd
  exact ⟨k,by rw [h.weight_change k,Basis.det_apply,h.toMatrix k A hA]⟩

omit [DecidableEq ι] in
lemma scale (r : ι → K) (hr : ∀ i, r i ≠ 0) :
    Based p f (fun i => r i • b i) ∧
    weight p f (fun i => r i • b i) = weight p f b + (∏ i, r i).valuation := by
  classical
  rw [← Matrix.det_diagonal]
  apply h.change_matrix
  · intro; simp [Matrix.diagonal_apply]
  · rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hr i)

omit [DecidableEq ι] in
lemma scale_all (r : K) (hr : r ≠ 0) :
    Based p f (fun i => r • b i) ∧
    weight p f (fun i => r • b i) = weight p f b + Nat.card ι * r.valuation := by
  simpa only [Finset.prod_const,Finset.card_univ,Padic.valuation_pow,
    Nat.card_eq_fintype_card] using h.scale _ (fun _ => hr)

end Based

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight

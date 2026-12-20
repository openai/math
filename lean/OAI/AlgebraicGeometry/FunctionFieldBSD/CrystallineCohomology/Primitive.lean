module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Box
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!
# Box independence of monomials in independent primitive elements

Over a field of characteristic p in a commutative Hopf algebra.
Only the diagonal map and augmentation are needed. We construct
triangular coefficient-reading functionals by convolution.
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.VectorKernel

open scoped TensorProduct Classical
open Finsupp (degree single)

variable {ι K R : Type} [Field K] [CommRing R] [Algebra K R]
  (Δ : R →ₐ[K] R ⊗[K] R)

private def pair (f g : R →ₗ[K] K) : R ⊗[K] R →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map f g)

private lemma pair_tmul (f g : R →ₗ[K] K) (r s : R) :
    pair f g (r ⊗ₜ s) = f r * g s := by simp [pair]

private def star (f g : R →ₗ[K] K) : R →ₗ[K] K :=
  (pair f g).comp Δ.toLinearMap

private lemma star_one (f g : R →ₗ[K] K) : star Δ f g 1 = f 1 * g 1 := by
  change pair f g (Δ _) = _
  rw [map_one]
  exact pair_tmul ..

private def shift (f : R →ₗ[K] K) (r : R) : R →ₗ[K] K :=
  f.comp (LinearMap.mul K R r)

private lemma shift_eq (f : R →ₗ[K] K) (r s : R) : shift f r s = f (r*s) := rfl

private lemma star_mul (f g : R →ₗ[K] K) {r : R}
    (hr : Δ r = r ⊗ₜ 1 + 1 ⊗ₜ r) (s : R) :
    star Δ f g (r*s) =
      star Δ (shift f r) g s + star Δ f (shift g r) s := by
  change pair f g (Δ _) = pair _ _ (Δ s) + pair _ _ (Δ s)
  rw [map_mul,hr]
  generalize Δ s = y
  induction y with
  | tmul a b => simp [add_mul, Algebra.TensorProduct.tmul_mul_tmul, pair_tmul, shift_eq]
  | add y z h h' => simp only [mul_add,map_add,h,h']; abel

private lemma peel {d : ι →₀ ℕ} (hd : d ≠ 0) :
    ∃ i e, d = single i 1 + e := by
  obtain ⟨i,hi⟩ : ∃ i, 1 ≤ d i := by
    by_contra! h
    exact hd (by ext i; simpa using h i)
  exact ⟨i, d - single i 1,
    (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi)).symm⟩

private lemma peel_lt (i : ι) (e : ι →₀ ℕ) : degree e < degree (single i 1 + e) := by
  simp [Finsupp.degree_single]

variable [Fintype ι]
  (w : ι → R) (hw : ∀ i, Δ (w i) = w i ⊗ₜ 1 + 1 ⊗ₜ w i)

private def M (d : ι →₀ ℕ) := ∏ i, w i ^ d i

private lemma M_zero : M w 0 = 1 := by simp [M]

private lemma M_single (i : ι) (e : ι →₀ ℕ) :
    M w (single i 1 + e) = w i * M w e := by
  simp only [M,Finsupp.add_apply,pow_add, Finset.prod_mul_distrib]
  simp [ Finsupp.single_apply, apply_ite]

include hw

private lemma star_top (d : ι →₀ ℕ) (f g : R →ₗ[K] K)
    (hf : ∀ a, degree a < degree d → f (M w a) = 0) :
    star Δ f g (M w d) = f (M w d) * g 1 := by
  induction d using (measure degree).wf.induction generalizing f g with
  | h d ih =>
    by_cases hd : d = 0
    · rw [hd,M_zero, star_one]
    obtain ⟨i,e,rfl⟩ := peel hd
    have hs (a) (ha : degree a < degree e) : shift f (w i) (M w a) = 0 := by
      rw [shift_eq,← M_single]
      exact hf _ (by simpa using ha)
    rw [M_single, star_mul _ _ _ (hw i),
        ih e (peel_lt i e) _ _ hs, shift_eq,
        ih e (peel_lt i e) f _ (fun _ h => hf _ (h.trans (peel_lt i e))),
        hf e (peel_lt i e), zero_mul,add_zero]

private lemma star_next (j : ι) (g : R →ₗ[K] K) (hg : g 1 = 0)
    (hg' : ∀ i, g (w i) = if i = j then 1 else 0)
    (d : ι →₀ ℕ) (f : R →ₗ[K] K)
    (hf : ∀ a, degree a + 1 < degree d → f (M w a) = 0) :
    star Δ f g (M w d) = (d j : K) * f (M w (d - single j 1)) := by
  induction d using (measure degree).wf.induction generalizing f with
  | h d ih =>
    by_cases hd : d = 0
    · simp [hd,M_zero,star_one,hg]
    obtain ⟨i,e,rfl⟩ := peel hd
    have hs (a) (ha : degree a + 1 < degree e) : shift f (w i) (M w a) = 0 := by
      rw [shift_eq,← M_single]
      exact hf _ (by simpa [add_assoc] using ha)
    have hf' (a) (ha : degree a < degree e) : f (M w a) = 0 :=
      hf _ (by rw [map_add,Finsupp.degree_single]; omega)
    rw [M_single, star_mul _ _ _ (hw i), ih e (peel_lt i e) _ hs,
        star_top _ _ hw e _ _ hf', shift_eq,shift_eq,mul_one,hg',
        Finsupp.add_apply, Finsupp.single_apply]
    have eq : (e j : K) * f (w i * M w (e - single j 1)) =
        (e j : K) * f (M w (single i 1 + e - single j 1)) := by
      by_cases hz : e j = 0
      · simp [hz]
      rw [← M_single, add_tsub_assoc_of_le]
      exact Finsupp.single_le_iff.mpr (by omega)
    rw [eq]
    by_cases h : i = j
    · subst i
      simp; ring
    · simp [h]

omit hw

omit [Fintype ι] in
private lemma first_dual (hw : LinearIndependent K w)
    (e : R →ₗ[K] K) (e1 : e 1 = 1) (ew : ∀ i, e (w i) = 0)
    (j : ι) :
    ∃ g : R →ₗ[K] K, g 1 = 0 ∧ ∀ i, g (w i) = if i = j then 1 else 0 := by
  obtain ⟨g,hg⟩ := ((Finsupp.lapply j).comp hw.repr).exists_extend
  refine ⟨g - g 1 • e, by simp [e1], fun i => ?_⟩
  let x : Submodule.span K (Set.range w) := ⟨w i, Submodule.subset_span ⟨i,rfl⟩⟩
  have he : g (w i) = hw.repr x j := DFunLike.congr_fun hg x
  rw [hw.repr_eq_single i x rfl,Finsupp.single_apply] at he
  simp [ew,he]

variable {p : ℕ} [CharP K p]

include hw

private lemma separating (lin : LinearIndependent K w)
    (e : R →ₗ[K] K) (e1 : e 1 = 1) (ew : ∀ i, e (w i) = 0)
    (b : ι →₀ ℕ) (hb : inside p b) :
    ∃ f : R →ₗ[K] K, f (M w b) ≠ 0 ∧
      ∀ d, degree d ≤ degree b → d ≠ b → f (M w d) = 0 := by
  induction b using (measure degree).wf.induction with
  | h b ih =>
    by_cases hz : b = 0
    · subst b
      refine ⟨e, by simp [M_zero,e1], fun d hd h => ?_⟩
      exact (h (by simpa [Finsupp.degree_eq_zero_iff] using hd)).elim
    obtain ⟨j,a,rfl⟩ := peel hz
    obtain ⟨f,hfa,hf⟩ := ih a (peel_lt j a) (fun i =>
      lt_of_le_of_lt (by simp) (hb i))
    obtain ⟨g,hg,hg'⟩ := first_dual w lin e e1 ew j
    have formula (d) (hd : degree d ≤ degree (single j 1 + a)) :
        star Δ f g (M w d) = (d j : K) * f (M w (d - single j 1)) := by
      apply star_next Δ w hw j g hg hg'
      intro c hc
      rw [map_add,Finsupp.degree_single] at hd
      apply hf c (by omega); rintro rfl; omega
    refine ⟨star Δ f g, ?_, ?_⟩
    · rw [formula _ le_rfl, add_tsub_cancel_left]
      exact mul_ne_zero (fun h =>
        (hb j).not_ge (Nat.le_of_dvd (by simp) ((CharP.cast_eq_zero_iff K p _).mp h))) hfa
    · intro d hd h
      rw [formula d hd]
      by_cases h0 : d j = 0
      · simp [h0]
      have he : single j 1 + (d - single j 1) = d :=
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
      rw [hf, mul_zero]
      · have hsum := congrArg degree he
        rw [map_add] at hsum hd
        omega
      · intro h'; rw [h'] at he
        exact h he.symm

/-- PBW-style linear independence. -/
lemma primitive_independent (lin : LinearIndependent K w)
    (e : R →ₐ[K] K) (ew : ∀ i, e (w i) = 0) :
    LinearIndependent K (fun b : Box ι p => ∏ i, w i ^ b.val i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  by_contra hb
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun b => c b ≠ 0))
    (fun b => degree b.val) ⟨b,by simp [hb]⟩
  obtain ⟨f,hfa,hf⟩ :=
    separating Δ w hw lin e.toLinearMap (map_one e) ew a.val a.small
  change ∑ b, c b • M w b.val = 0 at hc
  apply_fun f at hc
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hc
  rw [Finset.sum_eq_single a] at hc
  · exact mul_ne_zero (Finset.mem_filter.mp ha).2 hfa hc
  · intro d _ h
    by_cases hd : c d = 0
    · rw [hd, zero_mul]
    rw [hf _ (hmax d (by simp [hd])) (fun he => h (Box.ext he)), mul_zero]
  · simp

/-- If there is no room left in R, a primitive solution
realizes the universal algebra. -/
lemma primitive_equiv [Module.Finite K R] (lin : LinearIndependent K w)
    (e : R →ₐ[K] K) (ew : ∀ i, e (w i) = 0)
    (hp : 1 < p) (hr : Module.finrank K R = p ^ Fintype.card ι)
    (a : ι → ι → K) (hs : Solves p a w) :
    ∃ e : AlgebraK p a ≃ₐ[K] R, ∀ i, e (x p a i) = w i := by
  obtain ⟨f,hf⟩ := exists_map a w hs
  let : Module.Finite K (AlgebraK p a) := Module.Finite.of_basis (basis hp a)
  suffices hi : Injective f by
    have hsur : Surjective f.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [hr, Module.finrank_eq_card_basis (basis hp a), card_box])).mp hi
    exact ⟨AlgEquiv.ofBijective f ⟨hi,hsur⟩, hf⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h : ∀ b, (basis hp a).repr y b = 0 := by
    apply (Fintype.linearIndependent_iff.mp
      (primitive_independent (p := p) Δ w hw lin e ew))
    rw [← (basis hp a).sum_repr y] at hy
    simp only [map_sum, map_smul, basis_apply, mon_eq_prod, map_prod, map_pow,hf] at hy
    exact hy
  rw [← (basis hp a).sum_repr y]
  simp [h]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.VectorKernel

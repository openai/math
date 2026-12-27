module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height.Hilbert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.VectorGrowth.VectorGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.GeoAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteMeasure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightComparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Northcott
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# Naive projective height on a surface

The main estimate here is a uniform comparison for images under a
base-point-free system. Both bounds come from evaluating polynomials:
the lower one uses Macaulay to generate powers of the coordinates.
Applied to the quartics, this gives a uniform estimate for duplication.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha.Seed.Height

open Common P2
open MvPolynomial Module

open P2.Pole hiding H eval
open P2.Pole.VectorGrowth

section

variable {I : Type} [Fintype I]

lemma vec_le_of_fits_pow (z : I → Qbar) (hz : z ≠ 0) (n : ℕ) (p : Pole)
    (h : ∀ i, p.Fits (z i ^ n)) : n • vecGrowth z ≤ p.pin := by
  rintro (u|t)
  · rw [← Real.exp_le_exp, nsmul_apply, pin_inl]
    obtain ⟨i,hi⟩ := vecGrowth_attain hz u
    simpa [Real.exp_nat_mul, hi] using h i u
  · simp

end

lemma pin_nsmul (p : Pole) (n : ℕ) : (n • p).pin = n • p.pin := by
  ext (u|t) <;> simp

lemma width_nsmul (p : Pole) (n : ℕ) : (n • p).width = (n : ℝ) * p.width := by
  rw [← width_smul, Nat.cast_smul_eq_nsmul]

lemma fits_prod {ι : Type*} {s : Finset ι} {p : ι → Pole} {a : ι → Qbar}
    (h : ∀ i ∈ s, (p i).Fits (a i)) :
    (∑ i ∈ s, p i).Fits (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Fits.one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

section

variable {I : Type} [Fintype I] {d : ℕ}

lemma fits_monomial (z : I → Qbar) {m : I →₀ ℕ} (hm : m.degree = d) :
    (d • vecGrowth z).Fits ((monomial m 1).eval z) := by
  rw [eval_monomial, one_mul, ← hm, Finsupp.degree_apply, Finset.sum_smul]
  exact fits_prod fun i _ => (vecGrowth_fits _ i).pow _

lemma fits_eval (z : I → Qbar) {f : Poly I} (hf : f.IsHomogeneous d)
    {p : Pole} (hp : ∀ m, p.Fits (f.coeff m)) :
    (d • vecGrowth z + (p + Real.log f.support.card • Pole.H)).Fits (f.eval z) := by
  rw [← add_assoc, eval_eq]
  refine Fits.sum fun m hm => ?_
  rw [add_comm]
  have ht := fits_monomial z (hom_iff.mp hf _ (mem_support_iff.mp hm))
  rw [eval_monomial, one_mul] at ht
  exact (hp _).mul ht

lemma exists_eval_bound {f : Poly I} (hf : f.IsHomogeneous d) :
    ∃ p, ∀ z, (d • vecGrowth z + p).Fits (f.eval z) := by
  obtain ⟨q,hq⟩ := (f.support.finite_toSet.image fun m => growth (f.coeff m)).bddAbove
  have h (m) : q.Fits (f.coeff m) := by
    by_cases hm : m ∈ f.support
    · exact (Fits.self _).mono (hq ⟨_,hm,rfl⟩)
    rw [notMem_support_iff.mp hm]
    exact .zero _
  exact ⟨_,fun z => fits_eval z hf h⟩

open MeasureTheory in
lemma invariant (σ : GQ) (z : I → Qbar) [Nonempty I] :
    (vecGrowth (fun i => σ (z i))).width = (vecGrowth z).width := by
  -- As for OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.hgt_conjugate
  rw [width_eq_add, width_eq_add]
  congr 1
  · rw [← (measurePreserving_smul σ AbsPlace.μ).integral_comp (measurableEmbedding_const_smul _)]
    simp only [vecGrowth_inl, AbsPlace.abs_smul_apply]
  · simp

end

variable (A : Surface)

def naive (x : A.Pt) : ℝ := (vecGrowth (A.coords x)).width

lemma naive_nonneg (x : A.Pt) : 0 ≤ naive A x := width_vecGrowth_nonneg _

lemma naive_eq {x : A.Pt} {z} (hz : A.Coords x z) :
    naive A x = (vecGrowth z).width := by
  obtain ⟨a,ha,rfl⟩ := (A.coords_spec x).exists_smul hz
  rw [width_vecGrowth_smul ha]
  rfl

lemma naive_act (σ : Gal A.K) (x : A.Pt) : naive A (A.act σ x) = naive A x := by
  rw [naive_eq A ((A.coords_spec x).act σ), invariant]
  rfl

private def bounded (v : A.Pt → Pole) : Submodule Qbar (A.Pt → Qbar) where
  carrier := {f | ∃ p, ∀ x, (v x + p).Fits (f x)}
  zero_mem' := ⟨0, fun _ => .zero _⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨(p ⊔ q) + Real.log 2 • Pole.H, fun x => ?_⟩
    rw [← add_assoc]
    exact ((hp x).mono (by gcongr; exact le_sup_left)).add
      ((hq x).mono (by gcongr; exact le_sup_right))
  smul_mem' := by
    rintro a f ⟨p,hp⟩
    refine ⟨growth a + p, fun x => ?_⟩
    rw [add_left_comm]
    exact (Fits.self a).mul (hp x)

private lemma bounded_width {I : Type} [Fintype I]
    (z : A.Pt → I → Qbar) (hz : ∀ x, z x ≠ 0)
    (v : A.Pt → Pole) (n : ℕ)
    (h : ∀ i, (fun x => z x i ^ n) ∈ bounded A v) :
    ∃ C : ℝ, ∀ x,
      n * (vecGrowth (z x)).width ≤ (v x).pin.width + C := by
  change ∀ i, ∃ p, ∀ x, (v x + p).Fits (z x i ^ n) at h
  choose q hq using h
  obtain ⟨p,hp⟩ := (Set.finite_range q).bddAbove
  refine ⟨p.pin.width,fun x => ?_⟩
  rw [← width_nsmul, ← width_add, ← pin_add]
  refine width_le_width (vec_le_of_fits_pow _ (hz x) n _ (fun i => (hq i x).mono ?_))
  gcongr
  exact hp (Set.mem_range_self _)

lemma naive_map {I : Type} [Fintype I] (f : I → Poly A.I)
    (d : ℕ) (hom : ∀ i, (f i).IsHomogeneous d)
    (hne : ∀ x, (fun i => val A (f i) x) ≠ 0) :
    ∃ C : ℝ, ∀ x,
      |(vecGrowth (fun i => val A (f i) x)).width - d * naive A x| ≤ C := by
  let z x i := val A (f i) x
  let G x := vecGrowth (A.coords x)
  obtain ⟨B,hB⟩ := bounded_width A z hne (fun x => d • G x) 1 (by
    intro i
    obtain ⟨p,hp⟩ := exists_eval_bound (hom i)
    refine ⟨p,fun x => ?_⟩
    change Fits _ (val A _ x ^ 1)
    rw [pow_one, val_apply]
    exact hp _)
  -- lower bound
  obtain ⟨E⟩ := equations A
  let n := bound E d
  let v x := n • G x + vecGrowth (z x)
  have le : H A (n+d) ≤ bounded A v := by
    refine generation E (by unfold n bound; omega)
      (fun k g => k = d ∧ ∃ i, g = f i) ?_ ?_ _ ?_
    · rintro _ _ ⟨rfl,i,rfl⟩
      exact ⟨hom _, by unfold n bound; omega⟩
    · intro x
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (hne x)
      rw [val_apply] at hi
      exact ⟨d,f i,⟨rfl,i,rfl⟩,hi⟩
    · rintro _ _ ⟨rfl,i,rfl⟩ m hm
      refine ⟨0,fun x => ?_⟩
      rw [add_zero, map_mul, Pi.mul_apply, val_apply]
      exact (fits_monomial _ (Nat.add_right_cancel hm)).mul (vecGrowth_fits (z x) i)
  obtain ⟨C,hC⟩ := bounded_width A A.coords (fun x => (A.coords_spec x).ne_zero) v (n+d) (by
    intro i
    have eq : (fun x => A.coords x i ^ (n+d)) = val A (X i ^ (n+d)) := by
      funext; rw [val_apply, map_pow, eval_X]
    rw [eq]
    exact le (val_mem (isHomogeneous_X_pow _ _)))
  refine ⟨max B C, fun x => ?_⟩
  specialize hB x
  specialize hC x
  simp only [v, G, pin_add, pin_nsmul, (isPin_vecGrowth _).pin_eq, width_add,
    width_nsmul, Nat.cast_one, Nat.cast_add] at hB hC
  change |(vecGrowth (z x)).width - d * (vecGrowth (A.coords x)).width| ≤ _
  exact abs_le.mpr ⟨by linarith [le_max_right B C], by linarith [le_max_left B C]⟩

lemma naive_double :
    ∃ C : ℝ, ∀ x, |naive A (2 • x) - 4 * naive A x| ≤ C := by
  let f i := MvPolynomial.map (algebraMap A.K Qbar) (A.dup i)
  have h x : A.Coords (2 • x) (fun i => val A (f i) x) := by
    simp only [f, val_apply, eval_map]
    exact A.dup_coords _ (A.coords_spec x)
  obtain ⟨C,hC⟩ := naive_map A f 4 (fun i => (A.dup_degree i).map _)
    (fun x => (h x).ne_zero)
  refine ⟨C,fun x => ?_⟩
  rw [naive_eq A (h x)]
  simpa using hC x

def sequence (x : A.Pt) (n : ℕ) :=
  naive A ((2^n : ℕ) • x) / 4^n

/-- Used here to implement the definitionally equal `Surface.ht`. -/
def ht (x : A.Pt) :=
  Filter.limsup (sequence A x) Filter.atTop

lemma ht_act (σ : Gal A.K) (x : A.Pt) : ht A (A.act σ x) = ht A x := by
  unfold ht
  have : sequence A (A.act σ x) = sequence A x := by
    funext n
    unfold sequence
    rw [← map_nsmul, naive_act]
  rw [this]

lemma sequence_bound :
    ∃ C : ℝ, ∀ x n, |sequence A x n - naive A x| ≤ C := by
  obtain ⟨C,hC⟩ := naive_double A
  have hpos := (abs_nonneg _).trans (hC 0)
  refine ⟨C,fun x n => ?_⟩
  induction n generalizing x with
  | zero => simpa [sequence]
  | succ n ih =>
    have e : sequence A x (n+1) = sequence A (2 • x) n / 4 := by
      rw [sequence, sequence, pow_succ, pow_succ, mul_smul]
      ring
    rw [e]
    have h := abs_le.mp (ih (2 • x))
    have h' := abs_le.mp (hC x)
    apply abs_le.mpr
    constructor <;> linarith

end BSD.FullSha.Seed.Height

/-!
# Canonical height

For identities, work at one level at a time. Identify the limit of naive heights
with the (normalized, appropriately scaled) canonical height pairing there.
This yields the parallelogram identity and quadratic properties over the algebraic
closure. For the comparison bound uniform in level, use instead the duplication
estimate.
-/

namespace BSD.FullSha.Seed.Height

open Common P2
open MvPolynomial Module

open Filter Topology
open CategoryTheory

private lemma log_width {I : Type} [Fintype I] [Nonempty I] {L : Level} (z : I → L) :
    (Pole.vecGrowth fun i => (z i : Qbar)).width = Height.logHeight z / L.degree := by
  rw [Pole.VectorGrowth.width_vecGrowth, logHeight_eq_places, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [Level.mass, div_eq_mul_inv, ← mul_assoc, mul_comm (Real.log _)]
  rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  congr 3
  exact (map_finset_sup' (⟨NNReal.toReal, NNReal.coe_mono⟩ : NNReal →o ℝ)
    Finset.univ_nonempty (fun i => nnnorm (algebraMap L v.Completion (z i)))).symm

variable (A : Surface) {L : Level}

private lemma level_comparison [Algebra A.K L] [IsScalarTower A.K L Qbar] :
    ∃ (B : A.A.pts L →+ A.A.pts L →+ ℝ) (C : ℝ), ∀ x,
    |B x x - naive A (A.A.extend L Qbar x)| ≤ C := by
  obtain ⟨C,hC⟩ := A.P.height_comparison (algebraMap A.K L) (𝟙 _) A.m A.s A.gen
  refine ⟨((A.m : ℝ) / L.degree) • A.P.heightHom (algebraMap A.K L), C/L.degree, fun x => ?_⟩
  let bundle := (A.P.diagonal (𝟙 _)) ^ A.m
  let a : (bundle.fiber x).Frame := Classical.ofNonempty
  let z i := a.coord ((A.s i).app x)
  have hz : A.Coords (A.A.extend L Qbar x) (fun i => (z i : Qbar)) := by
    have e : (algebraMap L Qbar).comp (algebraMap A.K L) = algebraMap A.K Qbar :=
      (IsScalarTower.algebraMap_eq A.K L Qbar).symm
    unfold Surface.Coords Surface.image
    change (A.emb.app _ (A.A.space.map _ e x)).Coords _
    rw [A.emb.naturality]
    exact (LineBundle.Generated.coords_toPS A.gen ⟨x,a⟩).map (algebraMap L Qbar)
  have pos : 0 < (L.degree : ℝ) := by exact_mod_cast L.degree_pos
  rw [naive_eq A hz, log_width, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
    smul_eq_mul, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right (hC x a) pos.le

section bilinear

variable {G : Type} [AddCommGroup G]

private lemma diag_zsmul (B : G →+ G →+ ℝ) (n : ℤ) (x : G) :
    B (n • x) (n • x) = (n : ℝ)^2 * B x x := by
  rw [map_zsmul B, AddMonoidHom.smul_apply, map_zsmul]
  simp [sq, mul_assoc]

private lemma diag_iter (B : G →+ G →+ ℝ) (n : ℕ) (x : G) :
    B ((2 ^ n : ℕ) • x) ((2 ^ n : ℕ) • x) = 4 ^ n * B x x := by
  rw [map_nsmul B, AddMonoidHom.smul_apply, map_nsmul]
  rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow]
  simp [mul_assoc]

private lemma converges (i : G →+ A.Pt) (B : G →+ G →+ ℝ) (C : ℝ)
    (h : ∀ x, |B x x - naive A (i x)| ≤ C) (x : G) :
    Tendsto (sequence A (i x)) atTop (𝓝 (ht A (i x))) ∧ ht A (i x) = B x x := by
  suffices h' : Tendsto (sequence A (i x)) atTop (𝓝 (B x x)) by
    have e : ht A (i x) = B x x := h'.limsup_eq
    rw [e]
    exact ⟨h',rfl⟩
  have hlim : Tendsto (fun n : ℕ => C / 4 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim)
  have pos : (0 : ℝ) < 4^n := by positivity
  rw [Real.dist_eq, sequence, ← map_nsmul, abs_sub_comm, sub_div' pos.ne',
    mul_comm _ (4^n), ← diag_iter, abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right (h _) pos.le

end bilinear

private lemma finite_model {s : Set A.Pt} (hs : s.Finite) :
    ∃ (G : Type) (_ : AddCommGroup G) (i : G →+ A.Pt) (B : G →+ G →+ ℝ),
      (∀ x, Tendsto (sequence A (i x)) atTop (𝓝 (ht A (i x)))) ∧
      (∀ x, ht A (i x) = B x x) ∧ (∀ x ∈ s, ∃ y, i y = x) := by
  have hs' : ∀ᶠ L : Level in atTop, ∀ x ∈ s, A.Over L.toIntermediateField x :=
    (eventually_all_finite hs).mpr fun x _ => A.eventually_over x
  obtain ⟨L,hL,h⟩ := ((eventually_ge_atTop A.K).and hs').exists
  let : Algebra A.K L := (Level.incl hL).toAlgebra
  have : IsScalarTower A.K L Qbar := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨B,C,hC⟩ := level_comparison A (L := L)
  have hc := converges A _ _ _ hC
  refine ⟨_,inferInstance,A.A.extend L Qbar,B,fun x => (hc x).1,fun x => (hc x).2,?_⟩
  intro x hx
  refine A.A.gal_descend_of_tower x (fun σ => ?_)
  have hσ : σ.restrictScalars ℚ ∈ Gal L := by
    rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
    exact fun a ha => σ.commutes ⟨a,ha⟩
  exact h x hx ⟨σ.restrictScalars ℚ, Gal.antitone hL hσ⟩ hσ

lemma tendsto (x : A.Pt) :
    Tendsto (sequence A x) atTop (𝓝 (ht A x)) := by
  obtain ⟨G,g,i,B,h,_,hs⟩ := finite_model A (Set.finite_singleton x)
  obtain ⟨y,rfl⟩ := hs x rfl
  exact h y

lemma ht_cmp : ∃ C : ℝ, ∀ (x : A.Pt) (z), A.Coords x z →
    |ht A x - (Pole.vecGrowth z).width| ≤ C := by
  obtain ⟨C,hC⟩ := sequence_bound A
  refine ⟨C,fun x z hz => ?_⟩
  rw [← naive_eq A hz]
  exact le_of_tendsto (((tendsto A x).sub_const _).abs) (.of_forall (hC x))

lemma ht_nonneg (x : A.Pt) : 0 ≤ ht A x :=
  ge_of_tendsto (tendsto A x)
    (.of_forall fun n => div_nonneg (naive_nonneg A _) (by positivity))

lemma ht_add_sub (x y : A.Pt) :
    ht A (x+y) + ht A (x-y) = 2 * (ht A x + ht A y) := by
  obtain ⟨G,g,i,B,_,h,hs⟩ := finite_model A ((Set.finite_singleton x).insert y)
  obtain ⟨u,rfl⟩ := hs x (by simp)
  obtain ⟨v,rfl⟩ := hs y (by simp)
  rw [← map_add, ← map_sub]
  simp only [h]
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
  ring

lemma ht_zsmul (x : A.Pt) (n : ℤ) :
    ht A (n • x) = (n : ℝ)^2 * ht A x := by
  obtain ⟨G,g,i,B,_,h,hs⟩ := finite_model A (Set.finite_singleton x)
  obtain ⟨u,rfl⟩ := hs x rfl
  rw [← map_zsmul, h, h, diag_zsmul]

lemma ht_nsmul (x : A.Pt) (n : ℕ) : ht A (n • x) = (n : ℝ)^2 * ht A x := by
  simpa using ht_zsmul A x n

lemma ht_zero : ht A 0 = 0 := by simpa using ht_nsmul A 0 0

lemma ht_neg (x : A.Pt) : ht A (-x) = ht A x := by
  simpa using ht_zsmul A x (-1)

lemma ht_tors {x : A.Pt} {n : ℕ} (hn : n ≠ 0) (hx : n • x = 0) : ht A x = 0 := by
  have e := ht_nsmul A x n
  rw [hx, ht_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hn))

lemma ht_add_le (x y : A.Pt) : ht A (x+y) ≤ 2 * (ht A x + ht A y) := by
  rw [← ht_add_sub]
  exact le_add_of_nonneg_right (ht_nonneg _ _)

private lemma diag_sum_bound {G : Type} [AddCommGroup G] (B : G →+ G →+ ℝ)
    (h : ∀ x, 0 ≤ B x x) {ι : Type} (s : Finset ι) (f : ι → G) :
    B (∑ i ∈ s, f i) (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, B (f i) (f i) := by
  let t := ∑ i ∈ s, f i
  have h' (x : G) :
      B x t + B t x ≤ s.card * B x x + ∑ i ∈ s, B (f i) (f i) := by
    unfold t
    rw [map_sum (B x), ← B.flip_apply t x]
    unfold t
    rw [map_sum (B.flip x), ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [B.flip_apply]
    have := h (x - f i)
    simp only [map_sub, AddMonoidHom.sub_apply] at this
    linarith
  have hs := Finset.sum_le_sum (s := s) (fun i _ => h' (f i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← map_sum, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hs
  have e : B t t = ∑ i ∈ s, B (f i) t := map_sum (B.flip t) f s
  rw [← e] at hs
  change B t t + B t t ≤ _ at hs
  change B t t ≤ _
  linarith

lemma ht_sum {ι : Type} (s : Finset ι) (f : ι → A.Pt) :
    ht A (∑ j ∈ s, f j) ≤ s.card * ∑ j ∈ s, ht A (f j) := by
  obtain ⟨G,g,i,B,_,h,hs⟩ := finite_model A (s.finite_toSet.image f)
  choose! k hk using fun j (hj : j ∈ s) => hs (f j) ⟨j,hj,rfl⟩
  have e : i (∑ j ∈ s, k j) = ∑ j ∈ s, f j := by
    rw [map_sum]; exact Finset.sum_congr rfl hk
  have e' : ∑ j ∈ s, ht A (f j) = ∑ j ∈ s, B (k j) (k j) :=
    Finset.sum_congr rfl fun j hj => by rw [← hk j hj, h]
  rw [← e, h, e']
  apply diag_sum_bound
  intro x
  rw [← h]
  exact ht_nonneg _ _

end BSD.FullSha.Seed.Height

end OAI.NumberTheory.BirchSwinnertonDyer

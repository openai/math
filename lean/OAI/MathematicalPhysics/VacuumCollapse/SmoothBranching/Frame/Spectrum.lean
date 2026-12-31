module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Spin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The red return spectrum

Along a recurrent direction, consider the derivative A of the return
map on phase space with end momentum renormalized. We know the two
slow eigenlines, and also the radial kernel due to the normalization.
The contact structure supplies the rest of the spectrum. It is simple;
in particular, we can recognize the two slow eigenlines uniquely. We also
record the behavior under echoes and repeats. See V.F1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

/-! ## Simple spectra -/

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SimpleSpectrum (A : E →L[ℝ] E) (μ : ι → ℝ) where
  basis : Module.Basis ι ℝ E
  eigen (i : ι) : A (basis i) = μ i • basis i
  inj : Function.Injective μ

namespace SimpleSpectrum

variable {A : E →L[ℝ] E} {μ : ι → ℝ} (S : SimpleSpectrum A μ)

lemma dual (i : ι) (v : E) :
    S.basis.coord i (A v) = μ i * S.basis.coord i v := by
  classical
  suffices (S.basis.coord i).comp A.toLinearMap = μ i • S.basis.coord i from
    DFunLike.congr_fun this v
  apply S.basis.ext
  intro j
  change S.basis.coord i (A _) = μ i * S.basis.coord i _
  rw [S.eigen, map_smul, smul_eq_mul, S.basis.coord_apply, Module.Basis.repr_self_apply]
  split
  · subst j; rfl
  · simp

lemma coord_zero {x : ℝ} {v : E} (h : A v = x • v) {i : ι} (hi : μ i ≠ x) :
    S.basis.coord i v = 0 := by
  have := S.dual i v
  rw [h, map_smul, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.mp this.symm).resolve_left hi

include S

lemma eigen_mem {x : ℝ} {v : E} (hv : v ≠ 0) (h : A v = x • v) : x ∈ range μ := by
  by_contra h'
  apply hv
  apply S.basis.repr.injective
  rw [map_zero]
  ext i
  exact S.coord_zero h fun hi => h' ⟨i, hi⟩

lemma eigen_line {i : ι} {v : E} (h : A v = μ i • v) :
    v = S.basis.coord i v • S.basis i := by
  classical
  apply S.basis.repr.injective
  rw [map_smul]
  ext j
  rw [Finsupp.smul_apply, Module.Basis.repr_self_apply]
  split
  · subst j; rw [smul_eq_mul, mul_one]; rfl
  · rename_i hn
    rw [smul_zero]
    exact S.coord_zero h (S.inj.ne (Ne.symm hn))

lemma unique_zero {i : ι} {D : E →L[ℝ] ℝ} (hd : D (S.basis i) ≠ 0)
    {v : E} (h : A v = μ i • v) (hv : D v = 0) : v = 0 := by
  rw [S.eigen_line h, map_smul, smul_eq_mul] at hv
  rw [S.eigen_line h, (mul_eq_zero.mp hv).resolve_right hd, zero_smul]

lemma ordered_le [LinearOrder ι] [WellFoundedLT ι]
    {ν : ι → ℝ} (T : SimpleSpectrum A ν)
    (h : StrictMono μ) (k : StrictMono ν) (i : ι) :
    μ i ≤ ν i := by
  choose f hf using fun i => S.eigen_mem (T.basis.ne_zero i) (T.eigen i)
  have hf' : StrictMono f := by
    intro i j hij
    rw [← h.lt_iff_lt, hf, hf]
    exact k hij
  rw [← hf]
  exact h.monotone hf'.le_apply

omit S

lemma exists_of [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι]
    (hc : Fintype.card ι = Module.finrank ℝ E)
    (hi : Function.Injective μ) (B : ι → E)
    (hB : ∀ i, B i ≠ 0 ∧ A (B i) = μ i • B i) :
    ∃ S : SimpleSpectrum A μ, ∀ i, S.basis i = B i := by
  have hl := Module.End.eigenvectors_linearIndependent' A.toLinearMap μ hi B fun i =>
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hB i).2, (hB i).1⟩
  let b := Module.Basis.mk hl (hl.span_eq_top_of_card_eq_finrank hc).ge
  have hb (i : ι) : b i = B i := by simp [b]
  exact ⟨⟨b, by simpa [hb] using fun i => (hB i).2, hi⟩, hb⟩

lemma exists_eigen [FiniteDimensional ℝ E] {x : ℝ} (w : E)
    (h : ∀ v : E, A v - x • v ≠ w) :
    ∃ v, v ≠ 0 ∧ A v = x • v := by
  by_contra! h'
  have hi : Function.Injective ⇑(A.toLinearMap - x • LinearMap.id : E →ₗ[ℝ] E) :=
    (injective_iff_map_eq_zero _).mpr fun v hv =>
      not_ne_iff.mp fun ne => h' v ne (sub_eq_zero.mp hv)
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hi w
  exact h v hv

end SimpleSpectrum
end

/-! ## Spectrum values -/

variable {a : ℕ} {P : ℝ} {g : Met} {e : Phase} {r : Rates}

lemma mul_exp_mono (hP : 0 < P) : StrictMono (fun x => Real.exp (P * x)) :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hP)

namespace Rates

def spectrum (r : Rates) (P : ℝ) : Fin 6 → ℝ :=
  let m x := Real.exp (P * x)
  ![0, m (r.b 0), m (r.b 1), m (r.κ - r.b 1), m (r.κ - r.b 0), m r.κ]

def slowIndex : Fin 2 → Fin 6 := ![1, 2]

lemma spectrum_slow (r : Rates) (P : ℝ) (i : Fin 2) :
    r.spectrum P (slowIndex i) = Real.exp (P * r.b i) := by fin_cases i <;> rfl

namespace Valid

variable (hr : r.Valid a)
include hr

lemma half (i : Fin 2) : r.b i < r.κ / 2 := by
  have h := (div_lt_iff₀ hr.κ_pos).mp (hr.α_small i)
  linarith [hr.κ_pos]

lemma b_small (i : Fin 2) : r.b i < r.κ := by linarith [hr.half i, hr.κ_pos]

lemma b_lt' : r.b 0 < r.b 1 :=
  (div_lt_div_iff_of_pos_right hr.κ_pos).mp hr.α_lt

lemma spectrum_mono (hP : 0 < P) : StrictMono (r.spectrum P) := by
  have h₁ : r.b 1 < r.κ - r.b 1 := by linarith [hr.half 1]
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact Real.exp_pos (P * r.b 0)
  · exact mul_exp_mono hP hr.b_lt'
  · exact mul_exp_mono hP h₁
  · exact mul_exp_mono hP (sub_lt_sub_left hr.b_lt' r.κ)
  · exact mul_exp_mono hP (sub_lt_self r.κ (hr.b_pos 0))

lemma spectrum_ne_one (hP : 0 < P) : 1 ∉ range (r.spectrum P) := by
  rintro ⟨i, hi⟩
  by_cases hi0 : i = 0
  · exact zero_ne_one (hi0 ▸ hi)
  have h : 1 < r.spectrum P 1 := Real.one_lt_exp_iff.mpr (mul_pos hP (hr.b_pos 0))
  exact (h.trans_le ((hr.spectrum_mono hP).monotone (by omega : 1 ≤ i))).ne hi.symm

end Valid
end Rates

/-! ## Contact identities and slow vectors -/

lemma Fixed.unit (h : Fixed P g e) : rad e.2 = 1 := by
  rw [← h.fixed]
  exact h.lives.rad_pRay

namespace Red

open Rates

variable (h : Red a P g e r)
include h

local notation "A" => phaseD (pRay g) 0 e P
local notation "E(" v ")" => Real.exp (P * v)

lemma taut_eq' (v : Phase) : taut e (A v) = E(r.κ) * taut e v := by
  simpa only [h.fixed, h.mult] using h.lives.taut_pRay_unit h.toFixed.unit v

lemma dtaut_eq' {v w : Phase} (hv : taut e v = 0) (hw : taut e w = 0) :
    dtaut (A v) (A w) = E(r.κ) * dtaut v w := by
  rw [← h.mult]
  exact h.lives.dtaut_pRay_unit h.toFixed.unit hv hw

lemma taut_of_taut_zero {b : ℝ} (hb : b < r.κ) {v : Phase}
    (hv : taut e (A v - E(b) • v) = 0) :
    taut e v = 0 := by
  rw [taut_eq, map_sub, map_smul, smul_eq_mul, ← taut_eq, ← taut_eq, h.taut_eq'] at hv
  exact (mul_eq_mul_right_iff.mp (sub_eq_zero.mp hv)).resolve_left
    (mul_exp_mono h.pos hb).ne'

lemma taut_zero {b : ℝ} (hb : b < r.κ) {v : Phase} (hv : A v = E(b) • v) :
    taut e v = 0 :=
  h.taut_of_taut_zero hb (by rw [hv, sub_self, taut_eq, map_zero])

lemma ortho {b : ℝ} {v : Phase} (hv : A v = E(b) • v) :
    e.2 ⬝ᵥ v.2 = 0 := by
  have h' := h.lives.p_phaseD_dot v
  rw [h.fixed, hv, Prod.smul_snd, dotProduct_smul, smul_eq_mul] at h'
  exact (mul_eq_zero.mp h').resolve_left (Real.exp_pos _).ne'

variable {J : Fin 2 → Phase} (hs : Slow P g e r J)
include hs

lemma slow_taut' (i : Fin 2) : taut e (J i) = 0 :=
  h.taut_zero (h.valid.b_small i) (hs.eigen i)

lemma slow_ortho' (i : Fin 2) : e.2 ⬝ᵥ (J i).2 = 0 :=
  h.ortho (hs.eigen i)

lemma fast_dual (i : Fin 2) {v : Phase} (hv : taut e v = 0) :
    dtaut (J i) (A v) = E(r.κ - r.b i) * dtaut (J i) v := by
  apply mul_left_cancel₀ (Real.exp_pos (P * r.b i)).ne'
  rw [← mul_assoc, ← Real.exp_add, ← mul_add, add_sub_cancel,
    ← h.dtaut_eq' (h.slow_taut' hs i) hv, hs.eigen]
  simp [dtaut_eq]

lemma slow_isotropic' (i j : Fin 2) : dtaut (J i) (J j) = 0 := by
  have hb : r.b j < r.κ - r.b i := by linarith [h.valid.half i, h.valid.half j]
  have hd := h.fast_dual hs i (h.slow_taut' hs j)
  rw [hs.eigen, dtaut_eq, map_smul, smul_eq_mul] at hd
  exact (mul_eq_mul_right_iff.mp hd).resolve_left (mul_exp_mono h.pos hb).ne

lemma slow_self (i : Fin 2) : phaseD (pRay g) 0 e 0 (J i) = J i := by
  rw [phaseD_p_self, fderiv_normed_fix h.toFixed.unit (h.slow_ortho' hs i)]

lemma positive : Positive (angular J) := by
  simpa only [h.slow_self hs] using hs.positive 0 ⟨le_rfl, h.pos.le⟩

lemma slow_ne (i : Fin 2) : J i ≠ 0 := by
  intro hi
  have hp : 0 < (J i).1 i.succ := (h.positive hs).diag i
  rw [hi] at hp
  exact lt_irrefl (0 : ℝ) hp

lemma fast_exists (i : Fin 2) :
    ∃ v, v ≠ 0 ∧ A v = E(r.κ - r.b i) • v := by
  apply SimpleSpectrum.exists_eigen (0, Pi.single i.succ 1)
  intro v hv
  have ht : taut e v = 0 :=
    h.taut_of_taut_zero (sub_lt_self _ (h.valid.b_pos i)) (by rw [hv]; simp [taut])
  have hd : dtaut (J i) (0, Pi.single i.succ 1) = 0 := by
    rw [← hv, dtaut_eq, map_sub, map_smul, smul_eq_mul, ← dtaut_eq, ← dtaut_eq,
      h.fast_dual hs i ht, sub_self]
  apply (h.positive hs).diag i |>.ne'
  change (J i).1 i.succ = 0
  simpa [dtaut, taut] using hd

omit hs in
lemma top_exists : ∃ v, v ≠ 0 ∧ A v = E(r.κ) • v := by
  apply SimpleSpectrum.exists_eigen (e.2, 0)
  intro v hv
  have hd : taut e (e.2, 0) = 0 := by
    rw [← hv, taut_eq, map_sub, map_smul, smul_eq_mul, ← taut_eq, ← taut_eq, h.taut_eq', sub_self]
  exact h.lives.start.2 (dotProduct_self_eq_zero.mp hd)

lemma spectrum_basis :
    ∃ S : SimpleSpectrum A (r.spectrum P), ∀ i, S.basis (slowIndex i) = J i := by
  choose F hF0 hF using h.fast_exists hs
  obtain ⟨t, ht0, ht⟩ := h.top_exists
  let B : Fin 6 → Phase := ![radial e, J 0, J 1, F 1, F 0, t]
  have hB (i : Fin 6) : B i ≠ 0 ∧ A (B i) = r.spectrum P i • B i := by
    fin_cases i
    · change radial e ≠ 0 ∧ A (radial e) = (0 : ℝ) • radial e
      exact ⟨fun he => h.lives.start.2 (congrArg Prod.snd he),
        by rw [h.lives.p_phaseD_radial, zero_smul]⟩
    · exact ⟨h.slow_ne hs 0, hs.eigen 0⟩
    · exact ⟨h.slow_ne hs 1, hs.eigen 1⟩
    · exact ⟨hF0 1, hF 1⟩
    · exact ⟨hF0 0, hF 0⟩
    · exact ⟨ht0, ht⟩
  obtain ⟨S, hS⟩ := SimpleSpectrum.exists_of (by simp [Phase, V])
    (h.valid.spectrum_mono h.pos).injective B hB
  exact ⟨S, fun i => by rw [hS]; fin_cases i <;> rfl⟩

omit hs

/-- The slow eigendirections are killed uniquely under their normalizations. -/
lemma slow_zero (i : Fin 2) {v : Phase} (hv : A v = E(r.b i) • v)
    (hz : v.1 i.succ = 0) : v = 0 := by
  obtain ⟨J, hs⟩ := h.slow
  obtain ⟨S, hS⟩ := h.spectrum_basis hs
  let D : Phase →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i.succ).comp (ContinuousLinearMap.fst ℝ (V 3) (V 3))
  have hd : D (S.basis (slowIndex i)) ≠ 0 := by rw [hS]; exact ((h.positive hs).diag i).ne'
  exact S.unique_zero hd (by rw [spectrum_slow]; exact hv) hz

lemma spectrum : Nonempty (SimpleSpectrum A (r.spectrum P)) := by
  obtain ⟨_, hs⟩ := h.slow
  exact (h.spectrum_basis hs).nonempty

lemma hyperbolic {v : Phase} (hv : A v = v) : v = 0 := by
  obtain ⟨S⟩ := h.spectrum
  by_contra hne
  exact h.valid.spectrum_ne_one h.pos (S.eigen_mem hne (by rw [hv, one_smul]))

lemma contact_eigen (i : Fin 2) {b : ℝ} (hb : b = r.b i ∨ b = r.κ - r.b i) :
    ∃ v : Phase, v ≠ 0 ∧ A v = E(b) • v ∧ taut e v = 0 ∧ e.2 ⬝ᵥ v.2 = 0 := by
  obtain ⟨J, hs⟩ := h.slow
  rcases hb with rfl | rfl
  · exact ⟨_, h.slow_ne hs i, hs.eigen i, h.slow_taut' hs i, h.slow_ortho' hs i⟩
  · obtain ⟨v, hv, he⟩ := h.fast_exists hs i
    exact ⟨_, hv, he, h.taut_zero (sub_lt_self _ (h.valid.b_pos i)) he, h.ortho he⟩

lemma unique {r' : Rates} (h' : Red a P g e r') : r' = r := by
  obtain ⟨S⟩ := h.spectrum
  obtain ⟨T⟩ := h'.spectrum
  have hs := h.valid.spectrum_mono h.pos
  have ht := h'.valid.spectrum_mono h.pos
  apply Rates.ext
  · exact (mul_exp_mono h.pos).injective (h'.mult.symm.trans h.mult)
  · funext i
    have he := le_antisymm (T.ordered_le S ht hs (slowIndex i)) (S.ordered_le T hs ht _)
    rw [spectrum_slow, spectrum_slow] at he
    exact (mul_exp_mono h.pos).injective he
  · exact mul_left_cancel₀ h.pos.ne' (h'.spin.symm.trans h.spin)

lemma present : Present a P g e := Classical.epsilon_spec ⟨_, h⟩

lemma read_eq : read a P g e = r := h.unique h.present

include hs in
lemma slow_dual' :
    ∃ D : Phase →L[ℝ] V 2,
      (∀ i, D (J i) = Pi.single i 1) ∧
      (∀ v i, D (A v) i = E(r.b i) * D v i) ∧
      D (radial e) = 0 := by
  obtain ⟨S, hS⟩ := h.spectrum_basis hs
  refine ⟨ContinuousLinearMap.pi fun i =>
    (S.basis.coord (slowIndex i)).toContinuousLinearMap, ?_, ?_, ?_⟩
  · have hinj : Function.Injective slowIndex := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    intro i
    funext j
    change S.basis.coord _ (J i) = _
    rw [← hS, S.basis.coord_apply, Module.Basis.repr_self_apply, Pi.single_apply]
    simp only [hinj.eq_iff, eq_comm]
  · intro v i
    rw [← spectrum_slow]
    exact S.dual _ v
  · funext i
    exact S.coord_zero (x := 0) (by rw [h.lives.p_phaseD_radial, zero_smul])
      (by rw [spectrum_slow]; exact (Real.exp_pos _).ne')

end Red

/-! ## Normalizing the slow basis -/

lemma Positive.mul_diagonal {A : Mat 2 2} (h : Positive A) (c : Fin 2 → ℝ)
    (hc : ∀ i, 0 < c i) : Positive (A * Matrix.diagonal c) := by
  constructor
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_pos h.det (Finset.prod_pos (fun i _ => hc i))
  · intro i
    rw [Matrix.mul_diagonal]
    exact mul_pos (h.diag i) (hc i)

/-- Positivity transfers for columns up to positive scalar multiples. -/
lemma Positive.transfer {A : Mat 2 2} (h : Positive A) {B : Mat 2 2}
    (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (he : ∀ i j, B i j = c j * A i j) :
    Positive B := by
  have : B = A * Matrix.diagonal c := by ext i j; rw [Matrix.mul_diagonal, he, mul_comm]
  exact this.symm ▸ h.mul_diagonal c hc

lemma Positive.angular {J K : Fin 2 → Phase} (h : Positive (angular J))
    (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (he : ∀ i, K i = c i • J i) :
    Positive (angular K) := by
  apply h.transfer c hc
  intro i j
  change (K j).1 i.succ = _
  rw [he]; rfl

lemma Slow.smul {J : Fin 2 → Phase} (hs : Slow P g e r J)
    (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) :
    Slow P g e r (fun i => c i • J i) where
  eigen i := by rw [map_smul, hs.eigen, smul_comm]
  positive t ht := (hs.positive t ht).angular c hc fun _ => map_smul _ _ _

namespace Red

variable (h : Red a P g e r)
include h

local notation "slow₀" => Frame.slow P g e r

lemma slow_spec : Slow P g e r slow₀ ∧ (angular slow₀).diag = 1 := by
  apply Classical.epsilon_spec (p := fun J => Slow P g e r J ∧ (angular J).diag = 1)
  obtain ⟨J, hJ⟩ := h.slow
  have hp := (h.positive hJ).diag
  refine ⟨_, hJ.smul (fun i => (angular J i i)⁻¹) (fun i => inv_pos.mpr (hp i)), ?_⟩
  funext i
  exact inv_mul_cancel₀ (hp i).ne'

lemma slow_ok : Slow P g e r slow₀ := h.slow_spec.1

lemma slow_diag (i : Fin 2) : (slow₀ i).1 i.succ = 1 :=
  congrFun h.slow_spec.2 i

lemma slow_multiple {i : Fin 2} {v : Phase}
    (he : phaseD (pRay g) 0 e P v = Real.exp (P * r.b i) • v) :
    v = (v.1 i.succ) • slow₀ i := by
  apply sub_eq_zero.mp
  apply h.slow_zero i
  · rw [map_sub, he, map_smul, h.slow_ok.eigen, smul_sub, smul_comm (v.1 i.succ)]
  · simp [h.slow_diag]

lemma slow_unique {J : Fin 2 → Phase} (hs : Slow P g e r J)
    (hd : (angular J).diag = 1) : J = slow₀ := by
  funext i
  have h1 : (J i).1 i.succ = 1 := congrFun hd i
  simpa only [h1, one_smul] using h.slow_multiple (hs.eigen i)

end Red

/-! ## Echoes -/

lemma wrap_period (hP : 0 < P) (t : ℝ) : ∃ n : ℤ, t + n • P ∈ Icc 0 P := by
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hP t 0).exists
  rw [zero_add] at hn
  exact ⟨n, Ico_subset_Icc_self hn⟩

lemma all_periodic (hP : 0 < P) (p : ℝ → Prop) (hp : ∀ t, p (t+P) ↔ p t)
    (h : ∀ t ∈ Icc 0 P, p t) (t : ℝ) : p t := by
  have he : Function.Periodic p P := fun t => propext (hp t)
  obtain ⟨n, hn⟩ := wrap_period hP t
  exact (he.zsmul n t).mp (h _ hn)

namespace Red

variable (h : Red a P g e r)
include h

lemma shift_eq : shift P g = g := funext h.periodic

lemma lives_all : ∀ t, Lives g 0 e t := by
  refine all_periodic h.pos _ (fun t => ?_) fun t ht =>
    h.lives.sub (by rwa [uIcc_of_le h.pos.le])
  rw [← h.lives.p_iff, h.fixed]
  simpa only [h.shift_eq, zero_add] using
    (lives_shift (g := g) (s := 0) (e := e) (t := t) P).symm

lemma point_regular (t : ℝ) : Regular g (point g e t) :=
  (h.lives_all t).finish.1

lemma ray_P : ray g 0 e P = rescale (Real.exp (-P * r.κ)) e := by
  have hm := h.mult
  rw [Bichar.mult, h.toFixed.unit, one_div] at hm
  rw [neg_mul, Real.exp_neg, ← hm, inv_inv]
  have hf : normed (ray g 0 e P) = e := h.fixed
  simpa only [hf] using (rescale_normed (ray g 0 e P)).symm

lemma echo (t : ℝ) :
    ray g 0 e (t + P) = rescale (Real.exp (-P * r.κ)) (ray g 0 e t) := by
  have hs := ray_shift P g 0 e t
  rw [h.shift_eq, zero_add] at hs
  rw [← h.lives.comp (h.lives_all _), h.ray_P, ray_rescale (Real.exp_pos _), hs]

lemma echo_point (t : ℝ) : point g e (t + P) = point g e t + tx P 0 := by
  rw [point, h.echo, point, tx_shift]; rfl

lemma periodic_dir : Function.Periodic (pRay g 0 e) P := by
  intro t
  rw [pRay, h.echo, normed_rescale (Real.exp_pos _)]
  rfl

lemma outward_all : ∀ t, 0 < (ray g 0 e t).2 0 := by
  refine all_periodic h.pos _ (fun t => ?_) h.outward
  rw [h.echo]
  exact mul_pos_iff_of_pos_left (Real.exp_pos _)

lemma reg {k : ℕ∞ω} (hr : RayReg P g e k) :
    ∀ t, ContDiffAt ℝ k g (point g e t) := by
  refine all_periodic h.pos _ (fun t => ?_) hr
  rw [h.echo_point]
  have step {x b : V 4} (hb : Function.Periodic g b)
      (hx : ContDiffAt ℝ k g (x + b)) : ContDiffAt ℝ k g x := by
    simpa only [Function.comp_def, hb _, id_eq] using
      hx.comp x (contDiffAt_id.add contDiffAt_const)
  exact ⟨step h.periodic, fun hc => step h.periodic.neg (by simpa)⟩

local notation "F" => phaseD (pRay g) 0 e

lemma echo_eigen {v : Phase} {c : ℝ} (hv : F P v = c • v) (t : ℝ) :
    F (t + P) v = c • F t v := by
  have hd := phaseD_p_shift P g 0 e t
  rw [h.shift_eq, zero_add] at hd
  rw [← h.lives.p_comp_phaseD (h.lives_all _), h.fixed, ← hd,
    ContinuousLinearMap.comp_apply, hv, map_smul]

lemma positive_all {J : Fin 2 → Phase} (hs : Slow P g e r J) :
    ∀ t, Positive (angular fun i => F t (J i)) := by
  refine all_periodic h.pos _ (fun t => ?_) hs.positive
  constructor
  · intro hp
    apply hp.angular (fun i => (Real.exp (P * r.b i))⁻¹) (fun _ => inv_pos.mpr (Real.exp_pos _))
    intro i
    rw [h.echo_eigen (hs.eigen i), inv_smul_smul₀ (Real.exp_pos _).ne']
  · intro hp
    exact hp.angular _ (fun _ => Real.exp_pos _) fun i => h.echo_eigen (hs.eigen i) t

end Red

def roll (g : Met) (e : Phase) (t : ℝ) : ℝ :=
  turnVel g (point g e t) (slopeOf (ray g 0 e t).2)

lemma slopeOf_smul (p : V 3) {c : ℝ} (hc : c ≠ 0) :
    slopeOf (c • p) = slopeOf p := by
  simp only [slopeOf, Pi.smul_apply, smul_eq_mul, sp_smul, mul_inv_rev, mul_smul,
    inv_smul_smul₀ hc]

lemma roll_jet {t : ℝ} (h : Lives g 0 e t) :
    roll g e t = Spin.turnJet 0 (g (point g e t)) (fderiv ℝ g (point g e t))
      (tx 1 (slopeOf (ray g 0 e t).2)) := by
  have hr : Regular g (point g e t) := h.finish.1
  exact turnVel_jet (hr.cd.differentiableAt (by decide)) (Spin.patch hr.sliced one_ne_zero)

lemma continuous_roll (hl : ∀ t, Lives g 0 e t)
    (hp : ∀ t, 0 < (ray g 0 e t).2 0) : Continuous (roll g e) := by
  have he : roll g e = _ := funext fun t => roll_jet (hl t)
  rw [he]
  rw [continuous_iff_continuousAt]
  intro t
  have hr : Regular g (point g e t) := (hl t).finish.1
  have hz : ContinuousAt (point g e) t := (hl t).base_deriv.continuousAt
  have hq : ContinuousAt (fun u => slopeOf (ray g 0 e u).2) t := by
    have h := (hl t).deriv.continuousAt.snd
    exact (((continuous_apply 0).continuousAt.comp h).inv₀ (hp t).ne').smul h.sp
  exact (Spin.cd_turnJet (m := 1) hr.sliced (by simp) _).continuousAt.comp
    (f := fun u => (g (point g e u), fderiv ℝ g (point g e u),
      tx 1 (slopeOf (ray g 0 e u).2)))
    ((hr.cd.continuousAt.comp hz).prodMk
      (((hr.cd.continuousAt_fderiv (by decide)).comp hz).prodMk
        (continuousAt_const.tx hq)))

lemma turn_zero (g : Met) (e : Phase) : turn g e 0 = 0 := by simp [turn]

lemma turn_hasDeriv (hl : ∀ t, Lives g 0 e t)
    (hp : ∀ t, 0 < (ray g 0 e t).2 0) (t : ℝ) :
    HasDerivAt (turn g e) (roll g e t) t :=
  ((continuous_roll hl hp).integral_hasStrictDerivAt _ t).hasDerivAt

namespace Red

variable (h : Red a P g e r)
include h

lemma periodic_roll : Function.Periodic (roll g e) P := by
  intro t
  rw [roll_jet (h.lives_all _), roll_jet (h.lives_all _), h.echo_point,
    h.periodic, h.echo, rescale_snd, slopeOf_smul _ (Real.exp_pos _).ne',
    ← fderiv_comp_add_right, show (fun x => g (x + tx P 0)) = g from h.shift_eq]

lemma echo_turn (t : ℝ) : turn g e (t + P) = turn g e t + P * r.ω := by
  have hc := continuous_roll h.lives_all h.outward_all
  have ht := intervalIntegral.integral_comp_add_right (a := 0) (b := t) (roll g e) P
  have he : (fun x => roll g e (x + P)) = roll g e := funext h.periodic_roll
  rw [he, zero_add] at ht
  rw [← h.spin, add_comm (turn g e t)]
  change _ = _ + ∫ x in 0..t, roll g e x
  rw [ht]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 P) (hc.intervalIntegrable P _)).symm

lemma ray_nsmul (n : ℕ) :
    ray g 0 e (n • P) = rescale (Real.exp (-(n • P) * r.κ)) e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, h.echo, ih, ← rescale_mul, ← Real.exp_add, ← add_mul]
    congr 4
    ring

lemma slow_repeat {J : Fin 2 → Phase} (hs : Slow P g e r J) (n : ℕ) :
    Slow (n • P) g e r J := by
  refine ⟨fun i => ?_, fun t _ => h.positive_all hs t⟩
  induction n with
  | zero => simpa only [zero_smul, zero_mul, Real.exp_zero, one_smul] using h.slow_self hs i
  | succ n ih =>
    rw [succ_nsmul, h.echo_eigen (hs.eigen i), ih, smul_smul, ← Real.exp_add, ← add_mul,
      add_comm P]

end Red

lemma periodic_tx_nsmul (hp : Function.Periodic g (tx P 0)) (n : ℕ) :
    Function.Periodic g (tx (n • P) 0) := by
  suffices tx (n • P) (0 : V 3) = n • tx P 0 by rw [this]; exact hp.nsmul n
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ n (tx P (0 : V 3)),
    ← tx_smul, smul_zero, smul_eq_mul]

lemma Red.repeat (h : Red a P g e r) {n : ℕ} (hn : 0 < n) :
    Red a (n • P) g e r where
  pos := nsmul_pos h.pos hn.ne'
  valid := h.valid
  periodic := periodic_tx_nsmul h.periodic n
  lives := h.lives_all _
  fixed := by rw [pRay, h.ray_nsmul, normed_rescale (Real.exp_pos _), normed_eq h.toFixed.unit]
  outward t _ := h.outward_all t
  slow := ⟨_, h.slow_repeat h.slow_ok n⟩
  mult := by
    rw [Bichar.mult, h.ray_nsmul, rescale_snd, rad_smul, h.toFixed.unit,
      abs_of_pos (Real.exp_pos _), mul_one, neg_mul, Real.exp_neg, one_div, inv_inv]
  spin := by
    clear hn
    induction n with
    | zero => simp [turn_zero]
    | succ n ih => rw [succ_nsmul, h.echo_turn, ih, add_mul]

lemma Red.slow_nsmul (h : Red a P g e r) {n : ℕ} (hn : 0 < n) :
    Frame.slow (n • P) g e r = Frame.slow P g e r :=
  ((h.repeat hn).slow_unique (h.slow_repeat h.slow_ok n) h.slow_spec.2).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

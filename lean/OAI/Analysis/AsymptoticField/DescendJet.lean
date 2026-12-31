module

public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
public import OAI.Analysis.AsymptoticField.Derivative
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import OAI.Analysis.AsymptoticField.Magnitude
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Descending jet bounds

Key point: at a point of a smooth representative domain, the Colombeau jet
bound from testing on a sharp ball is equivalent to growth bounds for
representative *operator norms*, even in nonstandard dimension — all
representative test directions of bounded size give genuine Colombeau
directions. `SMRepOn.cjet_iff_growth`; or, in terms of representative
jet sums allowing an arbitrary power slack in amplitude,
`SMRepOn.cjet_iff_jetAt`. The final section draws consequences for
representative families satisfying given jet budgets: simultaneous
descent of the function (as a smooth germ on an open domain) and its
jet bound.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

public section
namespace AsymptoticField

open Real (exp)

/-! ## Testing and one-dimensional strings -/

section

open Metric Set

variable [Scale]
  {Y : Type} {F : ℕ → Type} [Model Y F]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

variable (Y) in
/-- To test on bounded sets. -/
theorem test_norm {R : RepresentativeSequence ℝ} {r : 𝓡} (hr : Represents R r) {P : ∀ i, F i → Prop}
    (h : ∀ x (z : Y), Represents x z → ‖z‖ ≤ ‖r‖ →
      (Ev i, ‖x i‖ ≤ R i) → Ev i, P i (x i)) :
    Ev i, ∀ x, ‖x‖ ≤ R i → P i x := by
  refine holds_all_dep.mpr fun x => holds_imp.mpr fun hx => ?_
  obtain ⟨hz, hle⟩ := hr.capture_norm Y hx
  exact h _ _ hz hle hx

theorem Represents.ev_bound {x : ∀ i, F i} {z : Y} (hx : Represents x z)
    {R : RepresentativeSequence ℝ} {r : 𝓡} (hr : Represents R r) (hr0 : 0 ≤ r) (h : ‖z‖ < ‖r‖) :
    Ev i, ‖x i‖ ≤ R i := by
  have g : AsymptoticField.cmag z < r := lt_of_not_ge fun h' =>
    h.not_ge ((norm_mono hr0 h').trans_eq (norm_cmag _))
  exact (hx.cmag.lt hr g).mono fun _ hi => hi.le

omit [Scale] in
theorem test_range {k : ℕ} {P : ℕ → ℕ → Prop}
    (h : ∀ j ≤ k, Ev i, P i j) : Ev i, ∀ j ≤ k, P i j :=
  Filter.eventually_all_finite (finite_Iic k) |>.mpr h

variable {f : 𝓡 → Y} {g : ∀ i, ℝ → F i} {S : Set 𝓡} {z : 𝓡} {x : RepresentativeSequence ℝ}

theorem SMRepOn.iteratedDeriv (h : SMRepOn g f S) (hs : UniqueDiffOn 𝓡 S) (j : ℕ) :
    SMRepOn (fun i => iteratedDeriv j (g i))
      (AsymptoticField.cds S (List.replicate j 1) f) S := by
  rw [← List.ofFn_const]
  exact h.cds hs (u := fun _ _ => 1) (fun _ => Represents.one)

theorem SMRepOn.iteratedDeriv_represents (h : SMRepOn g f S) (hs : UniqueDiffOn 𝓡 S)
    (hx : Represents x z) (hz : z ∈ S) (hf : RegularAt f z) (j : ℕ) :
    Represents (fun i => _root_.iteratedDeriv j (g i) (x i))
      (AsymptoticField.cds univ (List.replicate j 1) f z) := by
  rw [← hf.cdr.cds_of_subset hs (subset_univ S) hz]
  exact (SMRepOn.iteratedDeriv h hs j).repOn hz hx

omit [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [ModelNorm Y F] in
theorem JetBound.bound_ones {D A : ℝ} (h : JetBound (closedBall 0 D⁻¹) f z A)
    (hD : 0 < D) (j : ℕ) :
    ‖cds univ (List.replicate j 1) f z‖ ≤ A * D ^ j := by
  let d := cpowN (Real.log D⁻¹)
  have hd : ‖d‖ = D⁻¹ := (norm_cpowN _).trans (Real.exp_log (inv_pos.mpr hD))
  have hs := h.reg.cdr.cds_smul_dirs (List.replicate j 1) d
  rw [List.map_replicate, smul_eq_mul, mul_one, List.length_replicate] at hs
  have k := h.bound (List.replicate j d) (fun v hv => by
    rw [(List.mem_replicate.mp hv).2, mem_closedBall_zero_iff, hd])
  rw [hs, norm_smul, norm_pow, hd, inv_pow] at k
  exact (inv_mul_le_iff₀ (pow_pos hD j)).mp k |>.trans_eq (mul_comm ..)

/-- A sharp-norm test implies an ordinary derivative bound with some slack.
Here the domain can be, for instance, a nondegenerate closed interval. -/
theorem SMRepOn.norm_iteratedDeriv (h : SMRepOn g f S) (hs : UniqueDiffOn 𝓡 S)
    (hx : Represents x z) (hz : z ∈ S) {D A : ℝ}
    (hf : JetBound (closedBall 0 D⁻¹) f z A) (hD : 0 < D)
    {R : RepresentativeSequence ℝ} {r : 𝓡} (hr : Represents R r) (hr0 : 0 ≤ r)
    {j : ℕ} (hA : A * D ^ j < ‖r‖) :
    Ev i, ‖_root_.iteratedDeriv j (g i) (x i)‖ ≤ R i :=
  (SMRepOn.iteratedDeriv_represents h hs hx hz hf.reg j).ev_bound hr hr0
    ((hf.bound_ones hD j).trans_lt hA)

end

/-! ## From representative growth -/

/-- Testing a multilinear norm bound on a product of balls. -/
theorem opNorm_le_on_ball {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {k : ℕ} {L : A [×k]→L[ℝ] B} {C r : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ u : Fin k → A, (∀ j, ‖u j‖ ≤ r) → ‖L u‖ ≤ C * r ^ k) :
    ‖L‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun m => ?_
  let u j := r • NormedSpace.normalize (m j)
  have hu j : ‖u j‖ ≤ r := by
    by_cases hj : m j = 0
    · simpa [u, hj] using hr.le
    · dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg hr.le,
        NormedSpace.norm_normalize hj, mul_one]
  have hrk := pow_pos hr k
  have hp : 0 ≤ (∏ j, ‖m j‖) / r ^ k :=
    div_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) hrk.le
  calc
    ‖L m‖ = ‖L fun j => (‖m j‖ / r) • u j‖ := by simp [u, smul_smul, hr.ne']
    _ = (∏ j, ‖m j‖) / r ^ k * ‖L u‖ := by
      rw [L.map_smul_univ, norm_smul, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Real.norm_of_nonneg hp]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h u hu) hp).trans_eq (by
      rw [mul_comm, mul_assoc, mul_div_cancel₀ _ hrk.ne'])

variable [Scale]
variable {X Y : Type} {E F : ℕ → Type} [Model X E] [Model Y F]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]
  {f : X → Y} {g : ∀ i, E i → F i} {x : X} {z : ∀ i, E i}
  {r a : ℝ} {s : Set X}

/-- Test on directions in a box; obtain ordinary derivative bounds with
a small slack in the cost. `P` describes the box in Col, `p` the boxes
in the ordinary spaces: we require that any sequence of test directions
in the latter represents a direction in the former. -/
theorem SMRepOn.test_box (h : SMRepOn g f s)
    (hs : UniqueDiffOn 𝓡 s) (hx : x ∈ s) (hz : Represents z x)
    {r : 𝓡} {R : RepresentativeSequence ℝ} (hr : Represents R r) (hr0 : 0 ≤ r)
    {p : ∀ i, E i → Prop} (P : X → Prop)
    (bound : ∀ l, (∀ w ∈ l, P w) → ‖AsymptoticField.cds s l f x‖ < ‖r‖)
    (capture : ∀ u, (Ev i, p i (u i)) → ∃ v : X, Represents u v ∧ P v) (k : ℕ) :
    Ev i, ∀ u : Fin k → E i, (∀ j, p i (u j)) →
      ‖iteratedFDeriv ℝ k (g i) (z i) u‖ ≤ R i := by
  refine holds_all_dep.mpr fun u => holds_imp.mpr fun hu => ?_
  choose v hv hv' using fun j => capture _ (hu.mono fun _ hi => hi j)
  have rep := (h.cds hs hv).repOn hx hz
  refine rep.ev_bound hr hr0 (bound _ ?_)
  intro w hw
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
  exact hv' j

/-- A cost of `exp a` at sharp radius `exp r` gives standard-order derivative
growth with (upper) rate `a - k * r` on representatives. -/
theorem SMRepOn.growth_of_box (h : SMRepOn g f s)
    (hs : UniqueDiffOn 𝓡 s) (hx : x ∈ s) (hz : Represents z x)
    (hj : ∀ l, (∀ w ∈ l, ‖w‖ ≤ exp r) → ‖AsymptoticField.cds s l f x‖ ≤ exp a)
    (k : ℕ) :
    (fun i => iteratedFDeriv ℝ k (g i) (z i)) ≼ scalePower (a - r * k) := by
  rw [growth_iff_le_scalePower]
  intro b hb
  have H := SMRepOn.test_box h hs hx hz (represents_cpowN (b + r * k)) (cpowN_pos _).le
    (p := fun i w => ‖w‖ ≤ scalePower r i) (fun w => ‖w‖ ≤ exp r)
    (fun l hl => (hj l hl).trans_lt (by
      rw [norm_cpowN]; exact Real.exp_lt_exp.mpr (sub_lt_iff_lt_add.mp hb)))
    (fun u hu => by
      rw [← norm_cpowN]; exact ⟨_, (represents_cpowN r).capture_norm X hu⟩) k
  rw [scalePower_add, scalePower_mul_natCast] at H
  exact H.mono fun _ hi => opNorm_le_on_ball (scalePower_pos ..) (scalePower_pos ..).le hi

/-- Colombeau jets on a sharp ball are exactly representative growth estimates. -/
theorem SMRepOn.cjet_iff_growth (h : SMRepOn g f s)
    (hs : IsOpen s) (hx : x ∈ s) (hz : Represents z x) :
    JetBound {v | ‖v‖ ≤ exp r} f x (exp a) ↔
      ∀ k : ℕ, (fun i => iteratedFDeriv ℝ k (g i) (z i)) ≼ scalePower (a - r * k) := by
  constructor
  · intro hj
    refine SMRepOn.growth_of_box h hs.uniqueDiffOn hx hz fun l hl => ?_
    rw [cds_of_mem_nhds (hs.mem_nhds hx)]
    exact hj.bound l hl
  · intro hD
    refine ⟨⟨s, hs, hx, h.regOn⟩, fun vs hv => ?_⟩
    let u (i : ℕ) (j : Fin vs.length) := reprSeq (vs.get j) i
    have hu j : Represents (fun i => u i j) (vs.get j) := represents_reprSeq _
    rw [← cds_of_mem_nhds (hs.mem_nhds hx), ← List.ofFn_get vs,
      ((h.cds hs.uniqueDiffOn hu).repOn hx hz).norm_le_exp_iff]
    have hp : u ≼ scalePower r := by
      rw [growth_iff_le_scalePower]
      intro b hb
      simp only [pi_norm_le_iff_of_nonneg (scalePower_pos ..).le, holds_all_fin]
      intro j
      exact growth_iff_le_scalePower.mp ((hu j).norm_le_exp_iff.mp (hv _ (List.get_mem ..))) b hb
    rw [← sub_add_cancel a (r * vs.length)]
    refine (hD _).mul_bound_scalePower (hp.mag.pow_scalePower _) (holds_of_all fun i => ?_)
    rw [Pi.pow_apply, mag, norm_pow, norm_norm]
    exact ContinuousMultilinearMap.le_opNorm_mul_pow_of_le _ le_rfl

/-- Smooth representatives of zero have rapidly decreasing derivatives. -/
theorem SMRepOn.iteratedFDeriv_rapid (h : SMRepOn g (fun _ : X => (0 : Y)) s)
    (hs : UniqueDiffOn 𝓡 s) (hx : x ∈ s) (hz : Represents z x) (k : ℕ) :
    Rapid (fun i => iteratedFDeriv ℝ k (g i) (z i)) := by
  intro b
  have H := SMRepOn.growth_of_box h (a := b) (r := 0) hs hx hz (fun l _ => by
    rw [cds_zero, norm_zero]; exact (Real.exp_pos _).le) k
  simpa only [zero_mul, sub_zero] using H

/-- A criterion by all **standard** orders. -/
theorem SMRep.cjet_of_growth (h : SMRep g f) (hz : Represents z x)
    (hD : ∀ k : ℕ, (fun i => iteratedFDeriv ℝ k (g i) (z i)) ≼ scalePower (a - r * k)) :
    JetBound {v | ‖v‖ ≤ exp r} f x (exp a) :=
  (SMRepOn.cjet_iff_growth h isOpen_univ trivial hz).mpr hD

/-! ## From ordinary jet norms -/

variable {R B : RepresentativeSequence ℝ} {σ : ℝ}

theorem growth_deriv_budget {k : ℕ} (hr : R⁻¹ ≼ scalePower (-r)) (hb : B ≼ scalePower a)
    (h : Ev i, 0 < R i ∧ JetBoundAt k σ (R i) (g i) (z i) (B i)) :
    (fun i => iteratedFDeriv ℝ k (g i) (z i)) ≼ scalePower (a - r * k) := by
  let C := (k.factorial : ℝ) ^ max 1 σ
  rw [sub_eq_add_neg, ← neg_mul, ← add_zero a]
  have hc : (fun _ => C) ≼ scalePower 0 := by rw [scalePower_zero]; exact Growth.const _
  apply ((hb.mul_scalePower hc).mul_scalePower (hr.pow_scalePower k)).mono
  refine h.mono fun i hi => (hi.2.iter_le hi.1 le_rfl).trans ?_
  rw [div_eq_mul_inv, ← inv_pow]
  exact le_abs_self _

theorem growth_iteratedFDeriv {k : ℕ}
    (h : ∀ b, a < b → Ev i, JetBoundAt k σ (scalePower r i) (g i) (z i) (scalePower b i)) :
    (fun i => iteratedFDeriv ℝ k (g i) (z i)) ≼ scalePower (a - r * k) := by
  rw [growth_iff_le_scalePower]
  intro c hc
  obtain ⟨b, hab, hbc⟩ := exists_between (sub_lt_iff_lt_add.mp hc)
  refine growth_iff_le_scalePower.mp ?_ c (sub_lt_iff_lt_add.mpr hbc)
  exact growth_deriv_budget (by rw [scalePower_neg]; exact .refl _) (.refl (scalePower b))
    ((h b hab).mono fun _ hi => ⟨scalePower_pos .., hi⟩)

/-- Pay an arbitrary slack in the growth rate to read off finite-order jet sums. -/
theorem ev_jetAt_of_growth {E F : ℕ → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {g : ∀ i, E i → F i} {z : ∀ i, E i}
    {k : ℕ} {b : ℝ} (σ : ℝ) (hab : a < b)
    (cd : Ev i, ContDiffAt ℝ k (g i) (z i))
    (h : ∀ j ≤ k, (fun i => iteratedFDeriv ℝ j (g i) (z i)) ≼ scalePower (a - r * j)) :
    Ev i, JetBoundAt k σ (scalePower r i) (g i) (z i) (scalePower b i) := by
  let u j i := jetWeight σ (scalePower r i) j * ‖iteratedFDeriv ℝ j (g i) (z i)‖
  suffices (∑ j ∈ Finset.range (k + 1), u j) ≼ scalePower a by
    filter_upwards [cd, this.lt_scalePower hab] with i ci hi
    rw [Finset.sum_apply] at hi
    exact ⟨ci, (le_abs_self _).trans hi.le⟩
  refine Growth.sum fun j hj => ?_
  have W : (fun i => jetWeight σ (scalePower r i) j) ≼ scalePower (r * j) := by
    rw [scalePower_mul_natCast, ← mul_one (scalePower r ^ j)]
    refine ((Growth.refl _).mul (Growth.const (jetWeight σ 1 j))).congr (holds_of_all fun i => ?_)
    rw [Pi.mul_apply, Pi.pow_apply, ← jetWeight_mul (scalePower_pos ..).le, mul_one]
  simpa only [add_sub_cancel] using!
    W.mul_scalePower (h j (Finset.mem_range_succ_iff.mp hj)).mag

/-- Read a Colombeau jet bound either from or into finite-order jet sums with
arbitrarily little slack, at any fixed choice of jet weight. -/
theorem SMRepOn.cjet_iff_jetAt (h : SMRepOn g f s)
    (hs : IsOpen s) (hx : x ∈ s) (hz : Represents z x) (σ : ℝ) :
    JetBound {v | ‖v‖ ≤ exp r} f x (exp a) ↔
      ∀ k : ℕ, ∀ b, a < b → Ev i, JetBoundAt k σ (scalePower r i) (g i) (z i) (scalePower b i) := by
  rw [SMRepOn.cjet_iff_growth h hs hx hz]
  constructor
  · intro hD k b hb
    have hsmooth := (h.tameOn hx hz).contDiffAt k
    exact ev_jetAt_of_growth σ hb hsmooth (fun j _ => hD j)
  · exact fun h k => growth_iteratedFDeriv (h k)

/-! ## Smooth descent at a given budget -/

/-- Smooth and funded at exponents `r` for radius and `a` for amplitude. -/
@[expose] def FundedJet (g : ∀ i, E i → F i) (z : ∀ i, E i) (r a : ℝ) : Prop :=
  ∀ k : ℕ, (Ev i, ContDiffAt ℝ k (g i) (z i)) ∧
    (fun i => iteratedFDeriv ℝ k (g i) (z i)) ≼ scalePower (a - r * k)

namespace FundedJet

/-- At the given derivative order the radius and amplitude budgets suffice.
They need not be the same sequences across different orders. -/
theorem at_order {k : ℕ} (hr : R⁻¹ ≼ scalePower (-r)) (hb : B ≼ scalePower a)
    (h : Ev i, 0 < R i ∧ JetBoundAt k σ (R i) (g i) (z i) (B i)) :
    (Ev i, ContDiffAt ℝ k (g i) (z i)) ∧
    (fun i => iteratedFDeriv ℝ k (g i) (z i)) ≼ scalePower (a - r * k) :=
  ⟨h.mono fun _ hi => hi.2.smooth, growth_deriv_budget hr hb h⟩

theorem of_budget (hr : R⁻¹ ≼ scalePower (-r)) (hb : B ≼ scalePower a)
    (h : ∀ k, Ev i, 0 < R i ∧ JetBoundAt k σ (R i) (g i) (z i) (B i)) :
    FundedJet g z r a :=
  fun k => at_order hr hb (h k)

theorem tame (h : FundedJet g z r a) : TameAt g z :=
  ⟨fun k => (h k).1, fun k => (h k).2.polyGrowth⟩

theorem jetNorm (h : FundedJet g z r a) (hf : SMRepOn g f s)
    (hs : IsOpen s) (hx : x ∈ s) (hz : Represents z x) :
    JetBound {v | ‖v‖ ≤ exp r} f x (exp a) :=
  (SMRepOn.cjet_iff_growth hf hs hx hz).mpr (fun k => (h k).2)

theorem univ (h : FundedJet g z r a) (hf : SMRep g f) (hz : Represents z x) :
    JetBound {v | ‖v‖ ≤ exp r} f x (exp a) :=
  h.jetNorm hf isOpen_univ trivial hz

variable (Y) in
theorem descendOn (hs : IsOpen s)
    (h : ∀ x ∈ s, ∀ z, Represents z x → FundedJet g z r a) :
    ∃ f : X → Y, SMRepOn g f s ∧ ∀ x ∈ s, JetBound {v | ‖v‖ ≤ exp r} f x (exp a) := by
  have t : TameOn g s := fun _ _ hx hz => (h _ hx _ hz).tame
  obtain ⟨f, hf⟩ := t.exists_sMRepOn Y
  exact ⟨f, hf, fun x hx => (h _ hx _ (represents_reprSeq x)).jetNorm hf hs hx (represents_reprSeq x)⟩

variable (X Y) in
theorem descend (h : ∀ z, FundedJet g z r a) :
    ∃ f : X → Y, SMRep g f ∧ ∀ x, JetBound {v | ‖v‖ ≤ exp r} f x (exp a) := by
  simpa only [Set.mem_univ, true_implies] using
    descendOn Y (isOpen_univ (X := X)) (fun _ _ z _ => h z)

end FundedJet

variable (Y) in
/-- A criterion for descent with jet bounds. -/
theorem jetNorm_descendOn (hs : IsOpen s)
    (h : ∀ x ∈ s, ∀ z, Represents z x → ∀ k : ℕ, ∀ b, a < b →
      Ev i, JetBoundAt k σ (scalePower r i) (g i) (z i) (scalePower b i)) :
    ∃ f : X → Y, SMRepOn g f s ∧ ∀ x ∈ s, JetBound {v | ‖v‖ ≤ exp r} f x (exp a) := by
  refine FundedJet.descendOn Y hs fun x hx z hz k => ?_
  specialize h x hx z hz k
  exact ⟨(h _ (lt_add_one a)).mono fun _ hi => hi.smooth, growth_iteratedFDeriv h⟩

variable (X Y) in
/-- Descend global jet bounds on representatives. The radius and amplitude
powers transfer to sharp scales in the Colombeau bound. -/
theorem jetNorm_descend
    (h : ∀ k : ℕ, Ev i, ∀ z, JetBoundAt k σ (scalePower r i) (g i) z (scalePower a i)) :
    ∃ f : X → Y, SMRep g f ∧ ∀ x, JetBound {v | ‖v‖ ≤ exp r} f x (exp a) := by
  exact FundedJet.descend X Y fun _ =>
    .of_budget (by rw [scalePower_neg]; exact .refl _) (.refl (scalePower a))
      (fun k => (h k).mono fun _ hi => ⟨scalePower_pos .., hi _⟩)

end AsymptoticField

end

end OAI.Analysis

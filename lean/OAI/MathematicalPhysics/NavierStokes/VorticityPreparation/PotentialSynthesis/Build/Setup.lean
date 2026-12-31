module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Build.LocalizationAndFourierTruncation
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.AlgebraOfAccessibleFields
import OAI.Algebra.BigOperators.SumPair

/-! # Truncation and setup

For a compactly supported function with Gevrey bounds `JB` at rate Z,
truncate at actual frequency order KZ. If K was taken sufficiently
late depending on precision parameter p, the error is `Faint`, even
in low-order derivatives.

Also: tools for reachability, small residuals, and estimates through
Bogovskii operators; local generation on a far ball.
-/

open OAI.Algebra.BigOperators OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.PotentialSynthesis.Build

open Set Metric Filter Analysis.AsymptoticField
open scoped ContDiff FastVector

section Errors
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Small errors -/

/-- Sufficiently small to be absorbed in a tiny leaf, even at cost
of polynomial factors. -/
def Faint (l : Levels) (x : RepresentativeSequence E) : Prop :=
  Cheap l.H (fun i => l.H i ^ (16 * l.p i) • x i)

namespace Faint

variable {l : Levels} {x y : RepresentativeSequence E} {a : RepresentativeSequence ℝ}

theorem zero : Faint l (fun _ => (0 : E)) := by simp [Faint, Cheap.const]

theorem congr (hx : Faint l x) (h : Ev i, y i = x i) : Faint l y :=
  Cheap.congr hx (h.mono fun _ hi => by rw [hi])

theorem of_norm_le (ha : Faint l a) (h : Ev i, ‖x i‖ ≤ a i) : Faint l x := by
  apply Cheap.of_norm_le ha
  internal i
  have hp := l.H.pos i
  rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (pow_nonneg hp.le _)]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hp.le _)

theorem add (hx : Faint l x) (hy : Faint l y) : Faint l (fun i => x i + y i) :=
  (Cheap.add hx hy).congr (holds_of_all fun _ => smul_add ..)

theorem mul {x : RepresentativeSequence ℝ} (ha : Cheap l.H a) (hx : Faint l x) :
    Faint l (fun i => a i * x i) :=
  (ha.mul hx).congr (holds_of_all fun _ => mul_left_comm ..)

theorem tiny (hx : Faint l x) : Ev i, ‖x i‖ ≤ (l.H i ^ (8 * l.p i))⁻¹ := by
  obtain ⟨c, hc⟩ := hx
  have hl := l.huge c
  internal i
  have hp₀ := l.H.pos i
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hp₀.le _),
    show 16 * l.p i = 8 * l.p i + 8 * l.p i by omega, pow_add, mul_assoc] at hc
  rw [← one_div, le_div_iff₀' (pow_pos hp₀ _)]
  refine le_of_mul_le_mul_left ?_ (pow_pos hp₀ (8 * l.p i))
  rw [mul_one]
  exact hc.trans (pow_le_pow_right₀ (l.H.one i) (by omega))

end Faint

/-! ## Index costs -/

abbrev Band (L T : ℝ) := Modes 3 ⌊L * T⌋₊

theorem band_card {L T : ℝ} (h : 1 ≤ L * T) :
    (Fintype.card (Band L T) : ℝ) ≤ (3 * (L * T)) ^ 3 := by
  rw [Fintype.card_coe, card_perModes]
  push_cast
  have := Nat.floor_le (zero_le_one.trans h)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [this, h]) _

theorem cheap_band {P : Rate} {L T : RepresentativeSequence ℝ} (hL : Cheap P L) (hT : Cheap P T)
    (h : Ev i, 1 ≤ L i * T i) :
    Cheap P (fun i => (Fintype.card (Band (L i) (T i)) : ℝ)) :=
  (((Cheap.const 3).mul (hL.mul hT)).pow 3).of_le
    (h.mono fun _ hi => ⟨Nat.cast_nonneg _, band_card hi⟩)

theorem band_freq {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (k : Band L T) :
    ‖perFreq L k.val‖ ≤ (3 * (2 * Real.pi)) * T := by
  have hk := (mem_perModes.mp k.prop).trans (Nat.floor_le (mul_nonneg hL.le hT))
  apply (norm_perFreq_le hL _).trans
  push_cast
  rw [mul_assoc 3 (2 * _), show (2 * Real.pi) * T = (2 * Real.pi / L) * (L * T) by field_simp]
  gcongr

/-! ## Coefficient mass for a fixed bump -/

open _root_.MeasureTheory

variable {f : R3 → E}

theorem band_mass {L T : ℝ} (hL : 0 < L) (h : 1 ≤ L * T) (hf : Integrable f)
    (hcf : Continuous f) :
    (∑ k : Band L T, ‖perHartley L f k‖) ≤
      (3 * T) ^ 3 * (2 * ∫ x, ‖f x‖) := by
  have hc (k : Band L T) :
      ‖perHartley L f k‖ ≤ (L ^ 3)⁻¹ * (2 * ∫ x, ‖f x‖) := by
    apply (norm_perHartley_le hL hcf k).trans
    rw [perAvg, smul_eq_mul, mul_left_comm]
    gcongr 2
    exact setIntegral_le_integral hf.norm (Eventually.of_forall fun _ => norm_nonneg _)
  apply (Finset.sum_le_sum (fun k _ => hc k)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (band_card h) (by positivity)).trans
  rw [mul_left_comm (3 : ℝ), mul_pow L, ← mul_assoc, mul_right_comm (L ^ 3),
    mul_inv_cancel₀ (pow_pos hL _).ne', one_mul]

/-! ## Truncation -/

def loss (k : ℕ) : ℝ := (k.factorial : ℝ) ^ 2

theorem jb_iter {Z : ℝ} (hZ : 1 ≤ Z) {x : R3} (hf : JB Z f x)
    {j k : ℕ} (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ Z * loss k * Z ^ k := by
  have hp := zero_lt_one.trans_le hZ
  apply ((hf k).iter_le (inv_pos.mpr hp) hj).trans
  norm_num [div_eq_mul_inv, loss, inv_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (Nat.factorial_le hj)) _) hp.le) (pow_le_pow_right₀ hZ hj)
    (by positivity) (by positivity)

def unitCost (k : ℕ) (Z : ℝ) : ℝ :=
  (k + 1) * (Z * loss k * Z ^ k)

theorem jb_unit {Z : ℝ} (hZ : 1 ≤ Z) {x : R3} (hf : JB Z f x) (k : ℕ) :
    JetBoundAt k 1 1 f x (unitCost k Z) :=
  jetAt_unit (hf k).smooth (fun _ => jb_iter hZ hf)

theorem unitCost_cheap {P : Rate} {Z : RepresentativeSequence ℝ} (h : Cheap P Z) (k : ℕ) :
    Cheap P (fun i => unitCost k (Z i)) :=
  (Cheap.const _).mul ((h.mul (.const _)).mul (h.pow _))

/-- Truncate at frequency count `L * (Z*K)`. -/
abbrev cutIndex (L Z K : ℝ) := ⌊L * (Z * K)⌋₊

/-- Number of spare derivatives used in the tail estimate.
Each gains a factor of K⁻¹, so p × 16p already give H^(-16p).
The threshold ensures even nonstandard factorial losses are cheap. -/
def order (p : ℕ) := p * (16 * p) + 4

def err (p : ℕ) (L Z K : ℝ) : ℝ :=
  4 * (8 * (5 * (L * (Z * K))) ^ 3 * (Z * loss (order p + 3) * Z ^ 3)) * (K ^ order p)⁻¹

theorem truncate [CompleteSpace E] {r L Z K : ℝ} (hL : 1 ≤ L) (hZ : 1 ≤ Z) (hK : 1 ≤ K)
    (hf : ∀ x, JB Z f x)
    (hs : tsupport f ⊆ closedBall 0 r) (hr : r < L / 2) (p : ℕ) :
    JetBoundOn 3 1 1 (f - perTrunc L (cutIndex L Z K) f) (perBox L) (err p L Z K) := by
  intro x hx
  have hm : 3 < order p := by unfold order; omega
  have hc := contDiff_iff_contDiffAt.mpr fun y => (hf y).smooth
  apply unit_jet (hc.sub (contDiff_perTrunc ..))
  intro j hj
  apply (error_norm (zero_lt_one.trans_le hL) hr (subset_closure.trans hs) hc hm j
    (fun y => jb_iter hZ (hf y) (Nat.add_le_add_left hj _))
    (one_le_mul_of_one_le_of_one_le hL (one_le_mul_of_one_le_of_one_le hZ hK)) hx).trans
  apply le_of_eq
  have hp := zero_lt_one.trans_le hZ
  have hp' := zero_lt_one.trans_le hK
  unfold err
  rw [inv_pow, mul_pow Z, pow_add]
  norm_num
  field_simp

def threshold (p : ℕ) : ℝ := max (loss (order p + 3)) p

theorem err_faint {l : Levels} (ht : Ev i, threshold (l.p i) ≤ l.K i)
    {L Z : RepresentativeSequence ℝ} (hL : Cheap l.H L) (hZ : Cheap l.H Z) :
    Faint l (fun i => err (l.p i) (L i) (Z i) (l.K i)) := by
  have lossCheap : Cheap l.H (fun i => loss (order (l.p i) + 3)) :=
    l.KH.of_le (ht.mono fun _ hi => ⟨sq_nonneg _, (max_le_iff.mp hi).1⟩)
  have vol := ((Cheap.const 5).mul (hL.mul (hZ.mul l.KH))).pow 3
  apply Faint.mul ((Cheap.const 4).mul
    (((Cheap.const 8).mul vol).mul ((hZ.mul lossCheap).mul (hZ.pow 3))))
  apply (Cheap.const 1).of_le
  refine holds_of_all fun i => ?_
  have hp := l.K.pos i
  have hh := l.H.pos i
  rw [smul_eq_mul]
  refine ⟨by positivity, ?_⟩
  rw [← div_eq_mul_inv, div_le_one (pow_pos hp _)]
  apply (pow_le_pow_left₀ hh.le (l.order i).2.2.2 _).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (l.K.one i) (Nat.le_add_right ..)

end Errors

open scoped Topology

/-! ## Setup -/

/-- Quantitative synthesis problem. -/
structure Setup (s : Scene) (r W : RepresentativeSequence ℝ) (R : s.Fields → Prop) : Prop
    extends s.Ball r W, s.Engine R where
  late : Ev i, threshold (s.l.p i) ≤ s.l.K i

section
variable {s : Scene} {v w : s.Fields}

/-- Uniform jet bound. -/
theorem uniform_global {P : Rate}
    (h : ∀ (j : s.Keys) x, JGood P (fun i => v i (j i)) x) :
    ∃ c : ℕ, Ev i, ∀ j x, JB (P i ^ c) (v i j) x := by
  obtain ⟨c, hc⟩ := JGood.uniform P (fun i (a : s.J i × R3) => v i a.1) (fun _ a => a.2)
    (fun _ => h ..)
  exact ⟨c, hc.mono fun _ hi j x => hi (j, x)⟩

theorem solid_sub (hv : s.Solid v) (hw : s.Solid w) : s.Solid (v - w) where
  support := by
    filter_upwards [hv.support, hw.support] with i hv hw j x hx
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hv j x hx, hw j x hx, sub_self]
  solenoidal := by
    filter_upwards [hv.solenoidal, hw.solenoidal, hv.spatial.smooth,
      hw.spatial.smooth] with i hv hw sv sw j
    funext x
    rw [Pi.sub_apply, Pi.sub_apply, coordDivergence_op.sub_pi ((sv j).differentiable (by simp) x)
      ((sw j).differentiable (by simp) x), hv, hw, sub_self, Pi.zero_apply]
  spatial j x := (hv.spatial j x).sub (hw.spatial j x)

/-- Reachability modulo faint errors. -/
def Approx (R : s.Fields → Prop) (v : s.Fields) : Prop :=
  ∃ w : s.Fields, R w ∧ ∀ (j : s.Keys) (x : RepresentativeSequence R3),
    Faint s.l (fun i => v i (j i) (x i) - w i (j i) (x i))

end

namespace Setup

variable {s : Scene} {r W : RepresentativeSequence ℝ} {R : s.Fields → Prop} (p : Setup s r W R)
include p
variable {v w : s.Fields}

theorem r_one : Ev i, 1 ≤ r i := p.bounds.mono fun _ h => h.1
theorem rW : Ev i, r i ≤ W i := p.bounds.mono fun _ h => h.2.1
theorem W_one : Ev i, 1 ≤ W i := p.bounds.mono fun _ h => h.1.trans h.2.1

theorem rN : Cheap s.l.N r :=
  s.l.N.cheap.of_le (p.bounds.mono fun _ h => ⟨zero_le_one.trans h.1, h.2.2.1⟩)

theorem WM : Cheap s.l.M W :=
  s.l.M.cheap.of_le (p.bounds.mono fun _ h => ⟨zero_le_one.trans (h.1.trans h.2.1), h.2.2.2⟩)

theorem cheap_point {x : RepresentativeSequence R3} (hx : Ev i, ‖x i‖ ≤ 6 * W i) :
    Cheap (s.l.weight x) x :=
  s.l.cheap_at_weight (((Cheap.const 6).mul p.WM).of_norm_le hx)

theorem k_large (b : ℝ) : Ev i, b ≤ s.l.K i := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  filter_upwards [p.late, s.l.huge n] with i h h'
  exact hn.le.trans ((Nat.cast_le.mpr h').trans (max_le_iff.mp h).2)

/-- Correcting a fixed representative outside. -/
theorem correct {u v : RepresentativeSequence VF}
    (hu : s.Solid (fun i _ => u i)) (hv : R (fun i _ => v i))
    (he : Ev i, EqOn (u i) (v i) (ball 0 (W i))) : R (fun i _ => u i) := by
  have hd : R (fun i _ => u i - v i) := by
    refine p.leaf (solid_sub hu (p.solid hv)) ?_ (s.lip_const _)
    rw [p.allowed]
    refine he.mono fun i hi _ => ⟨none, 0, fun x hx => ?_⟩
    rw [Pi.sub_apply, hi hx, sub_self, zero_smul, Pi.zero_apply]
  apply p.congr (p.add hd hv)
  exact holds_of_all fun _ => funext fun _ => sub_add_cancel ..

theorem exact_of_approx (hv : s.Solid v) (h : Approx R v) : R v := by
  obtain ⟨w, hw, he⟩ := h
  have hd : R (v - w) := p.tiny (solid_sub hv (p.solid hw))
    (holds_all_dep.mpr fun j => holds_all.mpr fun x => (he j x).tiny)
  exact sub_add_cancel v w ▸ p.add hd hw

theorem sum_std {α : Type*} [Fintype α] (u : α → s.Fields) (h : ∀ a, R (u a)) :
    R (fun i j => ∑ a, u a i j) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction _ _ (fun _ _ => p.add) p.zero (fun a _ => h a)

theorem approx_add (hv : Approx R v) (hw : Approx R w) : Approx R (v + w) := by
  obtain ⟨v', hv', hv⟩ := hv
  obtain ⟨w', hw', hw⟩ := hw
  exact ⟨_, p.add hv' hw', fun j x => ((hv j x).add (hw j x)).congr
    (holds_of_all fun _ => add_sub_add_comm ..)⟩

theorem approx_sum {α : Type*} (t : Finset α) (u : α → s.Fields) (h : ∀ a, Approx R (u a)) :
    Approx R (∑ a ∈ t, u a) :=
  Finset.sum_induction _ _ (fun _ _ => p.approx_add)
    ⟨_, p.zero, fun _ _ => Faint.zero.congr (holds_of_all fun _ => sub_self _)⟩ (fun a _ => h a)

variable {α : ℕ → Type} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]

theorem sum_N (u : ∀ i, α i → s.J i → VF)
    (hc : Cheap s.l.N (fun i => (Fintype.card (α i) : ℝ)))
    (h : ∀ a : ∀ i, α i, R (fun i => u i (a i))) :
    R (fun i j => ∑ k, u i k j) := by
  refine p.sum (hc.weaken s.l.NH) h (fun j x => ?_)
  exact (JGood.sum (hc.weaken s.l.N_weight) (fun a =>
    (p.solid (h a)).spatial j x)).congr (holds_of_all fun _ _ => Finset.sum_apply ..)

theorem sum_smul (u : ∀ i, α i → s.J i → VF) (c : ∀ i, α i → ℝ)
    (hc : Cheap s.l.H (fun i => (Fintype.card (α i) : ℝ)))
    (hm : Cheap s.l.N (fun i => ∑ k, |c i k|))
    (h : ∀ a : ∀ i, α i, R (fun i => u i (a i))) :
    R (fun i j => ∑ k, c i k • u i k j) := by
  refine p.sum hc (fun a => p.scale (h a) (hm.of_norm_le ?_)) (fun j x => ?_)
  · exact holds_of_all fun i => Finset.single_le_sum (f := fun k => |c i k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ _)
  · exact (JGood.sum_smul (hm.weaken s.l.N_weight) (fun a =>
      (p.solid (h a)).spatial j x)).congr (holds_of_all fun _ _ => Finset.sum_apply ..)

end Setup

/-! ## Lipschitz bounds and Bogovskii -/

/-- Propagate each data-dependence bound for construction stages
with a linear sup norm estimate. -/
theorem lip_of_bound {s : Scene}
    {v w : s.Fields} (hv : s.Lip v) {A : RepresentativeSequence ℝ} (ha : Cheap s.l.H A)
    (h : Ev i, ∀ (n : ℕ) (j : Fin n → s.J i) (c : Fin n → ℝ) (b : ℝ), 0 ≤ b →
      (∀ x, ‖∑ k, c k • v i (j k) x‖ ≤ b) →
      ∀ x, ‖∑ k, c k • w i (j k) x‖ ≤ A i * b) :
    s.Lip w := by
  obtain ⟨d, hd⟩ := hv
  obtain ⟨e, he⟩ := ha.bound
  refine ⟨e + d, ?_⟩
  filter_upwards [hd, he, h] with i hd he hi n j c b hnear hc x
  have hb := mul_nonneg (pow_nonneg (s.l.H.pos i).le d) (s.nonneg hnear)
  rw [pow_add, mul_assoc]
  exact (hi n j c _ hb (hd n j c b hnear hc) x).trans (mul_le_mul_of_nonneg_right he hb)

section
variable {L : RepresentativeSequence (VF → VF)}
  {U : RepresentativeSequence (Set R3)} {A δ : RepresentativeSequence ℝ}

theorem bog_lip {s : Scene}
    {v : s.Fields} (hv : s.Lip v) (hc : Ev i, ∀ j, Continuous (v i j))
    (h : Ev i, Bog.On ℝ (L i) (U i) univ (A i) (δ i)) (ha : Cheap s.l.H A) :
    s.Lip (fun i j => L i (v i j)) := by
  refine lip_of_bound hv ha ?_
  internal i
  intro n j c b _ hb x
  let u : Fin n → VF := fun k => c k • v i (j k)
  have g : Continuous (∑ k, u k) ∧ L i (∑ k, u k) x = ∑ k, c k • L i (v i (j k)) x := by
    apply sum_induction₂ (fun f z => Continuous f ∧ L i f x = z)
    · exact ⟨continuous_const, h.eq_zero (fun _ _ => rfl) trivial⟩
    · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a.add b, h.add a.continuousOn b.continuousOn trivial⟩
    · exact fun k _ => ⟨(hc _).const_smul _, h.smul _ (hc _).continuousOn trivial⟩
  rw [← g.2]
  exact h.norm_le g.1.continuousOn (fun y _ => by rw [Finset.sum_apply]; exact hb y) x trivial

theorem bog_good {P : Rate} {v : RepresentativeSequence VF}
    (h : Ev i, Bog.On ℝ (L i) (U i) univ (A i) (δ i)) (ha : Cheap P A)
    {b : ℝ} (hb : 0 < b) (hδ : Ev i, b⁻¹ ≤ δ i)
    (hv : ∀ x, (Ev i, x i ∈ U i) → JGood P v x) (y : RepresentativeSequence R3) :
    JGood P (fun i => L i (v i)) y := by
  obtain ⟨c, hc⟩ := uniform_exists (fun i x c => x ∈ U i → JB (P i ^ c) (v i) x)
    (fun i _ _ _ hmn hm hx => (hm hx).mono_pow (P.one i) hmn) (fun x => by
      rcases holds_em (fun i => x i ∈ U i) with e | e
      · obtain ⟨c, hc⟩ := hv x e
        exact ⟨c, hc.mono fun _ hi _ => hi⟩
      · exact ⟨0, e.mono fun _ hi hx => (hi hx).elim⟩)
  have hp := P.pow_pos c
  refine JGood.of ((Cheap.const b).max (P.cheap_pow c)) (ha.mul (P.cheap_pow c))
    (holds_of_all fun _ => hb.trans_le (le_max_left ..)) ?_
  internal i
  intro k
  exact h.jetOn le_rfl (by positivity)
    ((inv_anti₀ hb (le_max_left ..)).trans hδ)
    (fun x hx => (hc x hx k).shrink (inv_anti₀ hp (le_max_right ..))) _ trivial

end

/-! ## Far generation -/

/-- Allowed amplitude of a wave (also a translation). -/
structure Amplitude (s : Scene) (b : ∀ i, s.J i → R3) : Prop where
  cheap : ∀ j : s.Keys, Cheap s.l.N (fun i => b i (j i))
  lip : s.Lip (fun i j _ => b i j)

theorem Amplitude.map {s : Scene} {b} (hb : Amplitude s b)
    {L : RepresentativeSequence (R3 →L[ℝ] R3)} (hL : Cheap s.l.N L) :
    Amplitude s (fun i j => L i (b i j)) where
  cheap j := (hL.norm.mul (hb.cheap j).norm).of_norm_le
    (holds_of_all fun _ => ContinuousLinearMap.le_opNorm ..)
  lip := by
    refine lip_of_bound hb.lip (hL.norm.weaken s.l.NH) ?_
    internal i
    intro n j c d _ hd x
    simp_rw [← map_smul, ← map_sum]
    exact ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hd x) (norm_nonneg _))

/-- Local agreement up through radius 2W, field fixed across keys. -/
def Far {s : Scene} (R : s.Fields → Prop) (W : RepresentativeSequence ℝ) (v : VF) : Prop :=
  ∃ u : RepresentativeSequence VF, R (fun i _ => u i) ∧ Ev i, EqOn (u i) v (ball 0 (2 * W i))

def extend (W : ℝ) : VF → VF := trim 0 (2 * W) (6 * W)

private theorem extend_on {W : ℝ} (h : 1 ≤ W) :
    Bog.On ℝ (extend W) (closedBall 0 (6 * W)) univ
      (Bog.totalCost * (6/4) ^ 2) ((6 * W - 2 * W) / Bog.totalCost) := by
  have hp : 0 < W := zero_lt_one.trans_le h
  have hh : 2 * W < 6 * W := mul_lt_mul_of_pos_right (by norm_num) hp
  rw [show (6 : ℝ) / 4 = 6 * W / (6 * W - 2 * W) by field_simp [sub_pos.mpr hh]; ring]
  exact Bog.trim_full ℝ 0 (by positivity) hh

theorem extend_eq {W : ℝ} (h : 1 ≤ W) (v : VF) :
    EqOn (extend W v) v (ball 0 (2 * W)) :=
  trim_eqOn (mul_pos zero_lt_two (zero_lt_one.trans_le h))
    (mul_lt_mul_of_pos_right (by norm_num) (zero_lt_one.trans_le h))

/-- Extend a translation, axis by axis. -/
def farConst (W : ℝ) (a : R3) : VF :=
  ∑ k, extend W (fun _ => a k • unitVec k)

theorem farConst_eq {W : ℝ} (h : 1 ≤ W) (a : R3) :
    EqOn (farConst W a) (fun _ => a) (ball 0 (2 * W)) := by
  intro x hx
  rw [farConst, Finset.sum_apply]
  simp_rw [extend_eq h _ hx]
  exact sum_unitVec a

namespace Setup

variable {s : Scene} {r W : RepresentativeSequence ℝ} {R : s.Fields → Prop} (p : Setup s r W R)
include p

private theorem far_extend {v : s.Fields}
    (hv : ∀ i j, ∃ k c, v i j = (c : ℝ) • instrument k)
    (hg : ∀ (j : s.Keys) P, Cheap P s.l.N → ∀ x, Cheap P x → JGood P (fun i => v i (j i)) x)
    (hl : s.Lip v) :
    R (fun i j => extend (W i) (v i j)) := by
  have harm i j : IsHarGrad3 (v i j) := by
    obtain ⟨k, c, e⟩ := hv i j
    rw [e]
    exact (instrument_harmonic k).smul c
  have on_ := p.W_one.mono fun _ hi => extend_on hi
  have h : Ev i, 0 < W i ∧ 0 < 2 * W i ∧ 2 * W i < 6 * W i := p.W_one.mono fun _ hi =>
    let hp := zero_lt_one.trans_le hi
    ⟨hp, mul_pos zero_lt_two hp, mul_lt_mul_of_pos_right (by norm_num) hp⟩
  refine p.leaf ⟨?_, ?_, ?_⟩ ?_ (bog_lip hl
    (holds_of_all fun i j => (harm i j).smooth.continuous) on_ (.const _))
  · rw [p.support]
    exact h.mono fun i hi j x => zero_of_support (trim_support hi.2.1 hi.2.2)
  · exact h.mono fun i hi j => trim_sol hi.2.1 hi.2.2 (harm i j)
  · intro j x
    -- In the outer case W itself is affordable at the spatial weight.
    rcases holds_em (fun i => ‖x i‖ < 2 * W i) with e | e
    · have hx := p.cheap_point ((e.and h).mono fun _ hi => (hi.1.trans hi.2.2.2).le)
      refine (hg j _ s.l.N_weight x hx).congr_germ ?_
      filter_upwards [e, p.W_one] with i hx hw
      exact (extend_eq hw _).eventuallyEq_of_mem
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx))
    · have hw : Cheap (s.l.weight x) W := by
        apply (s.l.weight x).cheap.of_le
        filter_upwards [e, p.bounds, h] with i e hb hw
        have h₁ : W i ≤ 2 * W i := le_mul_of_one_le_left hw.1.le one_le_two
        exact ⟨hw.1.le, le_min hb.2.2.2
          (le_max_of_le_right (h₁.trans (le_of_not_gt e)))⟩
      have hp := Bog.totalCost_pos
      refine bog_good on_ (.const _) hp ?_ (fun y hy => hg j _ s.l.N_weight y
        (((Cheap.const 6).mul hw).of_norm_le (hy.mono fun _ hi =>
          mem_closedBall_zero_iff.mp hi))) x
      filter_upwards [p.W_one] with i hw
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith only [hw]) hp.le
  · rw [p.allowed]
    filter_upwards [p.W_one] with i hw j
    obtain ⟨k, c, e⟩ := hv i j
    rw [e]
    exact ⟨k, c, (extend_eq hw _).mono (ball_subset_ball
      (le_mul_of_one_le_left (zero_le_one.trans hw) one_le_two))⟩

/-- Extended translations, with data dependence for wave generation. -/
theorem far_const {a} (ha : Amplitude s a) : R (fun i j => farConst (W i) (a i j)) := by
  refine p.sum_std _ fun k => ?_
  have h := ha.map (.const ((EuclideanSpace.proj k).smulRight (unitVec k)))
  exact p.far_extend (fun _ _ => ⟨some k, _, rfl⟩)
    (fun j _ hN _ _ => JGood.const ((h.cheap j).weaken hN)) h.lip

theorem seed : Seed (Far R W) where
  add := by
    rintro _ _ ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨u + v, p.add hu hv, (eu.and ev).mono fun _ hi _ hx =>
      congrArg₂ (· + ·) (hi.1 hx) (hi.2 hx)⟩
  scale := by
    rintro c _ ⟨u, hu, eu⟩
    exact ⟨c • u, p.scale hu (.const _),
      eu.mono fun _ hi _ hx => congrArg (c • ·) (hi hx)⟩
  bracket := by
    rintro _ _ ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨fun i => lieBracket (u i) (v i), p.bracket hu hv,
      (eu.and ev).mono fun _ hi => bracket_eqOn isOpen_ball hi.1 hi.2⟩
  const a := ⟨fun i => farConst (W i) a,
    p.far_const ⟨fun _ => .const _, s.lip_const _⟩,
    p.W_one.mono fun _ hi => farConst_eq hi _⟩
  quad := ⟨fun i => extend (W i) Q, p.far_extend (fun _ _ => ⟨none, 1, by rw [one_smul]; rfl⟩)
    (fun _ _ _ _ h => by
      rw [Q_eq]
      exact ((JGood.id h).bilin strain (JGood.id h)).const_smul (.const _))
    (s.lip_const _), p.W_one.mono fun _ hi => extend_eq hi _⟩

end Setup
end VorticityPreparation.PotentialSynthesis.Build

end

end OAI.MathematicalPhysics.NavierStokes

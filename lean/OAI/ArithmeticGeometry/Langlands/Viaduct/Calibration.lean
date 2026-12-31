module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Exposure
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Develop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.UFrame.SpotRadon

/-!
# Calibrating all spots

By first-moment control of three nonnegative errors:

* the excess on the high side;
* the excess on the low side;
* half defect on a mixed pair. Dyadic monotonicity also gives the
  same mean limit through any fixed number of aperture decrements.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Filter _root_.MeasureTheory ArithmeticIntersections Arith
open scoped Topology

namespace Camera.Spot

variable {c : Camera} {B : Base} (w : c.Spot B)

private theorem tends_zero {f : FrameNo → PPoint B.P → ℝ}
    (hn : ∀ i q, 0 ≤ f i q) (hi : ∀ i, Integrable (f i) (c.draw B i))
    (h : Tendsto (fun i => ∫ q, f i q ∂(c.draw B i)) c.frame.f (𝓝 0)) :
    Tendsto (fun z => f z.1 z.2) w.f (𝓝 0) :=
  tendsto_order.mpr
    ⟨fun _ hb => .of_forall fun _ => hb.trans_le (hn ..), fun _ hb =>
      w.le_tail (UFrame.tail_eventually_lt (c.thick B) (.of_forall hi)
        (.of_forall fun i => .of_forall (hn i)) h hb)⟩

end Camera.Spot

namespace Exposure

section Excess

variable {B : Base} [B.R.NeutralTensor] {X : B.R.N}

private theorem integrable_excess (x y : B.R.wires.pred X) (k)
    (μ : Measure (PPoint B.P)) [IsFiniteMeasure μ] :
    Integrable (fun q => (shoot k q).excess x y) μ :=
  (integrable_pair x y k μ).sub (integrable_const _)

private def error (x y : B.R.wires.pred X) (k p) :=
  (B.prime p).canSpec.excess (-dur k p) 0 (B.R.ofN X) x y

private theorem error_eq (x y : B.R.wires.pred X) (k p) :
    error x y k p = total x y k p - rk (x ⊓ y) * (deltaPrime p * aperture k) := by
  have e : width (-dur k p) 0 = deltaPrime p * aperture k := by
    simp [width, (dur_pos k p).le]
    exact mul_comm _ _
  rw [error, Specialization.excess, e, mul_comm (rk _)]
  rfl

private theorem integral_excess (x y : B.R.wires.pred X) (I : Band) (k n) (h : 0 < I.mass n) :
    (∫ q, (shoot k q).excess x y ∂I.draw n B) =
      (∑ p ∈ I.win n, error x y k p) / (I.mass n * aperture k) := by
  have := I.draw_prob n B h
  change (∫ q, pair x y k q - rk (x ⊓ y) ∂I.draw n B) = _
  rw [integral_sub (integrable_pair ..) (integrable_const _), integral_const,
    probReal_univ, one_smul, eq_div_iff (mul_pos h (aperture_pos k)).ne',
    sub_mul, integral_draw_pair _ _ _ _ _ h]
  rw [Band.mass, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (error_eq ..).symm

variable [(p : Nat.Primes) → (B.prime p).canSpec.Good]

private theorem error_nonneg (x y : B.R.wires.pred X) (k p) :
    0 ≤ error x y k p :=
  Specialization.excess_nonneg ..

section
variable [B.Regular] [B.R.Excess]

private theorem sum_error_le (k) {x y : B.R.wires.pred X}
    (hx : (B.R.ofN X).Rational x) (hy : (B.R.ofN X).Rational y) (t) :
    ∑ p ∈ t, error x y k p ≤ -((B.R.ofN X).d x).toReal - ((B.R.ofN X).d y).toReal := by
  have h := sum_weight_mul_excess_le B.coprime_prime (fun p => (B.prime p).canSpec)
    t (fun p => -dur k p) (fun _ => 0) hx hy
  simp only [B.weight_prime, one_mul] at h
  rw [neg_eq_zero_sub]
  apply h.trans
  gcongr
  exact add_nonpos (EReal.toReal_nonpos ((B.R.neutral_ofN X).nonpos _))
    (EReal.toReal_nonpos ((B.R.neutral_ofN X).nonpos _))

private theorem high_error {x y : B.R.wires.pred X}
    (hx : (B.R.ofN X).Rational x) (hy : (B.R.ofN X).Rational y)
    (k) (I : Band) :
    Tendsto (fun n => ∑ p ∈ I.win n, error x y k p) atTop (𝓝 0) :=
  (tendsto_sum_returnWindow I.bddBelow (error_nonneg x y k) (sum_error_le k hx hy)).comp
    tendsto_natCast_atTop_atTop

private theorem low_error {U : UFrame ℕ} {x y : ℕ → B.R.wires.pred X}
    (hx : Cheap U x) (hy : Cheap U y) (k) (I : Band) :
    Tendsto (fun n => ∑ p ∈ I.win n, error (x n) (y n) k p) U.f (𝓝 0) := by
  have h := hx.tendsto.neg.sub hy.tendsto
  rw [sub_zero, neg_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => Finset.sum_nonneg fun _ _ => error_nonneg ..)
    (fun n => sum_error_le k (hx.rat n) (hy.rat n) _)

end

private theorem excess_of_error [BandKit] [EvalRank] {c : Camera} (w : c.Spot B)
    (x y : ℕ → B.R.wires.pred X)
    (h : ∀ k (I : Band),
      Tendsto (fun n => ∑ p ∈ I.win n, error (x n) (y n) k p) c.U.f (𝓝 0)) :
    Tendsto (fun z : Scene B => z.shot.excess (x z.n) (y z.n)) w.f (𝓝 0) := by
  refine w.tends_zero (f := fun i q => (shoot i.k q).excess (x i.n) (y i.n))
    (fun _ _ => Shot.excess_nonneg ..) (fun _ => integrable_excess ..) ?_
  apply c.of_inner
  intro k j
  have m := (BandKit.tendsto_mass (c.band j)).mono_left c.center
  have t := (h k (c.band j)).div (m.mul_const (aperture k))
    (mul_pos (c.band j).length_pos (aperture_pos k)).ne'
  rw [zero_div] at t
  exact t.congr' ((m.eventually (lt_mem_nhds (c.band j).length_pos)).mono fun n hn =>
    (integral_excess _ _ _ _ _ hn).symm)

end Excess


private theorem common_limit {I : Type} (V : UFrame I) (W : UFrame ℕ)
    (f : ℕ → I → ℝ) {C : ℝ}
    (hb : ∀ k i, f k i ∈ Set.Icc 0 C) (hm : ∀ i, Monotone (f · i)) :
    ∃ r, ∀ s : ℕ → ℕ, Tendsto s W.f atTop →
      Tendsto (fun z : ℕ × I => f (s z.1) z.2) (W.prod V).f (𝓝 r) := by
  have each (k) : ∃ r ∈ Set.Icc 0 C, Tendsto (f k) V.f (𝓝 r) :=
    isCompact_Icc.ultrafilter_le_nhds (V.ultra.map (f k))
      (le_principal_iff.mpr (show ∀ᶠ i in V.f, _ from .of_forall (hb k)))
  choose r hr tr using each
  have mono : Monotone r :=
    fun _ _ h => le_of_tendsto_of_tendsto' (tr _) (tr _) (fun i => hm i h)
  have bdd : BddAbove (Set.range r) := ⟨C, by rintro _ ⟨k, rfl⟩; exact (hr k).2⟩
  refine ⟨⨆ k, r k, fun s hs A hA => ?_⟩
  have t := ((tendsto_atTop_ciSup mono bdd).comp hs).eventually (eventually_eventually_nhds.mpr hA)
  exact (W.eventually_prod).mpr (t.mono fun k hk => tr (s k) hk)


variable {B : Base} [B.R.NeutralTensor] {X : B.R.N}

private theorem meanBound (x y : B.R.wires.pred X) (I : Band) (k n) :
    (∫ q, pair x y k q ∂I.draw n B) ∈ Set.Icc 0 (B.R.wires.mass X) := by
  refine ⟨integral_nonneg fun _ => (pair_mem ..).1, ?_⟩
  refine (integral_mono (integrable_pair ..)
    (integrable_const _) (fun q => (pair_mem x y k q).2)).trans ?_
  rw [integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left (B.R.wires.mass_nonneg _) (ENNReal.toReal_le_of_le_ofReal
    zero_le_one (by rw [ENNReal.ofReal_one]; exact I.draw_le_one ..))

variable [(p : Nat.Primes) → (B.prime p).canSpec.Good]

private theorem exists_mean (c : Camera) (x : B.R.wires.pred X) (y : ℕ → B.R.wires.pred X) :
    ∃ r, ∀ s : ℕ → ℕ, Tendsto s c.W.f atTop →
      Tendsto (fun i : FrameNo => ∫ q, pair x (y i.n) (s i.k) q ∂c.draw B i) c.frame.f (𝓝 r) := by
  apply common_limit (c.V.prod c.U) c.W (fun k z =>
    ∫ q, pair x (y z.2) k q ∂(c.band z.1).draw z.2 B) (fun _ _ => meanBound ..)
  intro i a b hab
  exact integral_mono (integrable_pair ..) (integrable_pair ..) (fun q => pair_mono _ _ q hab)


private theorem flat {c : Camera} (w : c.Spot B)
    (x : B.R.wires.pred X) (y : ℕ → B.R.wires.pred X) :
    Tendsto (fun z : Scene B => z.shot.z (z.shot.sp x ⊓ z.shot.sp (y z.n))) w.f (𝓝 0) := by
  simp only [Scene.shot, ← dyadic_z]
  apply w.tends_zero (f := fun i q => pair x (y i.n) (i.k + 1) q - pair x (y i.n) i.k q)
  · exact fun i q => sub_nonneg.mpr (pair_mono _ _ q (Nat.le_succ _))
  · exact fun i => (integrable_pair ..).sub (integrable_pair ..)
  obtain ⟨r, hr⟩ := exists_mean c x y
  simp only [integral_sub (integrable_pair ..) (integrable_pair ..)]
  simpa using (hr _ ((tendsto_add_atTop_nat 1).mono_left c.thin)).sub (hr id c.thin)


theorem overlap_tendsto [BandKit] [B.Regular] (c : Camera)
    (x : B.R.wires.pred X) (y : ℕ → B.R.wires.pred X) {r}
    (h : Tendsto (fun i : FrameNo => ∫ q, pair x (y i.n) i.k q ∂c.draw B i)
      c.frame.f (𝓝 r)) (m : ℕ) :
    Tendsto (fun i : FrameNo => overlap B (c.band i.j) (i.k - m) i.n x (y i.n))
      c.frame.f (𝓝 r) := by
  obtain ⟨r', hr⟩ := exists_mean c x y
  obtain rfl : r = r' := tendsto_nhds_unique h (hr id c.thin)
  have u : Tendsto (fun i : FrameNo => (c.band i.j).mass i.n / (c.band i.j).length)
      c.frame.f (𝓝 1) := by
    apply c.of_inner
    intro k j
    rw [← div_self (c.band j).length_pos.ne']
    exact ((BandKit.tendsto_mass (c.band j)).mono_left c.center).div_const _
  have t := (hr _ ((tendsto_sub_atTop_nat m).mono_left c.thin)).mul u
  rw [mul_one] at t
  refine t.congr' (Camera.eventually_frame.mpr (.of_forall fun k => .of_forall fun j => ?_))
  exact (((BandKit.tendsto_mass (c.band j)).mono_left c.center).eventually
    (lt_mem_nhds (c.band j).length_pos)).mono fun _ hn => (overlap_eq _ _ _ _ _ hn).symm

end Exposure

open Exposure

theorem Camera.Spot.calibrated {B : Base} [B.R.NeutralTensor] [B.Regular]
    [(p : Nat.Primes) → (B.prime p).canSpec.Good] [BandKit] [EvalRank] [B.R.Excess]
    {c : Camera} (w : c.Spot B) :
    Calibrated c.U w.u Scene.shot Scene.n where
  along := w.along
  high x y hx hy := excess_of_error w (fun _ => x) (fun _ => y)
    (fun k I => (high_error hx hy k I).mono_left c.center)
  low x y hx hy := excess_of_error w x y (low_error hx hy)
  flat := flat w

end OAI.ArithmeticGeometry.Langlands.Viaduct

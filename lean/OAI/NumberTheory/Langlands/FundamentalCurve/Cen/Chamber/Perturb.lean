module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Arrival
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Ballast

/-!
# Single-edge perturbation inequality

For profile P of reverse cost e and δ,t>0:
`(1−e/δ/t) · old ≤ new`
where the new chamber adds P, raises y width by νP+t, raises x width
by μP+2δ. No uniformity over backgrounds is needed to prove this exact
inequality.

Lower bound on the toll drop by exit, querying from x. Compare the cancellation
through the shuttle when querying from y.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter _root_.Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}
variable [T2Space G] [SecondCountableTopology G]
variable [KernelAPI]

namespace Chamber

variable [HighAPI] [ChargeTensorAPI] {T : Room R}
  (C : Chamber s T) (hn : T.Neutral)
  {M : Source s} {P : LProfile G} {e : ℝ} (h : Cost M P e)
  {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t)
  (a b : ℝ)

include hn h hd ht

lemma exitGain (F : LProfile G) (N : ℕ) (hN : 0 < N) (hr : t < N * F.mass) :
    let b' := b + P.mass + (δ + δ)
    let u := float M P t
    M.k.mult * (t - e / δ) * C.val M a b 0 ≤
      N * (C.toll M a b' u 0 P.rev - C.toll M a b' u F P.rev) := by
  intro b' u
  refine le_of_tendsto_of_tendsto'
    ((C.back hn M _ _ _).const_mul _)
    (((C.back_toll M _ _ _ _ _ hn).sub (C.back_toll M _ _ _ _ _ hn)).const_mul _) ?_
  intro z
  rw [tandem_free, tandem, LProfile.rev_zero, show b' = b + (P.mass+δ) + δ by dsimp [b']; ring]
  let y := M.seat a
  have ha := hn.pair y.neutral
  refine (mul_le_mul_of_nonneg_right (Ballast.lead_rank z h ht hd) (cap_nn ..)).trans ?_
  refine gate z ha.space _ (crest_le ..) (thick_crest ..)
    (tail T y u F) (by positivity) ?_ b hd
  intro V
  have ew : u.w - (P.rev.right z).mass = t := by
    rw [LProfile.mass_right, LProfile.mass_rev]
    exact add_sub_cancel_right ..
  exact (laws s).leave ha (rear T y) u (P.rev.right z) F V _ (crest_le ..) N hN
    (sub_pos.mp (ew.symm ▸ ht)) (ew.trans_lt hr)

/-- Raw form for a launch at any stage: keep the normalization
`N·mass ≈ t`, not dividing by `t-e/δ`. -/
lemma perturb_stage (n : ℕ) (L : Launch M P (t + P.moment) n)
    (hw : L.w = t + P.moment) :
    let b' := b + P.mass + (δ + δ)
    (t - e / δ) * C.val M a b 0 ≤
      (t + Margin.eps n) *
      (C.val M (a+(t+P.moment)) b' (tighten P n) +
        (Launch.deck M T b').space.rank * Margin.eps n) := by
  intro b'
  let r := C.val M (a+(t+P.moment)) b' (tighten P n) +
        (Launch.deck M T b').space.rank * Margin.eps n
  have hm := L.pearl.pos
  let N : ℕ := ⌊t / L.F.mass⌋₊ + 1
  have hlo : t < N * L.F.mass := by
    rw [← div_lt_iff₀ hm]
    simpa [N] using Nat.lt_floor_add_one (t / L.F.mass)
  have hhi : ↑N * L.F.mass ≤ t + Margin.eps n := by
    rw [show N = _ + 1 from rfl, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg ht.le hm.le))) L.pearl.tiny
  have hN : 0 < N := Nat.succ_pos _
  have hr : 0 ≤ r := add_nonneg (C.nonneg ..)
    (mul_nonneg (rank_nn _) (hm.le.trans L.pearl.tiny))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hhi hr)
  apply (mul_le_mul_iff_right₀ M.mu_pos).mp
  rw [← mul_assoc]
  refine (C.exitGain hn h hd ht a b L.F N hN hlo).trans ?_
  rw [← show L.u = float M P t by rw [Launch.u, hw]]
  refine (mul_le_mul_of_nonneg_left
    ((div_le_iff₀' L.weight_pos).mp (Launch.passes hn b' L C a)) (by positivity)).trans ?_
  change N * (M.k.mult * L.F.mass * r) ≤ _
  exact le_of_eq (by ring)

lemma perturb [FocusSlopeAPI] (hs : s.OptimizerLaws) :
    (1 - e / δ / t) * C.val M a b 0 ≤
      C.val M (a + P.moment + t) (b + P.mass + (δ + δ)) P := by
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ ht.ne',
    show a + P.moment + t = a + (t + P.moment) by ring]
  let a' := a + (t + P.moment)
  let b' := b + P.mass + (δ + δ)
  have he : Tendsto Margin.eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (he.const_add t).mul
    ((C.val_tighten M a' b' P).add (he.const_mul (Launch.deck M T b').space.rank))
  rw [add_zero, mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n => ?_
  obtain ⟨L, hw⟩ := Launch.available M P n hs
    (add_pos_of_pos_of_nonneg ht P.moment_nonneg) 0
  exact C.perturb_stage hn h hd ht a b n L (by simpa using hw)

end Chamber

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen

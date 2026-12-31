module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TinyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Extraction
import Mathlib.Analysis.Real.Cardinality
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StageSat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Light
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.GainReady.Hold
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Energized.EnergizationPrice

/-!
# Existence of tiny bumps via slot recovery
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Stage

variable {S : Space} {T : Stage G ℝ S}

private lemma get_cover (pr : T.Priced) (i : ℝ) (p : Pack)
    {f : Profile G} (hf : f.Jordan) (fm : 0 < f.mass) :
    ∃ U, (T.slots.obj p.chart).Has U ∧ Supports {p.wire} U ∧
      (T.gauge i).cut U ≠ ∞ ∧ T.slots.atPack p (.single i f) ≤ U ∧
      U.rk ≤ 17/16 * f.mass := by
  let Q : Chart G ℝ := p.chart
  have q : 0 ≤ Q.width := by simpa [Q] using p.size_pos.le
  obtain ⟨d, hd, cheap⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (pr.seams.market.eventually_lt_line hf q
      (show f.mass < 17/16 * f.mass by linarith))).exists
  obtain ⟨U, cover, upper, bill, supp⟩ :=
    pr.exists_best (j := i) (Q := Q) (p.fresh_chart i) hf hd.le
  refine ⟨U, ⟨?_, upper⟩, supp, ?_, ?_, ?_⟩
  · rw [pr.seams.mds.obj_chart]
    exact bot_le
  · have l : (T.gauge i).cut U ≤ T.cost i Q d U := le_self_add
    rw [bill] at l
    exact (l.trans_lt ENNReal.ofReal_lt_top).ne
  · simpa [Q, Slots.slot_chart] using cover
  · have sz : (T.slots.obj Q).size U = U.rk := by
      unfold Q
      rw [pr.seams.mds.obj_chart]
      simp [Ivl.size]
    have le : ENNReal.ofReal (d * U.rk) ≤ T.cost i Q d U := by
      rw [← sz]; exact le_add_self
    rw [bill, ENNReal.ofReal_le_ofReal_iff (pr.seams.market.nonneg ..)] at le
    apply le_of_mul_le_mul_left _ hd
    linarith

lemma Energized.hasTiny_sat [T2Space G] [SecondCountableTopology G]
    [Zoom] [ZoomGeometry] [DivisorTheory] [SecantTheory]
    [GainTheory] [SlotRecovery]
    {h} {E} (he : T.Energized h E) (hi : T.Indisc) (pr : T.Priced)
    (hs : GaugeSat S (range T.gauge)) : HasTinyBumps E := by
  intro N hn
  have scene : T.slots.Scene := ⟨pr.seams, hs.sat⟩
  have := scene.divisorAlgebra
  have gain := scene.gainReady
  obtain ⟨f, Z, hf, hz, light⟩ := exists_light hn
  obtain ⟨s, hd, lit, t, test⟩ := light.exists
  let p : Pack := ⟨0, default⟩
  obtain ⟨U, hu, supp, fin, cov, size⟩ :=
    get_cover pr 0 p s.jordan_profile s.mass_pos
  obtain ⟨t₀, inner⟩ :=
    gain.finite_under 0 (p := p) rfl lit hf hd test hu supp fin cov size
  obtain ⟨r, hr⟩ := Pack.exists_size (Z+Z).mass
  obtain ⟨q, hq⟩ := Pack.exists_size
    (max ((Z+Z).mass + r.size) (max t₀ p.size))
  rw [max_lt_iff, max_lt_iff] at hq
  have pq : p.wire ≠ q.wire := fun e => hq.2.2.ne
    (congrArg _ (Pack.wire_inj.mp e))
  have qr : q.wire ≠ r.wire := fun e =>
    ((le_add_of_nonneg_left (Z+Z).mass_nonneg).trans_lt hq.1).ne'
      (congrArg _ (Pack.wire_inj.mp e))
  obtain ⟨X, xc, xp, xf⟩ := inner q hq.2.1 pq
    ((T.period 0).flat_tri scene.toGenerated (by exact pq) (p.fresh_chart _) (q.fresh_chart _) _)
  obtain ⟨Y, yz, yp, yf⟩ := SlotRecovery.recover T hi hs qr hr
    (lt_sub_iff_add_lt.mpr hq.1) xc xp xf
  refine ⟨Y.signal, ?_, ?_, ?_⟩
  · unfold tsupport
    rw [Profile.support_signal]
    refine (closure_mono ?_).trans hz
    intro x hx hx'
    apply hx
    refine le_antisymm ((yz x).trans ?_) (Y.nonneg x)
    simp [Profile.add_apply, hx']
  · refine Y.signal.mass_nonneg.lt_of_ne (Ne.symm fun bad => yp.ne'
      (Y.mass_eq_zero_iff.mpr ?_))
    filter_upwards [Y.signal.mass_eq_zero_iff.mp bad] with x hx
    rw [Profile.signal_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'
  · have ym := (Profile.mass_le_mass yz).trans_lt hr
    rw [← T.slots.slot_chart, he.cut_eq (r.fresh_chart _), Chart.width_chart,
      he.affine Y _ ym, energyHeight, ENNReal.add_ne_top] at yf
    exact yf.2

end Stage

theorem tinyVia [Zoom] [ZoomGeometry] [DivisorTheory] [SecantTheory]
    [GainTheory] [SlotRecovery] [Stabilization] [SatTheory]
    [Space.ULExists] [RankQuotients.{0}] : TinyBumps := by
  constructor
  intro G _ _ _ _ _ _ _ _ S T hi h E he
  obtain ⟨R, ⟨Q⟩⟩ := S.exists_diag_omega
  have qi : (T.ul Q).Indisc := T.ul_indisc Q hi
  exact ((T.energized_ul Q).mpr he).hasTiny_sat qi (Stabilization.priced _ qi)
    (T.ul_sat Q)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

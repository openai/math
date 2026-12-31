module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Suite
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
import OAI.NumberTheory.Langlands.BlochKato.S7.Desk.Ready.Deliver
import OAI.NumberTheory.Langlands.BlochKato.S7.CalcProof
import OAI.NumberTheory.Langlands.BlochKato.Section.ChargeSuper
import OAI.NumberTheory.Langlands.Degree.Linearity
import OAI.NumberTheory.Langlands.FuelChain
import OAI.NumberTheory.Langlands.FuelAlgebra

/-!
# Landing on sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set Filter Topology Section
open scoped ENNReal NNReal

variable {D : DivSys} {F : Fam D}

variable [F.Sound] (M : F.Model)

theorem good_iff (x) : F.Good x ↔ F.Actual x ∧ ∀ i, M.charge i x ≠ ⊥ :=
  and_congr_right fun hx => forall_congr' fun i => F.free.charge_finite_iff M i hx

variable [Fam.AxisAPI]

private theorem under (i) {x} (hx : F.Good x) :
    ((M.charge i x).toReal : EReal) ≤ M.axis i x :=
  (hx.charge _ _).le.trans (F.ax.charge_le_axis M i hx.1)

private theorem axis_raw (i) : GoodRaw F.Good (fun x => (M.charge i x).toReal) where
  bot := F.good_bot
  top := F.good_top
  zero := by simp [M.charge_bot]
  bounded := by
    obtain ⟨b,hb⟩ := (M.axis i).bounded
    exact ⟨b, fun x hx => EReal.coe_le_coe_iff.mp ((under M i hx).trans (hb x))⟩
  sup := Fam.Good.sup
  inf := Fam.Good.inf
  supermod hx hy := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add,EReal.coe_add,hx.charge,hy.charge,
      (hx.sup hy).charge,(hx.inf hy).charge]
    exact M.charge_super i hx.1 hy.1

private theorem axis_win (a b : ℝ≥0) {x y} (h : x ≤ y)
    (hx : F.Good x) (hy : F.Good y) (i) :
    GoodRaw (window M a b h).ok ((window M a b h).fee i) :=
  (axis_raw M i).cell h hx hy

omit [Fam.AxisAPI] in
private theorem raw_of_fee
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (S : Desk L)
    (g : ∀ i, GoodRaw S.ok (S.fee i)) (i) :
    Calculus S.ok (S.d i) := by
  apply calculus
  cases i with
  | some i => exact g i
  | none =>
    exact ((g false).mul S.a.coe_nonneg).add ((g true).mul S.b.coe_nonneg)

open scoped RankMetric in
private theorem ok_dense {x y} (h : x ≤ y)
    (hx : F.Good x) (hy : F.Good y) (z : RankIcc h)
    (ε : ℝ) (he : 0 < ε) :
    ∃ w : RankIcc h, F.Good w.val ∧ rdist z w < ε := by
  have t : Tendsto (RankIcc.cut h) (𝓝 z.val) (𝓝 z) := by
    simpa using (RankIcc.continuous_cut h).tendsto z.val
  obtain ⟨v,d,g⟩ := (mem_closure_iff_nhds.mp (F.ax.dense_good z.val))
    _ ((Metric.tendsto_nhds.mp t) ε he)
  refine ⟨RankIcc.cut h v, ((show F.Good v from g).inf hy).sup hx, ?_⟩
  rw [← dist_eq_rdist,dist_comm]
  exact d

variable [Fam.RRAPI]

omit [Fam.AxisAPI] in
private theorem accurate (i) {x} (hx : F.Regular x) :
    M.axis i x = ↑(M.charge i x).toReal :=
  (F.rr.axis_charge M i hx).trans ((F.rr.regular_good hx).charge _ _).symm

variable [Fam.ReserveAPI] [Degree.EnergyAPI.{0}] {a b : ℝ≥0}

private theorem ready_whole (hm : M.FiniteChi) (ha : 0 < a) (hb : 0 < b) :
    (whole M a b).Ready where
  apos := ha
  bpos := hb
  raw_axis := axis_raw M
  l2_axis := M.axis_l2
  ok_dense x ε he := by
    simpa [whole,dist_eq_rdist] using Metric.mem_closure_iff.mp (F.ax.dense_good x) ε he
  neat_ok := F.rr.regular_good
  neat_mix := F.rr.mix_regular M ha hb
  under_axis := under M
  exact_axis := accurate M
  reserve := ⟨_,Fam.Model.hasReserve_chi hm⟩

private theorem ready_cell (hm : M.FiniteChi) (ha : 0 < a) (hb : 0 < b)
    {x y} (c : F.Cell x y) : (window M a b c.le).Ready := by
  have gx := F.rr.regular_good c.left
  have gy := F.rr.regular_good c.right
  have fx (i) : M.axis i x ≠ ⊥ := (F.rr.axis_regular M i c.left).1
  have fy (i) : M.axis i y ≠ ⊥ := (F.rr.axis_regular M i c.right).1
  refine
    { apos := ha
      bpos := hb
      raw_axis := axis_win M a b c.le gx gy
      l2_axis := c.axis_l2 M
      ok_dense := ok_dense c.le gx gy
      neat_ok := fun hn => F.rr.regular_good hn
      neat_mix := ?_
      under_axis := ?_
      exact_axis := ?_
      reserve := ⟨_,Fam.ReserveAPI.cell (Fam.Model.reserve_chi hm) c⟩ }
  · intro z
    have reg := F.rr.mix_regular M ha hb
    have eq : (M.mix a b).slice' c.le = (window M a b c.le).D none := by
      unfold Fam.Model.mix
      rw [Degree.slice'_add _ _ c.le (Degree.smul_finite _ (fx _) _)
        (Degree.smul_finite _ (fy _) _) (Degree.smul_finite _ (fx _) _)
        (Degree.smul_finite _ (fy _) _), Degree.slice'_smul _ c.le (fx _) (fy _),
        Degree.slice'_smul _ c.le (fx _) (fy _)]
      rfl
    rw [← eq]
    exact ((M.mix a b).ef.regular_slice c.le ((reg _).mpr c.left)
      ((reg _).mpr c.right) z).trans (reg _)
  · intro i z hz
    simp only [window, Fam.Model.chargesOn,
      Degree.slice'_apply _ (fx i) (fy i),EReal.coe_sub]
    exact EReal.sub_le_sub (under M _ hz) (accurate M i c.left).le
  · intro i z hz
    simp only [window, Fam.Model.chargesOn,
      Degree.slice'_apply _ (fx i) (fy i),EReal.coe_sub]
    rw [accurate M i c.left, accurate M i hz]

theorem package [Degree.GridAPI.{0}] (ha : 0 < a) (hb : 0 < b)
    (recov : M.FiniteChi → Recovery M a b) : Package M a b where
  good_iff := good_iff M
  charge_ne_top := M.charge_ne_top
  raw := raw_of_fee (whole M a b) (axis_raw M)
  interval h hx hy := raw_of_fee _ (axis_win M a b h hx hy)
  prox hm := (ready_whole M hm ha hb).notice
  prox_cell hm _ _ c := (ready_cell M hm ha hb c).notice
  recover := recov

end OAI.NumberTheory.Langlands.BlochKato.S7

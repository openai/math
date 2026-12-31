module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Projector
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Showing
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Warp
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactWarp
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# The film and auxiliary rails in any active reading
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level
open scoped Ac NNReal

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L) (k : ℝ)

variable {w : ℝ≥0} {f : Profile L.K}

lemma kernel_rk (hf : f.mass ≤ w) :
    rk ((m.hl k).kernel w f) = (m.tape k).mult * (w - f.mass) := by
  rw [← (drift m.χ).tan.rank,((m.hl k).arcLaws _).kernel hf rfl,
    (((m.hl k).arcLaws _).shows (m.χ.endDate hf)).rk_kernel,
    m.arc_mult,m.χ.integral_fiber]

lemma kernel_rev (hf : f.mass ≤ w) :
    rk (rev ((m.hl k).kernel w f)) = f.mass / w := by
  rw [rk_rev, kernel_rk _ _ hf, L.unary.rk_top,m.mass,← mul_sub, sub_sub_cancel,
    mul_div_mul_left _ _ (m.mult_pos k).ne']

lemma kernel_anti (w) : Antitone ((m.hl k).kernel w) := by
  intro f g le
  change L.D.sub.incl _ ≤ L.D.sub.incl _
  rw [(m.hl k).onWires.incl_kernel,(m.hl k).onWires.incl_kernel]
  exact (m.hl k).rankedPackets.anti w w.property le

variable {x : L.CompactPt}

lemma kernel_read_anti (s : ℝ) (w) :
    Antitone fun f => (x.read s).sp ((m.hl k).kernel w f) :=
  ((drift x).tan.good s).obs.mono.comp_antitone (m.kernel_anti k w)

lemma showing (hx : x.label = m.χ.label) {d} (hd : 0 < d) :
    m.reel.Showing (x.read d) d where
  good := (drift x).tan.good d
  lights := (drift x).tan.lights d
  layer := (L.compactCalendar.lines x).layered d
  glass := glass x hd
  film {c} hc A ha :=
    (m.kernel_rev c.tag (w := c.width.toNNReal) (ha.trans (Real.le_coe_toNNReal _))).trans
      (congrArg (A.mass / ·) (Real.coe_toNNReal _ hc.le))
  compl {c} _ A ha b := by
    apply (drift x).compl hd
    rw [(drift x).tan.fixed (show L.constants.mem (m.reel.rail ..) from m.clear c.tag _ _ _)]
    exact (m.rail_residue c.tag hx b (Real.coe_toNNReal _ A.pr.mass_nonneg).symm
      (ha.trans (Real.le_coe_toNNReal _))).symm
  mono _ A F le _ := m.kernel_read_anti _ d _ (show A.pr ≤ F.pr from le)

lemma turn (z : L.Z) : m.reel.Turn (L.D.action.act z) z where
  clear hx := (L.mem_constants.mp hx) z
  film _ A := m.kernel_right _ _ A.pr z

lemma warp (z : L.Z) (hz : z • m.χ = m.χ) :
    ∃ f, m.reel.Turn f z ∧ WinRead.Warp m.χ.read m.χ.read (fun x => f x) z.scale := by
  have h := m.χ.warp z
  rw [hz] at h
  exact ⟨_,m.turn z,h⟩

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

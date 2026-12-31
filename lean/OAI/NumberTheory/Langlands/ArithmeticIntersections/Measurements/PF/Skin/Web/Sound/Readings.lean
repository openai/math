module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Pair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.CommonTheorem.Community
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Matching
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Sound.Stickers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request.Solo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total

/-!
# Matched readings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

namespace Web.Sound

open OC Oscillator
variable {s : Scale} {f : Frame s}
variable {p : ℕ} [Fact p.Prime] {N : Type} {c d : FixedScene f p N}
variable {L K : Type} [Finite L] [Finite K]

open Vertical Page Exposure
variable [Process] {w : Web c d} (h : w.Sound)
include h

theorem match_bill {k : Kit s p N L} (hk : k.Good)
    {t : Stamp s p N L} (ht : t.Legal k.osc) :
    w.Match (bill c.toLocalScene k t) (bill d.toLocalScene k t) := by
  unfold bill
  refine Match.iSup fun v => Match.iSup fun hv => Match.iSup fun z => ?_
  exact h.read (Process.valid f noPenalty z hk.toValid (hv.roll_legal hk.legal ht))

theorem common {x : (i : FixedScene f p N) → State i.D.data L}
    (hx : Common x) : w.Match (x c).val (x d).val := by
  refine Match.approx fun ε he => ?_
  obtain ⟨k,t,hk⟩ := hx ε he
  exact ⟨_,_,(h.match_bill (hk c).good Stamp.legal_one).shift _,
    (hk c).upper,(hk c).lower,(hk d).upper,(hk d).lower⟩

variable [VerticalSystem] [Nontrivial N] [TestAPI] [CommonTheorem]
variable (a : Apt N) (t : ℝ) {r : Reading p L}

private theorem patch (hr : r.Valid) (z : Patch) :
    w.Match (c.toLocalScene.test a t r z.depth).val (d.toLocalScene.test a t r z.depth).val := by
  have m := h.common (CommonTheorem.request _ (Request.managed_patch a t hr z) f)
  rwa [Request.exact_solo a t hr z.isDepth, Request.exact_solo a t hr z.isDepth] at m

theorem test (hr : r.Valid) {g} (hg : IsDepth g) :
    w.Match (c.toLocalScene.test a t r g).val (d.toLocalScene.test a t r g).val := by
  rw [← Request.exact_solo a t hr hg, ← Request.exact_solo a t hr hg]
  have v := Request.valid_solo a t hr hg
  rw [Request.exact_eq _ v, Request.exact_eq _ v,State.val_sup,State.val_sup]
  exact Match.mul
    (Match.states fun _ => h.score _ _ _)
    (Match.states fun z => patch h a t hr z.val.2)

end Web.Sound
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

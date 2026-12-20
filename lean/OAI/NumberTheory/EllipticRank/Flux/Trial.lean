module
public import OAI.NumberTheory.EllipticRank.Flux.Reel
public import OAI.NumberTheory.EllipticRank.Flux.Menu

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Mix

/-- Arity for one round (fits any single-menu delivery). -/
abbrev Pad := HFin (EjN 6)
/-- Index set for rounds we stack into `Big`. -/
abbrev Round := HFin (EjN 10)

instance : z.G.Small Pad := Scale.small_hFin (by trop)
instance : z.G.Small Round := Scale.small_hFin (by trop)

theorem pad_room (I : NSA.Obj.{0}) [compileScale.Small I] : hcard I ≤ hcard Pad := by
  rw [Pad,hcard_hFin, ← hnatCast_le (α:=ℝ)]
  trop only [compileScale.small_mod I]

theorem round_room : hcard Round * hcard Pad ≤ hcard Big := by
  rw [Round,Pad,Big,hcard_hFin,hcard_hFin,hcard_hFin,← hnatCast_le (α:=ℝ),hnatCast_mul]
  trop

@[scoped trop_trigger hnatCast]
theorem count_size (p : Job m) : menuScale.Mod (hcard p.tests) :=
  p.ok.tests_small.2

instance (p : Job m) : Testable p.tests := Scale.Small.testable z.G _

variable {t : Template m.C} (d : Menu p) (x : p.Slip t I)

/-- Total pay over menu. -/
def sales := Scale.sum (fun i => x.pay (d i))

/-- Loss: maximum excess over targets for penalty, warning, width,
 total pay and absolute individual pay (legal slip). -/
def loss :=
  alarm (max (max x.pen (x.warn - tier z 15))
              (max (1 / tier z 7 - x.width) (sales d x + tier z 11)))
    (fun j => |x.pay j| - tier z 7)

@[legal] theorem legal_loss : Legal (loss (t:=t) (p:=p) (I:=I)) := by unfold loss sales; legal

theorem trial (l : Legal x) {e} :
    loss d x ≤ e ↔
      ((x.pen ≤ e ∧ x.warn - tier z 15 ≤ e) ∧
        (1 / tier z 7 - x.width ≤ e ∧ sales d x + tier z 11 ≤ e)) ∧
        ∀ j, |x.pay j| - tier z 7 ≤ e := by
  rw [loss,alarm_le,max_le_iff,max_le_iff,max_le_iff]

/-- Slip meets relaxed targets for this menu. -/
structure Fair : Prop where
  pen : x.pen ≤ x.width / 100
  warn : x.warn ≤ 2 * tier z 15
  width : 1 / tier z 8 ≤ x.width
  cash : sales d x ≤ -tier z 11 / 2
  small (j) : |x.pay j| ≤ 2 * tier z 7

theorem fair (l : Legal x) (h : loss d x ≤ 1/tier z 9) : Fair d x := by
  obtain ⟨⟨⟨a,b⟩,c,f⟩,g⟩ := (trial d x l).mp h
  exact ⟨by xrtrop only [a,c], by xrtrop only [b], by xrtrop only [c],
    by xrtrop only [f],fun j => by xrtrop only [g j]⟩

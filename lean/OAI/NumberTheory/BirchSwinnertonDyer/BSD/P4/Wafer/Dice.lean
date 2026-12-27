module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Deal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Darts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Segment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DartsValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Trait

/-!
Positive sweep on slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits SharedCat


open Ribbon WX

variable {C : Context} {ι : Type} {J : Finset ι}

structure Dice (W : WX C) (X : Corners J → Ribbon) (f : ι → ℝ) where
  pos : Positive X f
  pose : Corners J → W.Pose
  lays : ∀ s, (pose s).Lays (fun _ => X s)
  axes : ∀ i ∈ J, ∃ a, ∀ t, W.k t a = f i

namespace Dice
variable {W : WX C}
  {X : Corners J → Ribbon} {f : ι → ℝ} (d : Dice W X f)

lemma arr (t : Triad J) :
    W.Darts (d.pose t.base) (d.pose t.endpt) (fun _ => dart X f t) where
  X := d.lays _
  Y := d.lays _
  valid i := d.pos.valid (fun s => (d.lays s).valid i) t
  gap := (Gaps.of_finite (u := 0) (X := fun _ : Unit => X t.base) (Y := fun _ => X t.endpt)).reindex
    (fun _ => ()) (.const ..)

abbrev wire (t : Triad J) := (d.arr t).wireBox

lemma primal (s) : d.wire (Triad.primal s) = (d.lays s).wireBox := by
  rw [← Darts.wireBox_one (d.lays s)]
  simp only [wire,dart_primal,Triad.primal_base,Triad.primal_endpt]

variable [Nonempty W.α]

lemma through {s t} (h : s ≤ t) : (d.wire s).Refines (d.wire t) :=
  (d.arr s).refines (d.arr t) fun _ => d.pos.rel h

def deal : W.Deal (Subsets J) where
  x s := (d.lays s).wireBox
  X s _ := (X s).wire C
  records s := (d.lays s).records
  refines _ _ h := by rw [← d.primal,← d.primal]; exact d.through (Triad.primal_mono h)

theorem squeeze [LinearOrder ι] (v k l) (n : ℤ) (hn : 0 < n) :
    AbsoluteExactAt ((cubeFr J).cochain (d.deal.B v k l).vp) n := by
  refine trait _ (fun t => (d.wire t).boxB v k l)
    (fun _ _ h => (d.through h).boxB ..)
    (fun t => (d.arr t).wireBox_valid.band ..) (fun s => ?_) ?_ n hn
  · rw [d.primal]; rfl
  · intro i a b c h
    obtain ⟨m,w⟩ := d.axes i h.mem
    exact ((d.arr a).segment (d.arr b) (d.arr c) m
      (fun t => (w t).symm ▸ d.pos.line h)).boxB v k l

end Dice

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

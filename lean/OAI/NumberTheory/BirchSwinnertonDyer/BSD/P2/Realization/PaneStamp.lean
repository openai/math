module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.PaneBits
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Primed.Cell.View

/-! # Window laws on uniform panes by the local theorem -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits TopologicalSpace

namespace BSD
open P2 P3 Jump Marker SharedCat Common.Hodge

variable {p : Nat.Primes}

namespace P2.Realization
open Log BSDSpec.Timepiece.Reed.Primed
open scoped RankMetric

variable (R : Realization) [R.World] (x : ℝ) (n : ℕ)

/-- Lifting the window law on pane bits. -/
theorem paneStamp (H : WindowHub p) (h : View.Serves (R.TestCat 2) H)
    (b D : ℝ) (hD : 0 ≤ D) :
    ∃ A : WindowActions p (End (R.paneBits x n (date p b D))),
      H.Rep A ∧
      A.marker = R.paneMarker x n (date p b D) ∧
      A.place = R.panePlace x n (date p b D) ∧
      A.Stamp n D ∧
      (n = 1 → A.Rebound D (R.panelTail p x n b D)) := by
  let B := Cell.full R p x (-b)
  let i : Idx := ⟨n,trivial,D⟩
  have eq : date p b = (B.screen n).sheet := by
    funext d
    change date p b d = (date p (- -b) d).trim ⊤
    rw [neg_neg, Pane.trim_top]
  let Goal (f : ℝ → Pane (.finite (ratPlace p))) :=
    ∃ A : WindowActions p (End (R.paneBits x n (f D))),
      H.Rep A ∧ A.marker = R.paneMarker x n (f D) ∧
      A.place = R.panePlace x n (f D) ∧ A.Stamp n D ∧
      (n = 1 → A.Rebound D (fun d => kernelSubobject
        ((R.bitTest (p.val ^ n)).map ((f D).move (f d) (R.sWire x)).raw)))
  change Goal (date p b)
  rw [eq]
  obtain ⟨A,hA⟩ := h (B.view i)
  have hd : (B.view i).W.D = D := max_eq_left hD
  have hs := hA.stamp
  rw [hd] at hs
  refine ⟨A,hA.rep,hA.marker,hA.place,hs,fun hn a t d h0 hle e => ?_⟩
  have hr := hA.rebound hn
  rw [hd] at hr
  refine (hr a t d h0 hle e).trans ?_
  change B.windows.tail i d ≤ _
  rw [B.tail i d, Jets.Screen.tail_eq (h := hle), ← Jets.Screen.map_move_short]
  exact le_rfl

end P2.Realization
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer

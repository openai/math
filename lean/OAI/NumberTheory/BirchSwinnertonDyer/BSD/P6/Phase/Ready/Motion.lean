module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Fire

/-!
# Short phases in motion
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Time hiding lamp
open scoped Cut

open Motion

variable {C : Context} {R : Ray C.R.W.arch} {s : Finset ℝ}
  (h : C.Covers R.G s) {bi : Bool}
  {e : Crossing (h.wx lamp)} {f : (h.wx lamp).Depth}
  {w : ℕ × Cab R.t → Wrd ↥s} {ps : List (Cut (h.wx lamp).T)}
  {d₀ : NT lamp s}

lemma Ready.fire (hr : Ready (R.shaft bi) e f (.exp 0))
    (hw : (h.wx lamp).Valid w) (sw : Still w) (he : h.CutsOK [e.cut])
    (k : Forced e w ps) (hp : h.CutsOK ps)
    (fee : charge e f ≤ (h.tm lamp).lin d₀) :
    h.Fire bi d₀ (hr.on hw k) := by
  exact ignite h hr hw sw he k hp fee (mobile_exp h hr hw)

lemma Ready.fire_stripe {c : ℝ} (hr : Ready (R.shaft bi) e f (.stripe (fun _ => c)))
    (hw : (h.wx lamp).Valid w) (sw : Still w) (he : h.CutsOK [e.cut])
    (k : Forced e w ps) (hp : h.CutsOK ps)
    (fee : charge e f ≤ (h.tm lamp).lin d₀) :
    h.Fire bi d₀ (hr.on hw k) := by
  exact ignite h hr hw sw he k hp fee (mobile_stripe h hr hw)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.FaceValue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Carrier
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Early
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Service
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired.SashValue
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure

/-!
# Value of horizontal faces: activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

theorem value :
    ∀ᶠ t in season, ∀ d hd, (t.W.Q d hd).FaceValue t.g t.W.street.D := by
  have rig {R : Wall.Roster} {S : Wall.Shape R} [Wall.ScreenAPI R] (A : Wall.Ordnance S)
      (h : A.Body) : Nonempty A.Rig := by
    obtain ⟨U,hu⟩ := Wall.ScreenAPI.any A.D S
    obtain ⟨V,hv,_,hl⟩ := Wall.ScreenAPI.raise hu (le_max_left _ A.floor)
    have lv : A.floor ≤ V.level := by rw [hl]; exact le_max_right _ _
    obtain ⟨nice, loose⟩ := h.root _ hv
    exact ⟨⟨V.toLayer, V.reading, _, nice, loose, lv⟩⟩
  let := motionKit.book
  filter_upwards [townhall, serves, hired] with t ht serves' hired'
  intro d hd
  have v := serves' ht d hd
  have r := hired' ht d hd
  let := Wall.screenAPI ((t.W.scope d hd).roster Unit)
  obtain ⟨b⟩ := rig _ r.ready.body
  exact r.faceValue v b .direct

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

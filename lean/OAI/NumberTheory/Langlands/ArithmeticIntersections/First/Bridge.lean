module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Crane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PlateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationMount
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.Bounds

/-! # Turning a register into an equipped dock -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Geometry.Langlands

open EN Arith

variable [HaveSun] [Fire] [RecognitionAPI.{0}] [Win.RoomAPI]
    {o : OrdFrame} {T : PlaceTower} {B : Base} [B.Valid]
    {C : GField → ℝ} {N : Sky o.kit B.R} [N.Good]
    (P : Plate N T C) (G : GLift N)
    (k : ℕ) (m : o.Axes) (W : o.Width)

open Classical in
def Plate.frame : Frame P.machine N k m W where
  room v := (P.machine.ar k).rooms (P.machine.shift k) v _
  mark _ f := if h : f.L2 then push (wire (T.K k) m W).gate (N.sun _ (face P ⟨f,h⟩)) else 0

namespace Register

variable {P G k m W} {r : B.Home dockU}
    (a : Register P G r k m W)

def dock : Dock P.machine G.press r k m W where
  frame := P.frame k m W
  X := a.Y
  pair := a.pair
  time := a.t
  crop i := (a.c i).crane
    ((G.regs (a.t i)).toSGFun.iso (wire (T.K k) m W).gate)
  bridge := a.q

lemma cap (v : FinPlace (T.K k)) {f : Score (P.machine.Slab (T.K k) m W)}
    (hf : f.L2) (b i) :
    a.dock.cap v f b i =
      (a.c i).cap _ (G.loc _ _ (N.sun (B.place _ (.finite v)) (face P ⟨f,hf⟩))) b := by
  unfold Dock.cap dock Plate.frame GLift.press
  dsimp only
  rw [dite_eq_left hf, Print.map_push]
  exact Crop.crane_cap ..

variable {a}
lemma dock_valid {ratio} (ha : a.Valid ratio)
    (h : (P.frame k m W).Switches P.screen) :
    a.dock.Valid P.screen ratio where
  returns := ha.returns
  switches := h
  climbs v _ f g b hfg hn hb hf := by
    change a.pair.rel f g at hfg
    have hl := hfg.bounded.1.l2
    rw [funext (a.cap v hl b)]
    have hg : g.InRange 0 b :=
      ⟨(a.pair.zero.le hfg).mp hn,(hfg.le (a.pair.const b)).mp hf⟩
    obtain ⟨hd,hw⟩ := ha.spec k v (f := ⟨_,hl⟩) hfg hb hg
    simp_rw [shift_zero] at hd hw
    exact ⟨hd,hw⟩

end Register

theorem Plate.launch [PairAPI] [MountAPI] [N.Mirror] [G.Good]
    (seed : ∀ k m W, 0 < m.ρ → 0 < W.w → (P.frame k m W).Switches P.screen) :
    P.machine.Launch G.press P.screen where
  offer := PairAPI.offer G P
  dock r _ k m W hm hw ratio hr := by
    obtain ⟨a,ha⟩ := (MountAPI.mount P G k hm hw hr).scalar B r
    exact ⟨_,Register.dock_valid ha (seed k m W hm hw)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

module
import Mathlib.MeasureTheory.Order.Group.Lattice
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Defs
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Density
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Det
import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Continuity of packet cuts in the depth
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

namespace PacketRF.Core

variable {W : Coh} [W.Zonal] {P : GoodSet} [W.RRegular P] {E : Curve}
  {q : PacketRF W P E} {s : Finset ℕ} {c : ℝ} (h : q.Core s c)
  {A : HMat ℕ} {v : QRow ℕ}
  (hA : (WallDom.rat s).Valid A) (hv : PacketRow s v)
include h hA hv

theorem cut_eq_bot_of_not_posDef (hn : ¬ A.PosDefOn s) (B w g b) :
    q.cut A B w v g b = ⊥ := by
  have r : (q.gS A B w).rk = 0 := by
    rw [h.rk_gS hA,
      HMat.detP_eq_zero.mpr (mt HMat.posDef_restr_iff.mp hn), mul_zero]
  exact le_bot_iff.mp ((h.le hA hv B w g b).trans_eq (Ob.rk_eq_zero.mp r))

theorem continuous_cut (B w g) : Continuous (q.cut A B w v g) := by
  by_cases hp : A.PosDefOn s
  · have fan := (h.packet hA hp hv).fan B w
    have r := IsValOn.ofLen fan.le
    exact fan.continuous_of_dist r (fun x hx y hy => r.dist_eq_gap hx hy) g
  · rw [show q.cut A B w v g = fun _ => ⊥ from
      funext (h.cut_eq_bot_of_not_posDef hA hv hp B w g)]
    exact continuous_const

theorem cut_max_zero (B w g b) : q.cut A B w v g (max b 0) = q.cut A B w v g b := by
  by_cases hp : A.PosDefOn s
  · exact ((h.packet hA hp hv).fan B w).posPart g b
  · rw [h.cut_eq_bot_of_not_posDef hA hv hp, h.cut_eq_bot_of_not_posDef hA hv hp]

/-- Check a depth-preservation condition at nonnegative rational depths only. -/
theorem map_cut_le {q' : PacketRF W P E} {s' c'} (h' : q'.Core s' c')
    {A' v'} (hA' : (WallDom.rat s').Valid A') (hv' : PacketRow s' v')
    {f : W.G.Arr} {B w g B' w' g'}
    (hf : ∀ b, RatReal b → 0 ≤ b →
      f.map (q.cut A B w v g b) ≤ q'.cut A' B' w' v' g' b) (b) :
    f.map (q.cut A B w v g b) ≤ q'.cut A' B' w' v' g' b := by
  rw [← h.cut_max_zero hA hv, ← h'.cut_max_zero hA' hv']
  obtain ⟨d,_,hd,hr,ht⟩ := ratSeqDown (lt_add_one (max b 0))
  exact le_of_tendsto_of_tendsto'
    ((f.continuous_map.tendsto _).comp (((h.continuous_cut hA hv B w g).tendsto _).comp ht))
    (((h'.continuous_cut hA' hv' B' w' g').tendsto _).comp ht)
    (fun n => hf _ (hr n) ((le_max_right ..).trans (hd n).1.le))

end PacketRF.Core
end OAI.NumberTheory.BSD.RADCOM

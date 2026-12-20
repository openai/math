module

public import OAI.NumberTheory.BSD.C06.Orient.Geometry
public import OAI.NumberTheory.BSD.C06.Orient.API
import OAI.NumberTheory.BSD.C06.Orient.Path
import OAI.NumberTheory.BSD.C06.Split.CellAction

/-! # Orientation: from Frame to Forge -/

namespace OAI.NumberTheory.BSD.C06.Orient

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage BSD.C06.Orient.Path HeckeWeil.AR

variable [AG.stage.GradeAPI]

lemma forge [Frame.GoodCompact] {E : Geo} {S : RankStage} {A : S.C.Obj}
    {x : Label A.Cut (Frame.Good Unit)}
    {y : Label (A ⊗ₒ A).Cut (Frame.Good Bool)}
    {r : ℝ} (hr : r < 1) (ha : Path.Aligned r x y) (sup : Frame.Supports E S x y) :
    Forge.Input E S := by
  obtain ⟨ok,oc,ov,or',h⟩ := sup
  refine ⟨r,hr,fun ε hε c => ?_⟩
  obtain ⟨p,hp,pos,mix⟩ := ha ok ⟨oc,ov,or',fun _ hx => (h _ hx).1⟩ ε hε
  have hs : (square p).yes = p.yes ⊗ₛ p.yes := by
    rw [square, (p.comm_left_right p).yes_meet, Cell.yes_left_inf_yes_right]
  obtain ⟨_,pres,build⟩ := h p hp
  rw [← hs] at pres build
  obtain ⟨Z⟩ := build c
  obtain ⟨tp,tph⟩ := Path.estimates p pres mix c
  exact ⟨{
    Z with
    s := len p.yes
    scores := ⟨pos,Z.diag,by rw [Z.tPair]; exact tp,fun e => by rw [Z.tPhase e]; exact tph⟩
  }⟩

public theorem api [Frame.GoodCompact] [TableKit] : API where
  orient out split := by
    obtain ⟨A,x,y,z,pos,h,sup⟩ := out
    obtain ⟨r,hr,live⟩ := h.live
    have hh : Pairing r x y := ⟨hr,pos,live,h.l,h.r⟩
    have tr : Trio y := by
      refine ⟨z,?_⟩
      have hf (i j) : face i j = fun F => F.res (fun b => cond b j i) := by
        unfold face; funext F; congr 1; funext b; cases b <;> rfl
      simp only [hf]
      exact ⟨h.e12,h.e23,h.e13⟩
    obtain ⟨T,hp,f,ha⟩ := hh.orient tr split
    exact ⟨T,hp,forge hr ha (sup T f)⟩

end OAI.NumberTheory.BSD.C06.Orient

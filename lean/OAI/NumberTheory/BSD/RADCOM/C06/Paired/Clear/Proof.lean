module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ReturnTheory

import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Scale
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Frame
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Linear
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-! Returning the pens of a clearing family. -/

namespace OAI.NumberTheory.BSD.RADCOM.Paired

open Coh Sheet

public theorem proveClearTheory [UPTheory] [Pen.Steps]
    [Limit.Theory.{0}] [Limit.DiagTheory.{0}] [ReturnTheory.{0}] :
    ClearTheory where
  shows {W} _ _ _ _ _ _ {T} _ {U} _ _r _S _D _F _X h := by
    apply h.shows_of_one
    intro F X c
    obtain ⟨V, _, ⟨L⟩⟩ := Limit.Theory.exists_limit U (fun _ => W)
    obtain ⟨_, _⟩ := L.toUltra.exists_linear KB
    obtain ⟨G, g, s, d, t⟩ := c.limit L.toUltra
    obtain ⟨_, _, _, _, r, hr⟩ := ReturnTheory.returns L L.const (W.near_linear KB)
    refine ⟨G.push r.n, ⟨g.ex.pushT _, g.linear.pushT _, g.nonempty⟩, s, d, ?_⟩
    intro u hu
    rw [Pen.push_obj, r.n.rk_ob (r.n.dom_all _)]
    simpa using t u hu

end OAI.NumberTheory.BSD.RADCOM.Paired

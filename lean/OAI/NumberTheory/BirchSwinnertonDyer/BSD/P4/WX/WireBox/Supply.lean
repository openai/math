module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Sys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Shows.Load

/-!
# Dressing a sharp wire window

Convenience interface to temporary gauges. Any stable wire window of a
fixed, precisely-supported zone has a polished global dressing and fine
frames. The global data (tree addresses, etc.) can simply be read from
that window, with support set equal to the zone; at each point global
validity then follows by steps to any singleton cover.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.WX.WireBox

open P2 Log

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s} {I : Type}
variable {u : I → ℝ}
variable (x : (hs.wx u).WireBox)

structure Supply where
  wire : I → TreeWire C
  records : x.Records wire
  polished : records.Polished
  frame (i) : (wire i).wide.Frame
  tame : Wide.Frame.Tame C.tame Place.sizeR u frame
  over (i) : (frame i).Over (C.inBlock s)

def material (i : I) : TreeWireData :=
  ⟨x.base.addr i, s, (hs.wx u).k i x.root, x.ceil i, x.floor i⟩

lemma shows_material : x.Shows x.material :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun i => (hs.wx_range u i).ge⟩

variable {x}

lemma Stable.material (st : x.Stable) (i) : (x.material i).Valid C := by
  apply TreeWireData.valid hs.block
  intro V j q
  have k : V.Extends j (hs.wx u) i :=
    ⟨q.mono (hs.wx_range u i).le, q.spread_subset⟩
  exact ⟨_, x.shows_material.step k.step, st k.step⟩

theorem Stable.supply (st : x.Stable) : Nonempty x.Supply := by
    obtain ⟨c,r,_,p,f⟩ := x.shows_material.exists_fine st (Budget.light_basic u)
      st.material (hs.wx_range u) (fun _ => rfl)
    exact ⟨⟨c.wire,r,p,c.frame,f.tame.mono (Budget.basic_lin u).poly,f.over⟩⟩

end BSD.P4.WX.WireBox

end OAI.NumberTheory.BirchSwinnertonDyer

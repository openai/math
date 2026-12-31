module

public import OAI.NumberTheory.Langlands.BlochKato.TP.SeamAPI.SeamAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Woven.Ray
import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Pulse

/-!
# Putting together seam transfer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

theorem proveSeam [RadAPI] : SeamAPI := by
  constructor
  intro P D R _ _ _ _ _ _ _ _ _ c A w B E _ _ _ hx hc hw hp
  have t := hc.woven hx.radial
  have s := fun x y d => hc.sound hx.radial x y (d := d)
  have ray (I : Band) (hi : I.Pos) := t.front hc hw hx hp
    (fun x y d hd => ⟨_,(s x y d hd).measured_layer⟩) hi
  have pulse (G : Type) [AddCommGroup G] [Finite G] :=
    (ray _ Band.high_pos).pulse hc hw hx G
  refine ⟨t,s,?_,?_,@ray,pulse,?_⟩
  · intro x y d
    exact hc.seam_pulse hx.radial hx.shimmers x y
  · intro x y d hd G _ _ p u
    apply Submodule.toAddSubgroup_injective
    rw [(s x y d hd).slot_add,c.seam_toAddSubgroup,
      hc.seam_pulse hx.radial hx.shimmers _ _ hd]
    simp only [B.slot_add hx.radial.closed]
  · intro G _ _
    apply Catalog.Front.onSubmodules
    simp only [B.slot_add hx.radial.closed]
    exact pulse G

end OAI.NumberTheory.Langlands.BlochKato.TP

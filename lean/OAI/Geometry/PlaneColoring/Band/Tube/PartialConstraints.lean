module

public import OAI.Geometry.PlaneColoring.Band.Tube.Hearing

/-!
# Tube: constraints given only some of the corner ports

These projections are convenient when citing a ban purely in terms
of some of the ports, without having to specify the others.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Tube
open Pipes Book Angular SIMD

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s)

abbrev Corners := BitVec 4

def retain (m : Corners) (k : Scene) : Scene :=
  ⟨k.sq,
   if m.extractLsb' 0 1 == 1 then k.h0 else ⟨0,0⟩,
   if m.extractLsb' 1 1 == 1 then k.h1 else ⟨0,0⟩,
   if m.extractLsb' 2 1 == 1 then k.h2 else ⟨0,0⟩,
   if m.extractLsb' 3 1 == 1 then k.h3 else ⟨0,0⟩⟩

variable [Sound] [Census s]

def Part (m : Corners) (c : Scene) (v : Bool) (t : BarId) (y : RayId) : Prop :=
  ∃ k, retain m k = c ∧ (sweep A p).Has k ∧ (v → Vote A p t k y)

lemma has_part (k : Scene) (m : Corners) :
    (sweep A p).Has k → Part A p m (retain m k) false 0 0 :=
  fun h => ⟨k,rfl,h,by simp⟩

lemma vote_part (t : BarId) (k : Scene) (y : RayId) (m : Corners) :
    Vote A p t k y → Part A p m (retain m k) true t y := by
  intro h
  refine ⟨k,rfl,?_, fun _ => h⟩
  obtain ⟨_,_,c,_,hk,_⟩ := h
  exact ⟨c,hk⟩

lemma part_full (m : Corners) (c : Scene) (v : Bool) (t : BarId) (y : RayId) :
    Part A p m c v t y →
    ∃ k : Scene, retain m k = c ∧ (sweep A p).Has k ∧ (v → Vote A p t k y) :=
  id

end OAI.Geometry.PlaneColoring.Band.Tube

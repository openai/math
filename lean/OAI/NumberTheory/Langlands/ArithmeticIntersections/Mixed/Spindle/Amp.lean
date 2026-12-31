module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Assemble
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Amplification of a spindle by a neutral bundle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
open scoped Ac

variable {R : Arith}

@[instance_reducible] def Spindle.amp (s : Spindle R) (Z : R.Bundle) : Spindle R where
  node w := ((s.hub w).amp Z).toNode
  slot w := ((s.hub w).amp Z).slot
  rad w u i := Z.obj ◁ₐ s.rad w u i

lemma Spindle.amp_rad_map (s : Spindle R) (Z : R.Bundle) (w u i) :
    ((s.amp Z).X w).map ((s.amp Z).X u) ((s.amp Z).rad w u i) =
      (tLeft Z.gen).map ((s.X w).map (s.X u) (s.rad w u i)) := by
  simpa only [Bundle.map_aid] using!
    (Bundle.map_tensor Z (s.X w) Z (s.X u) (aid _) (s.rad w u i))

theorem Spindle.Valid.amp [Avg.HubAPI] [NeutralTensor R]
    {s : Spindle R} {A K r} (hs : s.Valid A K r)
    (h : A.Ready K) {Z : R.Bundle} (hz : Z.Neutral) (hp : 0 < Z.rank) :
    (s.amp Z).Valid A K (Z.rank * r) :=
  have hw w (g : 0 ≤ w) := Avg.HubAPI.amp (x := s.hub w) h (hs.holds g) hz
  { pos := mul_pos hp hs.pos
    holds g := hw _ g
    shaft :=
      { node g := (hw _ g).toValid
        link {w u i} a :=
          have l := hs.shaft.link a
          { epic := (R.rightExact_left Z.obj).map_epic l.epic
            ker := by
              change (((s.amp Z).X w).map ((s.amp Z).X u) _).ker = _
              rw [Spindle.amp_rad_map, ← (R.exact_leftG _).sub_ker, l.ker]
              rfl
            push {j} g := by
              change (((s.amp Z).X w).map ((s.amp Z).X u) _).push
                ((tLeft Z.gen).sub ((s.node w).L (i+j))) = _
              rw [Spindle.amp_rad_map, ← (R.exact_leftG _).sub_push, l.push g]
              rfl }
        id g := (congrArg (tLeft Z.obj).map (hs.shaft.id g)).trans ((tLeft _).map_aid _)
        comp a b := ((tLeft Z.obj).map_seq ..).symm.trans
          (congrArg _ (hs.shaft.comp a b)) }
    push {w _ _ F} a g f := by
      rw [Spindle.amp_rad_map]
      change Mor.push _ ((tLeft Z.gen).sub (s.slot w F f)) = _
      rw [← (R.exact_leftG _).sub_push, hs.push a g]
      rfl }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

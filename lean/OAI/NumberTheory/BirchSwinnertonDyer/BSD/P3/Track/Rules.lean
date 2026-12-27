module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarCover

/-! Guard rules admissible in approximants, including all the ordinary frame rules. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track

open P2 SharedCat
open scoped Cut

variable {I : Type} [Finite I] {p : Nat.Primes}

variable {i j : I} {s t : Cut Seam} {a b : Cut (RefinedPole p)} {m : ℝ}

omit [Finite I] in
private theorem zu {a' : Pole} (i : I) (h : ordinary _ a' = a.val) :
    zoomCut p (unaryCut i (⟨a',by
      rw [← ordinary_le_ordinary (RefinedPole p),map_zero,h];exact a.property⟩)) = unaryCut i a := by
  apply Subtype.ext
  simp [h]

omit [Finite I] in
private theorem zs (p) (i j : I) (s) : zoomCut p (seamCut i j s) = seamCut i j s := by
  apply Subtype.ext
  simp

theorem grow_cover (h : CanRule m (unaryCut i a) (unaryCut j b) (seamCut i j s)) (l : s.val ≤ t.val) :
    CanRule m (unaryCut i a) (unaryCut j b) (seamCut i j t) := by
  apply h.grow le_rfl le_rfl
  simp
  exact Twist.pair_mono i j l

theorem rule_anchor (h : i ≠ j) (test : covers a.val b.val s.val) :
    CanRule m (unaryCut i a) (unaryCut j b) (seamCut i j s) := by
  obtain ⟨r,hr,l,he,u,v,eu,ev,ht⟩ := edge_covers s.property test
  refine grow_cover (s := ⟨r,hr⟩) ?_ l
  rw [← zu _ eu, ← zu _ ev, ← zs]
  exact canRule_plain p m (.covers h he ((Seam.covers_pole ..).mpr ht))

theorem rule_pin (h : i ≠ j) (test : costPin s.val a.val b.val) :
    CanRule m (seamCut i j s) (unaryCut i a) (unaryCut j b) := by
  obtain ⟨u,v,eu,ev,ht⟩ := test
  rw [← zu _ eu,← zu _ ev,← zs]
  exact canRule_plain p m (.costPin h ((Seam.costPin_pole ..).mpr ht))

theorem rule_edges (h : i ≠ j) (hs : edge s.val) (ht : edge t.val)
    (ha : apart s.val t.val) (test : costEdges s.val t.val a.val) :
    CanRule m (seamCut i j s) (seamCut i j t) (unaryCut j a) := by
  obtain ⟨u,eu,hu⟩ := test
  rw [← zu _ eu,← zs,← zs p i j t]
  exact canRule_plain p m (.costEdges h hs ht ha ((Seam.costEdges_pole ..).mpr hu))

theorem canRule_frame (m) {x y g : Cut (Fine p I)} (h : FrameRule x y g) :
    CanRule m x y g := by
  cases h with
  | costPin h test => exact rule_pin h test
  | costEdges h hs ht ha test => exact rule_edges h hs ht ha test
  | covers h _ test => exact rule_anchor h test
  | side h hs test =>
    obtain ⟨u,v,eu,ev,ht⟩ := test
    rw [← zu _ eu,← zu _ ev,← zs]
    exact canRule_plain p m (.side h hs ((Seam.side_pole ..).mpr ht))
  | @triangle i j k hij hik hjk s t u hs ht hu test =>
    rw [← zs p i j, ← zs p i k t, ← zs p j k u]
    exact canRule_plain p m (.triangle hij hik hjk hs ht hu test)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track

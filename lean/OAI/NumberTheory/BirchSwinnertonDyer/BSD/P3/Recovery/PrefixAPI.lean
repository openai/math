module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Prefix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Contact.Contact

/-!
# Prefix test and contact

Key slot inputs to short-edge recovery.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

variable {C : Context} {F : Level} {v : Place ℚ} {B : Block C} {D : Sheet C} {M : FAb}
    {i j : B.J}

abbrev Vert (D : Sheet C) (v : Place ℚ) (i : B.J) (M : FAb) :=
  (D.V (B.vertex (n:=.laur v) i)).obj M

def Blank (w : Cell F v) (x : Val D (B.vertex (n:=.laur v) i) M) : Prop :=
  Deep (D.width i / F.mass w.val) (spot w x)

lemma deep_spot_tap (w : Cell F v) (i : B.J) (y : Thread D M) :
    Deep 0 (spot w (tap (B.vertex i) y)) := by
  exact (prefix_criterion w i).1 y

lemma blank_tap (w : Cell F v) (i : B.J) (y : Thread D M)
    (h : Blank w (tap (B.vertex i) y)) : y = 0 := by
  exact (prefix_criterion w i).2.1 y h

lemma exists_blank (w : Cell F v) {x : Val D (B.vertex (n:=.laur v) i) M} (h : Deep 0 x) :
    ∃ y, Blank w (x - tap _ y) := by
  exact (prefix_criterion w i).2.2 x h

lemma spot_mero {S} (w : Cell F v) {x : Val D (B.vertex (n:=.glob S) i) M}
    (h : spot w (send (Node.toLaur S v) x) = 0) : x = 0 := by
  exact mero_detect w h

/-- Sharp pin-to-depth via contact on short arcs. -/
lemma match_zero {δ : ℝ} (d : 0 < δ) (ij : i ≠ j) (γ : F.G) (w : Cell F v)
    {T : Curr C} (x : T ⟶ Vert D v i M) (y : T ⟶ Vert D v j M)
    (eq : ∀ t p, Span δ p →
      step (ltoe j γ p) (pap x t) = step (tip ij) (pap y t))
    (deep : ∀ t, Deep (a:=B.vertex j) (D.width j / F.mass w.val) (pap y t)) :
    x = 0 := by
  exact Contact.zero d ij γ w x y eq deep


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

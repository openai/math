module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Join
public import OAI.NumberTheory.BSD.C05.Grid.Pair.FaceLift
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Lift

/-!
# Joining along composable splits

Includes compatibility of joining along a split with padding.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2

public section

namespace OAI.NumberTheory.BSD.C05

variable {M : MarkAlg}

namespace PadEdge

variable {ι κ : Bool → Type} {a : Type}
  [∀ c, Finite (ι c)] [Finite a] [∀ c, Finite (κ c)] (p : PadEdge ι a κ)

lemma joinFace_iso (f g) :
    p.joinFace f g = p.iso.joinFace f (asFace g) := rfl

omit [∀ c, Finite (κ c)] in
lemma joinWidth_iso (U V) :
    p.joinWidth U V = p.iso.joinWidth U (asWidth V) := rfl

lemma joinLbl_iso (x : FLbl M ι) (y : PLbl a) :
    p.joinLbl x y = p.iso.joinLbl x (asLbl y) := by
  rw [DIso.joinLbl, p.iso_left, p.iso_right]
  apply FLbl.ext
  · simp [joinLbl, asLbl, DWallPos.lift_pad]
  · simp [asLbl, mark_joinLbl]
    rfl

lemma deg_joinLbl (x : FLbl M ι) (y : PLbl a) :
    (p.joinLbl x y).deg = p.joinWidth x.deg y.deg := by
  rw [joinLbl_iso, DIso.deg_joinLbl, deg_asLbl, joinWidth_iso]

lemma joinLbl_one (x : FLbl M ι) :
    p.joinLbl x 1 = x.lift p.left.toEmb := by
  rw [joinLbl_iso, asLbl_one, DIso.joinLbl, FLbl.lift_one, mul_one, iso_left]

end PadEdge

namespace DIso

section

variable {ι κ σ τ υ ω : Bool → Type}
  [∀ c, Finite (ι c)] [∀ c, Finite (κ c)] [∀ c, Finite (σ c)]
  [∀ c, Finite (τ c)] [∀ c, Finite (υ c)] [∀ c, Finite (ω c)]
  (s : DSplit τ σ ω) (t : DSplit ι κ τ)

section

variable (u : DSplit ι υ ω) (v : DSplit κ σ υ)
  (h₁ : s.left.comp t.left = u.left)
  (h₂ : s.left.comp t.right = u.right.comp v.left)
  (h₃ : s.right = u.right.comp v.right)

include h₁ h₂ h₃

lemma joinFace_assoc (x : DFace ι) (y : DFace κ) (z : DFace σ) :
    s.joinFace (t.joinFace x y) z = u.joinFace x (v.joinFace y z) := by
  funext c
  apply Face.thick_injective
  simp only [joinFace_apply, QEmb.thick_joinFace, map_add, WallExp.lift_lift,
    ← left_apply, ← right_apply, ← DEmb.comp_apply, h₁, h₂, h₃]
  exact add_assoc ..

omit [∀ c, Finite (ω c)] in
lemma joinWidth_assoc (x : DWidth ι) (y : DWidth κ) (z : DWidth σ) :
    s.joinWidth (t.joinWidth x y) z = u.joinWidth x (v.joinWidth y z) := by
  simp only [joinWidth, DWidth.lift_add, DWidth.lift_lift, h₁, h₂, h₃]
  exact add_assoc ..

lemma joinLbl_assoc (x : FLbl M ι) (y : FLbl M κ) (z : FLbl M σ) :
    s.joinLbl (t.joinLbl x y) z = u.joinLbl x (v.joinLbl y z) := by
  simp only [joinLbl, FLbl.lift_mul, FLbl.lift_lift, h₁, h₂, h₃]
  exact mul_assoc ..

end

section

variable (u : DSplit υ κ ω) (v : DSplit ι σ υ)
  (h₁ : s.left.comp t.left = u.left.comp v.left)
  (h₂ : s.left.comp t.right = u.right)
  (h₃ : s.right = u.left.comp v.right)

include h₁ h₂ h₃

lemma joinFace_right_comm (x : DFace ι) (y : DFace κ) (z : DFace σ) :
    s.joinFace (t.joinFace x y) z = u.joinFace (v.joinFace x z) y := by
  funext c
  apply Face.thick_injective
  simp only [joinFace_apply, QEmb.thick_joinFace, map_add, WallExp.lift_lift,
    ← left_apply, ← right_apply, ← DEmb.comp_apply, h₁, h₂, h₃]
  exact add_right_comm ..

omit [∀ c, Finite (ω c)] in
lemma joinWidth_right_comm (x : DWidth ι) (y : DWidth κ) (z : DWidth σ) :
    s.joinWidth (t.joinWidth x y) z = u.joinWidth (v.joinWidth x z) y := by
  simp only [joinWidth, DWidth.lift_add, DWidth.lift_lift, h₁, h₂, h₃]
  exact add_right_comm ..

lemma joinLbl_right_comm (x : FLbl M ι) (y : FLbl M κ) (z : FLbl M σ) :
    s.joinLbl (t.joinLbl x y) z = u.joinLbl (v.joinLbl x z) y := by
  simp only [joinLbl, FLbl.lift_mul, FLbl.lift_lift, h₁, h₂, h₃]
  exact mul_right_comm ..

end

end

open PadEdge

variable {α β α' β' : Type} {ι : Bool → Type}
  [Finite α] [Finite β] [Finite α'] [Finite β'] [∀ c, Finite (ι c)]
  (s : DSplit (DPair α β) ι (DPair α' β')) (b : Type) [Finite b] (e : Edge)

lemma tier_joinFace
    (x : DFace (e.src.axes b α β)) (y : Face (e.layer.axes b) ℝ) (z : DFace ι) :
    (s.tier b e.dst).joinFace ((e.pad b α β).joinFace x y) z =
      (e.pad b α' β').joinFace ((s.tier b e.src).joinFace x z) y := by
  rw [joinFace_iso, joinFace_iso]
  apply joinFace_right_comm
  · rw [iso_left, iso_left, s.tier_edge₁]
  · rw [iso_right, iso_right, s.tier_edge₂]
  · rw [iso_left]; exact s.tier_edge₃ ..

lemma tier_joinWidth
    (x : DWidth (e.src.axes b α β)) (y : Herm (e.layer.axes b) ℝ) (z : DWidth ι) :
    (s.tier b e.dst).joinWidth ((e.pad b α β).joinWidth x y) z =
      (e.pad b α' β').joinWidth ((s.tier b e.src).joinWidth x z) y := by
  rw [joinWidth_iso, joinWidth_iso]
  apply joinWidth_right_comm
  · rw [iso_left, iso_left, s.tier_edge₁]
  · rw [iso_right, iso_right, s.tier_edge₂]
  · rw [iso_left]; exact s.tier_edge₃ ..

lemma tier_joinLbl
    (x : FLbl M (e.src.axes b α β)) (y : PLbl (e.layer.axes b)) (z : FLbl M ι) :
    (s.tier b e.dst).joinLbl ((e.pad b α β).joinLbl x y) z =
      (e.pad b α' β').joinLbl ((s.tier b e.src).joinLbl x z) y := by
  rw [joinLbl_iso, joinLbl_iso]
  apply joinLbl_right_comm
  · rw [iso_left, iso_left, s.tier_edge₁]
  · rw [iso_right, iso_right, s.tier_edge₂]
  · rw [iso_left]; exact s.tier_edge₃ ..

end DIso
end OAI.NumberTheory.BSD.C05

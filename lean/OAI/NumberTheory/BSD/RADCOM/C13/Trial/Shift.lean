module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Defs
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetMap
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Coh

/-!
# Transport of cones
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Cones Sheet OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {Λ : Type*} (l l' : Loom D Λ) (B : Box) (u : ℝ) (S : D.C.Ob)

/-- Tensor with S then map by f. -/
abbrev shiftCut (f : D.G.Arr) (X : D.G.Cut) :=
  f.map (X * (D.η.ob S).full)

/-- Generator transport hypotheses. -/
structure Shift (sh : Shape) (f : D.G.Arr) : Prop where
  on : f :ₒ D.η.ob (l.obj B u * S) ⟶ D.η.ob (l'.obj B u)
  iso : f.Iso
  box {C} : C ≤ B →
    shiftCut S f ((l.net B u).box C) = (l'.net B u).box C
  y {i} : i ∈ sh.Y → ∀ g h,
    shiftCut S f ((l.net B u).y i g h) = (l'.net B u).y i g h
  z {i} : i ∈ sh.Z → ∀ g h,
    shiftCut S f ((l.net B u).z i g h) = (l'.net B u).z i g h

namespace Shift
variable [D.Here] {l l' B u S} {sh : Shape} {f : D.G.Arr}
    (h : Shift l l' B u S sh f)
include h

private lemma scale :
    ScaleOn (l.net B u).lo (l.net B u).hi len (l'.net B u).lo (l'.net B u).hi len
      (shiftCut S f) (D.r S) := by
  simpa only [one_mul] using!
    (h.iso.scaleOn h.on).comp (D.scaleOn_right _ _)

private lemma carries :
    (l.net B u).Carries (l'.net B u) B sh (shiftCut S f) :=
  ⟨⟨h.scale.lo, h.scale.hi, fun _ ha => h.box ha⟩, fun _ => h.y, fun _ => h.z⟩

variable {m : Pairing Λ} {R : ℝ} (law : (l.net B u).Law B sh len R m)
include law

lemma generic : (l'.net B u).Law B sh len (D.r S * R) m :=
  law.map h.carries h.scale (Cut.isRankOn bot_le)

lemma cone {t : Test} (ht : t.s ⊆ m.s) :
    shiftCut S f ((l.net B u).cone B m t) = (l'.net B u).cone B m t :=
  law.map_cone h.carries h.scale (Cut.isRankOn bot_le) le_rfl ht

end Shift

end OAI.NumberTheory.BSD.RADCOM.C13.Trial

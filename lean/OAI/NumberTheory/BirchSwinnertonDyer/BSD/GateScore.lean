module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Tensor

/-! # Gates acting on simple scores

An iso gate on marker+spectator **fixes** a marker score
when it preserves all levels. Also some cylinder identities. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H

namespace BSD.FullSha

variable {A : Arith.{u}}

namespace Gate
variable {V M X : A.C}


open SimpleScore
open SimpleScore (cylL cylR)

def Fixes (u : Gate V M) (f : SimpleScore (Cut V)) : Prop :=
  f.All u.Preserves

variable {u : Gate V M} {f g : SimpleScore (Cut V)}

theorem closedPred_preserves (u : Gate V M) : ClosedPred u.Preserves :=
  ⟨u.preserves_bot, u.preserves_top, fun h => h.inf, fun h => h.sup⟩

theorem fixes_iff :
    u.Fixes f ↔ u ▶ₐ f.cylL M = f.cylL M :=
  ⟨fun h => SimpleScore.ext h, fun h t =>
    congrArg (fun k : SimpleScore (Cut (V ⊗ M)) => k.level t) h⟩

theorem Fixes.slide (h : u.Fixes f) : u ▶ₐ f.cylL M = f.cylL M :=
  fixes_iff.mp h

theorem Fixes.after (h : u.Fixes f) (X : A.C) : (u.after X).Fixes f :=
  fun t => (h t).after X

theorem Fixes.scale (h : u.Fixes f) (a : ℝ) : u.Fixes (f.scale a) :=
  All.scale h a

theorem Fixes.shift (h : u.Fixes f) (a : ℝ) : u.Fixes (f.shift a) :=
  All.shift h a

theorem Fixes.add (h : u.Fixes f) (h' : u.Fixes g) : u.Fixes (f + g) :=
  All.add u.closedPred_preserves h h'

theorem Fixes.before (h : u.Fixes f) (p : SimpleScore (Cut X)) :
    (u.before X).Fixes (p ⊠ₐ f) :=
  Fixes.add (f := p.cylL V) (g := f.cylR X)
    (fun _ => u.preserves_top.before _) (fun t => (h t).before ⊤)

theorem Fixes.symm (h : u.Fixes f) : Fixes u.symm f := fun t => (h t).symm

theorem Fixes.trans {v : Gate V M} (h : u.Fixes f) (k : v.Fixes f) :
    Fixes (u ≪≫ v) f := fun t => (h t).trans (k t)

theorem Fixes.strict (h : u.Fixes f) (t : ℝ) : u.Preserves (f.strict t) :=
  All.strict h t

theorem fixes_spectator (f : SimpleScore (Cut V)) (e : M ≅ M) :
    (spectator V e).Fixes f := fun _ => spectator_preserves ..


theorem fixes_const (u : Gate V M) (a : ℝ) : u.Fixes (const a) :=
  all_const u.preserves_bot u.preserves_top _

theorem Fixes.slide_tensor (h : u.Fixes f) (p : SimpleScore (Cut M)) :
    u ▶ₐ (f ⊠ₐ p) = f.cylL M + u ▶ₐ p.cylR V := by
  rw [SimpleScore.tensor, slideIso_add, h.slide]

end Gate
end BSD.FullSha

namespace BSD.P2.SimpleScore

variable {A : Arith.{u}} {X X' Y Y' : A.C} (x : SimpleScore (Cut X)) (y : SimpleScore (Cut Y))

theorem tensor_assoc_symm {Z : A.C} (z : SimpleScore (Cut Z)) :
    (α_ X Y Z).symm ▶ₐ (x ⊠ₐ y ⊠ₐ z) = (x ⊠ₐ y) ⊠ₐ z := by
  rw [← tensor_assoc, slideIso_symm_slideIso]

theorem slide_whiskerLeft (e : Y ≅ Y') :
    (X ◁ᵢ e) ▶ₐ (x ⊠ₐ y) = x ⊠ₐ e ▶ₐ y := by
  rw [show X ◁ᵢ e = Iso.refl X ⊗ᵢ e by ext; simp, slideIso_tensor, slideIso_refl]

theorem slide_whiskerRight (e : X ≅ X') :
    (e ▷ᵢ Y) ▶ₐ (x ⊠ₐ y) = e ▶ₐ x ⊠ₐ y := by
  rw [show e ▷ᵢ Y = e ⊗ᵢ Iso.refl Y by ext; simp, slideIso_tensor, slideIso_refl]

end BSD.P2.SimpleScore

namespace BSD.FullSha.Gate
open SimpleScore

variable {A : Arith.{u}} {V M X : A.C}
variable (u : Gate V M) (x : SimpleScore (Cut X))
variable (v : SimpleScore (Cut V)) (p : SimpleScore (Cut M))

theorem slide_before_assoc (t : SimpleScore (Cut (V ⊗ M))) :
    u.before X ▶ₐ (α_ X V M).symm ▶ₐ (x ⊠ₐ t) =
      (α_ X V M).symm ▶ₐ (x ⊠ₐ u ▶ₐ t) := by
  rw [before, slideIso_trans, slideIso_slideIso_symm, slideIso_trans, slide_whiskerLeft]

theorem slide_after_assoc (t : SimpleScore (Cut (V ⊗ M))) :
    u.after X ▶ₐ α_ V M X ▶ₐ (t ⊠ₐ x) =
      α_ V M X ▶ₐ (u ▶ₐ t ⊠ₐ x) := by
  rw [after, slideIso_trans, slideIso_symm_slideIso, slideIso_trans, slide_whiskerRight]

theorem slide_before :
    u.before X ▶ₐ ((x ⊠ₐ v) ⊠ₐ p) =
      (α_ X V M).symm ▶ₐ (x ⊠ₐ u ▶ₐ (v ⊠ₐ p)) := by
  rw [← tensor_assoc_symm, slide_before_assoc]

theorem slide_after :
    u.after X ▶ₐ (v ⊠ₐ p ⊠ₐ x) =
      α_ V M X ▶ₐ (u ▶ₐ (v ⊠ₐ p) ⊠ₐ x) := by
  rw [← tensor_assoc, slide_after_assoc]

theorem slide_spectator (e : M ≅ M) :
    spectator V e ▶ₐ (v ⊠ₐ p) = v ⊠ₐ e ▶ₐ p :=
  slide_whiskerLeft ..

theorem slide_before_cylR (X : A.C) :
    u.before X ▶ₐ p.cylR (X ⊗ V) =
      (α_ X V M).symm ▶ₐ (u ▶ₐ p.cylR V).cylR X := by
  simpa using slide_before u (0 : SimpleScore (Cut X)) 0 p

theorem slide_after_cylR :
    u.after X ▶ₐ (p ⊠ₐ x).cylR V =
      α_ V M X ▶ₐ (u ▶ₐ p.cylR V ⊠ₐ x) := by
  simpa using slide_after u x 0 p

end BSD.FullSha.Gate

end OAI.NumberTheory.BirchSwinnertonDyer

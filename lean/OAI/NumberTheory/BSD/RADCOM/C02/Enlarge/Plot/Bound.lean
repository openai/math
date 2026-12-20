module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Gray
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plot.Bind
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Transfer

/-!
# Blocks on the expanded web and assignment result
-/


noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR Mark Layout
variable {F : Frame} {τ : Type}
local notation "𝓡" => Mark.frame F τ
open Exp
variable [Copies F] {D : τ → Slots}
variable {X Y Z U : Exp.frame F D}
local notation "𝓔" => Exp.frame F D

namespace Pivot

open Web Loose C02

variable [Full F] {W : Web (Mark.frame F τ)} [Lat W] [Loose W] {p : Pivot W D}

instance : BlockData p.web where
  stack I {_} x := ⟨_, Still.stack I (fun i => Point.still (x i))⟩
  mix I {_} g x := ⟨_, Still.mix I g (Point.still x)⟩

lemma display_stack (I : Slots) (x : I → p.web X) :
    display (stack I x) = lstk I (fun i => display (x i)) := rfl

lemma display_mix (I : Slots) (g : I.GLQ) (x : p.web ((𝓔).copy I ▣ X)) :
    display (mix I g x) = lmix I (A := face X) g (display x) := rfl

lemma stack_const (I : Slots) (x : p.web X) :
    stack I (fun _ => x) = 0 ⊗ᵍ x := by
  have h : p.up (0 : base W (F.copy I)) = 0 := up_zero
  apply display_inj
  rw (transparency := .instances) [← h, display_paste]
  exact lstk_const I (display x)

lemma stack_ten (I : Slots) (x : I → p.web X) (y : p.web Y) :
    (𝓔).assoc _ _ _ ▷ᵍ (stack I x ⊗ᵍ y) = stack I (fun i => x i ⊗ᵍ y) := by
  apply display_inj
  rw [display_assoc, display_stack, display_stack]
  rw (transparency := .instances) [lstk_ten, Wire.lift_lstk]
  rfl

lemma mix_ten [AllTight W] (I : Slots) (g : I.GLQ)
    (x : p.web ((𝓔).copy I ▣ X)) (y : p.web Y) :
    mix I g ((𝓔).assoc _ _ _ ▷ᵍ (x ⊗ᵍ y)) =
      (𝓔).assoc _ _ _ ▷ᵍ (mix I g x ⊗ᵍ y) := by
  apply display_inj
  rw [display_mix, display_assoc, display_assoc, display_mix]
  rw (transparency := .instances) [Wire.lift_lmix, lmix_ten]

lemma mix_act (I : Slots) (g : I.GLQ) (e : X ⟶ᵍ Y)
    (x : p.web ((𝓔).copy I ▣ X)) :
    mix I g (((𝓔).id _ ⊠ᵍ e) ▷ᵍ x) =
      ((𝓔).id _ ⊠ᵍ e) ▷ᵍ mix I g x := by
  have a := fits_array I (fits_mirror e (pick e))
  apply display_inj
  rw [display_mix, display_act a, display_act a, display_mix]
  exact lmix_act I g (mirror e (pick e)) _

lemma mirror_fits' (g : X ⟶ᵍ Y) (h : Hom X.lay Y.lay) :
    Fits (page X) (page Y) g ((mirror g h).1 ⌣ₘ h) := by
  have e : (mirror g h).1 ⌣ₘ h = mirror g h :=
    Prod.ext rfl (mirror_lay g h).symm
  rw [e]
  exact fits_mirror g h

lemma ctrl_stack (I : Slots) (g : I → (X ⟶ᵍ Y)) (x : I → p.web X) :
    (𝓔).ctrl I g ▷ᵍ stack I x = stack I (fun i => g i ▷ᵍ x i) := by
  let h := pick (g (Classical.choice I.ne))
  let b := fun i => (mirror (g i) h).1
  apply display_inj
  rw [display_act (fits_ctrl I g b h (fun i => mirror_fits' (g i) h)), display_stack,
    display_stack]
  exact (ctrl_lstk (A := face X) (B := face Y) I b h (fun i => display (x i))).trans
    (congrArg (lstk I) (funext fun i => (display_act (mirror_fits' (g i) h) (x i)).symm))

lemma display_perm (I J : Slots) (e : I ≃ J)
    (x : p.web ((𝓔).copy I ▣ X)) :
    display ((𝓔).rowsPerm X I J e ▷ᵍ x) =
      arrayPerm I J (face X) e ▷ᵍ display x :=
  display_act (fits_front (F.perm I J e) X) x

lemma display_fuse (I J : Slots) (x : p.web ((𝓔).copy I ▣ (𝓔).copy J ▣ X)) :
    display ((𝓔).rowsFuse X I J ▷ᵍ x) =
      arrayFuse I J (face X) ▷ᵍ display x :=
  display_act ((fits_assoc (F.copy I) (F.copy J) X).inv.trans (fits_front (F.fuse I J) X)) x

lemma perm_stack (I J : Slots) (e : I ≃ J) (x : I → p.web X) :
    (𝓔).rowsPerm X I J e ▷ᵍ stack I x = stack J (fun j => x (e.symm j)) := by
  apply display_inj
  rw [display_perm, display_stack, display_stack]
  exact perm_lstk I J e (fun i => display (x i))

lemma fuse_stack (I J : Slots) (x : I → J → p.web X) :
    (𝓔).rowsFuse X I J ▷ᵍ stack I (fun i => stack J (x i)) =
      stack (I.prod J) (fun ij => x ij.1 ij.2) := by
  apply display_inj
  rw [display_fuse]
  exact fuse_lstk I J (fun i j => display (x i j))

lemma display_only (I : Slots) (i : I) (x y : p.web X) :
    display (stack I (I.only i x y)) = lstk I (I.only i (display x) (display y)) := by
  rw [display_stack]
  apply congrArg
  funext j; unfold Slots.only
  split <;> rfl

lemma display_pair (x y : p.web X) :
    display (x ⊕ᵍ y) = display x ⊕ₘ display y := by
  unfold pairStack lpair
  rw [display_stack]
  apply congrArg
  funext b; cases b <;> rfl

lemma display_inf (x y : p.web X) : display (x ⊓ y) = display x ⊓ display y := rfl
lemma display_sup (x y : p.web X) : display (x ⊔ y) = display x ⊔ display y := rfl

lemma mix_only (I : Slots) (g : I.GLQ) (i j : I) (hg : I.Single g i j)
    (x u : p.web X) (h : u ≤ x) :
    mix I g (stack I (I.only i x u)) = stack I (I.only j x u) := by
  apply display_inj
  rw [display_mix, display_only, display_only]
  exact lmix_only I g i j hg (display x) (display u) h

lemma shear_elim (x y u v : p.web X) (h₁ : u ≤ x) (h₂ : u ≤ y)
    (h₃ : x ≤ v) (h₄ : y ≤ v) :
    shear x y ⊓ (v ⊕ᵍ u) = ((x ⊓ y) ⊕ᵍ u) ∧
    shear x y ⊔ (v ⊕ᵍ u) = (v ⊕ᵍ (x ⊔ y)) := by
  obtain ⟨a,b⟩ := lshear_elim (display x) (display y) (display u) (display v) h₁ h₂ h₃ h₄
  constructor
  · apply display_inj
    rw [display_inf, shear, display_mix, display_pair, display_pair, display_pair, display_inf]
    exact a
  · apply display_inj
    rw [display_sup, shear, display_mix, display_pair, display_pair, display_pair, display_sup]
    exact b

instance [AllTight W] : Blocks p.web where
  stack_inf I {_} x y := display_inj
    (lstk_inf I (fun i => display (x i)) (fun i => display (y i)))
  stack_sup I {_} x y := display_inj
    (lstk_sup I (fun i => display (x i)) (fun i => display (y i)))
  stack_shift I {_} x t := display_inj
    (lstk_shift I (fun i => display (x i)) t)
  dist_stack I {_} x y := dist_lstk I (fun i => display (x i)) (fun i => display (y i))
  stack_const I := stack_const I
  stack_ten I := stack_ten I
  ctrl_stack I := ctrl_stack I
  perm_stack I J := perm_stack I J
  fuse_stack I J := fuse_stack I J

  mix_id I {X} x := display_inj (lmix_id (A := face X) I (display x))
  mix_trans I {X} g h x := display_inj (lmix_trans (A := face X) I g h (display x))
  mix_inf I {X} g x y := display_inj (lmix_inf (A := face X) I g (display x) (display y))
  mix_shift I {X} g x t := display_inj (lmix_shift (A := face X) I g (display x) t)
  dist_mix I {X} g x y := dist_lmix (A := face X) I g (display x) (display y)
  mix_act I := mix_act I
  mix_ten I := mix_ten I
  mix_const I {_} g x := display_inj (lmix_const I g (display x))
  mix_only I := mix_only I
  shear_elim := shear_elim

lemma windows (hw : LooseWindow W) : p.web.Windows := by
  intro X x y hxy
  exact Cell.Win.of_injective (e := looseCell W (face X)) (fun _ => display)
    (hw _ (display x) (display y) hxy)
    (fun _ => display_inj)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun K I x => display_fuse K I (stack K x))
    (fun I J f x => display_perm I J f x)
    (fun _ _ _ => rfl)

def exhibit (p : Pivot W D) : Exhibit W p.web where
  up := p.up
  dist_up _ _ := rfl
  len_up := up_length
  up_inf _ _ := rfl
  up_sup _ _ := rfl
  up_zero _ := up_zero
  up_shift _ _ := rfl
  up_ten := up_ten
  up_act g x := up_act x g
  up_stack _ _ := rfl
  up_mix _ _ _ := rfl
  see := display
  dist_see _ _ := rfl
  see_up _ := rfl
  see_ten := display_paste
  see_front g x := display_act (fits_front g _) x
  see_assoc x := display_act (fits_assoc _ _ _) x

end Pivot

open C02

namespace Grove

variable [Full F] {σ : Type 1} {S : Signals F} {r : σ → Meter S τ}
variable (p : Grove r D)

def pivot (a : σ) : Pivot (r a).W D where
  tip X := p.apex X a
  plain_tip A := p.apex_plain a A
  mirror_tip g h := p.mirror_apex g h a
  weave_tip X Y := p.weave_apex X Y a

variable [∀ a, TrivialCenter (r a).W] [∀ a, AllTight (r a).W]
  (hw : ∀ a, LooseWindow (r a).W)

def gray (a : σ) : Gray p a where
  V := (p.pivot a).web
  center := inferInstance
  windows := Pivot.windows (hw a)
  e := (p.pivot a).exhibit
  see_zero _ := rfl
  see_len := Pivot.display_length
  see_shift _ _ := rfl
  see_sup _ _ := rfl
  see_stack _ := Pivot.display_stack _
  see_mix _ := Pivot.display_mix _
  see_full := Pivot.display_surj

lemma recipes : Recipes (p.gray hw) where
  act u :=
    ⟨mirrorRow u (pick u), pick u, fun _ x =>
      mirror_inv_fit u (pick u) (Pivot.display x)⟩
  ten X Y :=
    ⟨weaveSlots X Y, weaveLayout X Y, weaveRow X Y, fun _ x y =>
      weave_recipe (Pivot.display x) (Pivot.display y)⟩

end Grove

public theorem provideAssignment : Assignment where
  build := by
    intro _ _ _ _ _ _ _ hc ht hw _ _ p
    let := hc
    let := ht
    exact ⟨p.gray hw, p.recipes hw⟩

end OAI.NumberTheory.BSD.RADCOM.Enlarge

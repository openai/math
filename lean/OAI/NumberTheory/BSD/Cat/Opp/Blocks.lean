module

public import OAI.NumberTheory.BSD.Cat.Opp.Mirror
public import OAI.NumberTheory.BSD.Cat.Opp.Ann
import OAI.NumberTheory.BSD.C02.Win.Window
import OAI.NumberTheory.BSD.C02.Win.Matrix
import OAI.NumberTheory.HeckeWeil.G.Mix

/-!
# Reversing a web with windows

* Copy stacks are unchanged.
* Mix acts through inverse transpose.
* To know the Blocks laws (mix on axes and the shear equations for
  the reversed order), we use window representations. Reverse window
  representations then follow with no further work beyond duality.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil G AR OAI.NumberTheory.BSD.C02

namespace OAI.NumberTheory.BSD.C02.Win

/-! ## The two linear identities for Blocks -/

open Box

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W] {A : F} {x y : W A}

section

variable (h : x ≤ y)

private def panel (I : Slots) (i : I) : box h I :=
  assemble h I (I.only i ⟨x,le_rfl,h⟩ ⟨y,h,le_rfl⟩)

private lemma val_panel (I : Slots) (i : I) :
    (panel h I i).val = stack I (I.only i x y) :=
  congrArg (stack I) (only_map ..)

private lemma mem_panel (e : (box h).Rep) (I : Slots) (i : I) (z : I → e.V) :
    z ∈ e.enc I (panel h I i) ↔ z i = 0 := by
  rw [panel, e.mem_enc_assemble]
  constructor
  · intro g
    simpa [Slots.only, e.base_lo] using g i
  · intro g k
    by_cases a : k = i
    · subst k; rw [g]; exact Submodule.zero_mem _
    · simp [Slots.only, a, e.base_hi]

private lemma panel_mix (e : (box h).Rep) (I : Slots) (g : I.GLQ) (i j : I)
    (hg : I.Single g i j) :
    (box h).mix I (contra I g) (panel h I i) = panel h I j := by
  classical
  apply e.inj
  rw [e.enc.map_mix]
  ext z
  rw [mem_panel, mem_mix, mem_panel, mat_contra_symm, act_apply]
  obtain ⟨c,hc⟩ := hg
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hi : (I.only i (1 : ℚ) 0) = 0 := by
      apply g.injective
      rw [hc, map_zero]
      funext; simp [Slots.only]
    simpa [Slots.only] using congrFun hi i
  simp [mat_apply, hc, Slots.only, ite_smul, hc0]

end

public lemma mix_only_lower [Windows W] (h : x ≤ y) (I : Slots) (g : I.GLQ) (i j : I)
    (hg : I.Single g i j) :
    mix I (contra I g) (stack I (I.only i x y)) = stack I (I.only j x y) := by
  obtain ⟨e⟩ := Windows.rep h
  rw [← val_panel h, ← val_panel h]
  exact congrArg Subtype.val (panel_mix h e I g i j hg)

section
open Slots

private def both {α : Type*} (a b : α) : Bool → α
  | false => a
  | true => b

variable (h : x ≤ y)

private def twoCol (a b : Set.Icc x y) : box h two :=
  assemble h two (both a b)

private def rowMix (a b : Set.Icc x y) : box h two :=
  (box h).mix two (contra two boolShear) (twoCol h a b)

private lemma val_twoCol (a b : Set.Icc x y) :
    (twoCol h a b).val = a.val ⊕ᵍ b.val := by
  apply stack_congr
  intro i; cases i <;> rfl

private lemma val_rowMix (a b : Set.Icc x y) :
    (rowMix h a b).val = mix two (contra two boolShear) (a.val ⊕ᵍ b.val) := by
  rw [← val_twoCol h]; rfl

variable (e : (box h).Rep)

private lemma mem_twoCol (a b : Set.Icc x y) (z : two → e.V) :
    z ∈ e.enc two (twoCol h a b) ↔ z false ∈ e.base a ∧ z true ∈ e.base b := by
  rw [twoCol, e.mem_enc_assemble]
  exact Bool.forall_bool

private lemma shear_mat (z : two → e.V) :
    act e.V (mat two (contra two boolShear).symm) z =
      both (z false + z true) (z true) := by
  rw [mat_contra_symm]
  funext i
  rw [act_apply, Fintype.sum_bool]
  cases i <;> simp [mat_apply, boolShear, Slots.only, both, add_comm]

private lemma mem_rowMix (a b : Set.Icc x y) (z : two → e.V) :
    z ∈ e.enc two (rowMix h a b) ↔ z false + z true ∈ e.base a ∧ z true ∈ e.base b := by
  rw [rowMix, e.enc.map_mix, mem_mix, mem_twoCol, shear_mat]
  rfl

include e in
private lemma rowMix_inf (a b : Set.Icc x y) :
    rowMix h a b ⊓ twoCol h ⟨x,le_rfl,h⟩ ⟨y,h,le_rfl⟩ =
      twoCol h ⟨x,le_rfl,h⟩ (a ⊓ b) := by
  apply e.inj
  rw [e.enc.map_inf]
  ext z
  rw [Submodule.mem_inf, mem_rowMix, mem_twoCol, mem_twoCol, e.base_lo, e.base_hi,
    Submodule.mem_bot, and_iff_left Submodule.mem_top, e.base_inf, Submodule.mem_inf]
  by_cases q : z false = 0 <;> simp [q]

include e in
private lemma rowMix_sup (a b : Set.Icc x y) :
    rowMix h a b ⊔ twoCol h ⟨x,le_rfl,h⟩ ⟨y,h,le_rfl⟩ =
      twoCol h (a ⊔ b) ⟨y,h,le_rfl⟩ := by
  apply e.inj
  rw [e.enc.map_sup]
  ext z
  rw [mem_twoCol, e.base_sup, e.base_hi, and_iff_left Submodule.mem_top]
  constructor
  · intro hz
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mem_rowMix] at hp
    rw [mem_twoCol, e.base_lo, Submodule.mem_bot] at hq
    rw [Pi.add_apply, hq.1, add_zero]
    exact Submodule.mem_sup.mpr ⟨_, hp.1, _, Submodule.neg_mem _ hp.2, by simp⟩
  · intro hz
    obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp hz
    let t := both (z false) (-q)
    refine Submodule.mem_sup.mpr ⟨t, ?_, z - t, ?_, add_sub_cancel ..⟩
    · rw [mem_rowMix]
      change z false + -q ∈ _ ∧ _
      exact ⟨by simpa [← he], Submodule.neg_mem _ hq⟩
    · rw [mem_twoCol, e.base_lo, e.base_hi, Submodule.mem_bot]
      exact ⟨sub_self _, Submodule.mem_top⟩

set_option backward.isDefEq.respectTransparency false in
public lemma shear_elim_contra [Windows W] (a b : W A)
    (ha : a ≤ y) (hb : b ≤ y) (ha' : x ≤ a) (hb' : x ≤ b) :
    mix two (contra two boolShear) (a ⊕ᵍ b) ⊔ (x ⊕ᵍ y) = ((a ⊔ b) ⊕ᵍ y) ∧
    mix two (contra two boolShear) (a ⊕ᵍ b) ⊓ (x ⊕ᵍ y) = (x ⊕ᵍ (a ⊓ b)) := by
  let h := ha'.trans ha
  let p : Set.Icc x y := ⟨a,ha',ha⟩
  let q : Set.Icc x y := ⟨b,hb',hb⟩
  obtain ⟨e⟩ := Windows.rep h
  constructor
  · have u := congrArg Subtype.val (rowMix_sup h e p q)
    rw [Set.Icc.coe_sup, val_twoCol, val_twoCol, val_rowMix] at u
    exact u
  · have u := congrArg Subtype.val (rowMix_inf h e p q)
    rw [Set.Icc.coe_inf, val_twoCol, val_twoCol, val_rowMix] at u
    exact u

end

public lemma axis_lower [Windows W] (I : Slots) (i : I)
    {z : W (F.copy I ▣ A)}
    (h₁ : stack I (I.only i x y) ≤ z) (h₂ : z ≤ diag I y) :
    ∃ a, stack I (I.only i a y) = z := by
  have h : x ≤ y := by simpa [Slots.only] using (stack_le_iff ..).mp (h₁.trans h₂) i
  have ha : stack I (I.only i x y) ⊔ stack I (I.only i y x) = diag I y := by
    rw [← Blocks.stack_sup]
    apply stack_congr
    intro j; unfold Slots.only
    split
    · exact sup_eq_right.mpr h
    · exact sup_eq_left.mpr h
  have hb : stack I (I.only i x y) ⊓ stack I (I.only i y x) = diag I x := by
    rw [← Blocks.stack_inf]
    apply stack_congr
    intro j; unfold Slots.only
    split
    · exact inf_eq_left.mpr h
    · exact inf_eq_right.mpr h
  obtain ⟨a,ga⟩ := Windows.axis I i
    (hb.ge.trans ((inf_le_inf_right _ h₁).trans_eq (inf_comm ..))) inf_le_left
  have hv := sup_inf_assoc_of_le (stack I (I.only i y x)) h₁
  rw [ha, inf_eq_right.mpr h₂, ← ga, ← Blocks.stack_sup] at hv
  refine ⟨x ⊔ a, Eq.trans ?_ hv.symm⟩
  apply stack_congr
  intro j; unfold Slots.only
  split
  · rfl
  · exact (sup_eq_left.mpr h).symm

end OAI.NumberTheory.BSD.C02.Win

@[expose] public section
namespace OAI.NumberTheory.HeckeWeil.G.Web

open BSD.C02.Win

variable {F : Frame} [Copies F] (W : Web F) [Lat W] [Blocks W] [Windows W]

set_option backward.isDefEq.respectTransparency false in
instance : Blocks W.rev where
  stack I _ := stack (W := W) I
  mix I _ g := mix (W := W) I (contra I g)
  stack_inf I _ x y := Blocks.stack_sup (W := W) I x y
  stack_sup I _ x y := Blocks.stack_inf (W := W) I x y
  stack_shift I _ x s := Blocks.stack_shift (W := W) I x (-s)
  dist_stack I _ x y := Blocks.dist_stack (W := W) I x y
  stack_const I _ x := Blocks.stack_const (W := W) I x
  stack_ten I _ _ x y := Blocks.stack_ten (W := W) I x y
  ctrl_stack I _ _ g x := Blocks.ctrl_stack (W := W) I g x
  perm_stack I J _ e x := Blocks.perm_stack (W := W) I J e x
  fuse_stack I J _ x := Blocks.fuse_stack (W := W) I J x
  mix_id I _ x := by
    change mix (W := W) I (contra I (.refl ..)) x = x
    rw [contra_refl, Blocks.mix_id]
  mix_trans I _ g h x := by
    change mix (W := W) I (contra I (g.trans h)) x = _
    rw [contra_trans, Blocks.mix_trans]
  mix_inf I _ g x y := by exact mix_sup (W := W) I (contra I g) x y
  mix_shift I _ g x s := Blocks.mix_shift (W := W) I (contra I g) x (-s)
  dist_mix I _ g x y := Blocks.dist_mix (W := W) I (contra I g) x y
  mix_act I _ _ g e x := Blocks.mix_act (W := W) I (contra I g) e x
  mix_ten I _ _ g x y := Blocks.mix_ten (W := W) I (contra I g) x y
  mix_const I _ g x := Blocks.mix_const (W := W) I (contra I g) x
  mix_only I _ g i j hg x u h := mix_only_lower (W := W) h I g i j hg
  shear_elim x y u v h₁ h₂ h₃ h₄ :=
    shear_elim_contra (W := W) x y h₁ h₂ h₃ h₄

variable {A : F}

set_option backward.isDefEq.respectTransparency false in
lemma mirror_stack (I : Slots) (x : I → W A) :
    W.mirror (stack I x) = stack I (fun i => W.mirror (x i)) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma mirror_mix (I : Slots) (g : I.GLQ) (x : W (F.copy I ▣ A)) :
    W.mirror (mix I (contra I g) x) = mix I g (W.mirror x) := rfl

variable {W}

set_option backward.isDefEq.respectTransparency false in
lemma rep_rev {x y : W A} (h : x ≤ y) :
    Nonempty (box (W.mirror_le.mpr h)).Rep := by
  let d := W.mirror_le.mpr h
  let p (I : Slots) (z : box d I) : box h I := ⟨z.val,z.2.2,z.2.1⟩
  obtain ⟨e⟩ := Windows.rep h
  let r : Box.Hom (box d) (Box.subspaces (Module.Dual ℚ e.V)) := {
    app I z := ann I (e.enc I (p I z))
    map_bot I := (congrArg (ann I) (e.enc.map_top I)).trans (ann_top I)
    map_top I := (congrArg (ann I) (e.enc.map_bot I)).trans (ann_bot I)
    map_inf I u v :=
      (congrArg (ann I) (e.enc.map_sup I (p I u) (p I v))).trans (ann_sup ..)
    map_sup I u v :=
      (congrArg (ann I) (e.enc.map_inf I (p I u) (p I v))).trans (ann_inf ..)
    map_mix I g u :=
      (congrArg (ann I) (e.enc.map_mix I (contra I g) (p I u))).trans (ann_mix ..)
    map_perm I J c u :=
      (congrArg (ann J) (e.enc.map_perm I J c (p I u))).trans (ann_perm ..)
    map_block I J u :=
      (congrArg (ann _) (e.enc.map_block I J (fun i => p J (u i)))).trans (ann_block ..)
  }
  refine ⟨{ V := Module.Dual ℚ e.V, enc := r, inj := ?_ }⟩
  intro I a b g
  have t : p I a = p I b := e.inj I (ann_injective I g)
  exact Subtype.ext (congrArg (fun z : box h I => z.val) t)

variable (W)

set_option backward.isDefEq.respectTransparency false in
instance : Windows W.rev where
  axis := by
    intro A I i x y z h k
    exact axis_lower (W := W) I i k h
  rep := by
    intro A x y h
    exact rep_rev (W := W) (x := y) (y := x) h
  mix_fuse := by
    intro A I J g x
    change BSD.C02.Win.fuse I J A ▷ᵍ mix (W := W) I (contra I g) x =
      mix _ (contra _ (outer I J g)) _
    rw [contra_outer, Windows.mix_fuse]
    rfl

end OAI.NumberTheory.HeckeWeil.G.Web

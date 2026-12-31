module

public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.Geometry.Langlands.Rescaled.CAT0Rescaled
import OAI.NumberTheory.Langlands.EntropySplit

/-! # Rescaling an entropy geometry -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Geometry.Langlands

open Lab
variable {K : LabelKit} {G : Geo K} {A B : Lab K}

def Geo.zoom (G : Geo K) (c : PosReal) : Geo K where
  carrier A := Rescaled c (State G A)
  complete _ := inferInstance
  cat _ := inferInstance
  unit := ⟨fun _ _ => Rescaled.ext (Subsingleton.elim ..)⟩
  act e x := ⟨G.act e x.val⟩
  prod x y := ⟨G.prod x.val y.val⟩
  rate A := c.val^2 * G.rate A
  translate x t := ⟨G.translate x.val t⟩
  longitude x := c.val^2 * G.longitude x.val
  act_refl x := Rescaled.ext (G.act_refl x.val)
  act_trans e f x := Rescaled.ext (G.act_trans e f x.val)
  act_zero e := Rescaled.ext (G.act_zero e)
  dist_act e x y := congrArg (c.val * ·) (G.dist_act e x.val y.val)
  act_prod e f x y := Rescaled.ext (G.act_prod e f x.val y.val)
  act_assoc x y z := Rescaled.ext (G.act_assoc x.val y.val z.val)
  act_swap x y := Rescaled.ext (G.act_swap x.val y.val)
  act_unit x := Rescaled.ext (G.act_unit x.val)
  prod_zero A B := Rescaled.ext (G.prod_zero A B)
  dist_prod x x' y y' := by
    simp only [Rescaled.dist_eq, mul_pow]
    erw [G.dist_prod,mul_add]; rfl
  longitude_zero A := by erw [Rescaled.val_zero,G.longitude_zero,mul_zero]
  translate_add x s t := Rescaled.ext (G.translate_add x.val s t)
  dist_translate x y t := by
    simp only [Rescaled.dist_eq, mul_pow]
    erw [G.dist_translate]
    ring!
  act_translate e x t := Rescaled.ext (G.act_translate e x.val t)
  translate_prod x y t := Rescaled.ext (G.translate_prod x.val y.val t)
  anchor_control e he s t h := Rescaled.ext (G.anchor_control e he s t h)

variable {c : PosReal}

def unzoom : State (G.zoom c) A ≃ₜ State G A :=
  Rescaled.uniformEquiv.toHomeomorph

lemma dist_zoom (x y : State (G.zoom c) A) :
    dist x y = c.val * dist (unzoom x) (unzoom y) := rfl

lemma unzoom_zero (G : Geo K) (c : PosReal) (A) :
    unzoom (0 : State (G.zoom c) A) = 0 := rfl

lemma unzoom_interp (x y : State (G.zoom c) A) (t) :
    unzoom (interp x y t) = interp (unzoom x) (unzoom y) t :=
  Rescaled.val_interp x y t

lemma unzoom_split (x : State (G.zoom c) (A.prod B)) :
    (unzoom (split x).1, unzoom (split x).2) = split (unzoom x) := by
  refine (split_eq_of_min _ _ _ fun a b => (mul_le_mul_iff_right₀ c.prop).mp ?_).symm
  exact splitProj_min x (unzoom.symm a) (unzoom.symm b)

lemma unzoom_fst (x : State (G.zoom c) (A.prod B)) :
    unzoom (split x).1 = (split (unzoom x)).1 := congrArg Prod.fst (unzoom_split x)
lemma unzoom_snd (x : State (G.zoom c) (A.prod B)) :
    unzoom (split x).2 = (split (unzoom x)).2 := congrArg Prod.snd (unzoom_split x)

lemma unzoom_push (e : Gate A B) (x : State (G.zoom c) A) :
    unzoom (push e x) = push e (unzoom x) := rfl
lemma unzoom_tens (x : State (G.zoom c) A) (y : State (G.zoom c) B) :
    unzoom (x ⊗ₑ y) = unzoom x ⊗ₑ unzoom y := rfl

lemma Split.zoom (h : Split G) (c : PosReal) : Split (G.zoom c) where
  grouped x y := by
    ext <;> apply unzoom.injective <;>
      simp only [unzoom_fst,unzoom_snd,unzoom_push,unzoom_tens,Split.grouped]

lemma Control.zoom (h : Control G) (c : PosReal) : Control (G.zoom c) where
  bound B _ f x t e := by
    simp only [disp,displacement,dist_zoom]
    rw [mul_left_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (Control.bound B f (unzoom x) t e) c.prop.le

end OAI.NumberTheory.Langlands.EN

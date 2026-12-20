module
public import OAI.NumberTheory.BSD.C02.Slot
public import OAI.NumberTheory.RankCircuits.Bose.Device

/-!
# Silk: a finite placed scored device

Essentially `OAI.NumberTheory.RankCircuits.Bose.Device`, with the finite nonempty slot
explicit, on which it is convenient to move, contract etc.
Used for local rays, especially in the repetition construction, at
the interface between synthetic observations and sparse formats.
All operations e.g. `pi` compute on the nose, also after passing to
`device` which only forgets finiteness and nonemptiness.

Based closely on the first definitions of `OAI.NumberTheory.RankCircuits/Bose/Device.lean`.
-/

set_option autoImplicit false

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02
open Transcendence.Tensor RankCircuits.Bose

/-- A finite device with signals in `A`, placed in `S`. -/
structure Silk (S A : Type) where
  slot : Slot
  loc : Layout S slot
  w : slot → ℝ
  isScore : loc.IsScore w
  val : slot → A

namespace Silk
variable {S T U A B C : Type} {X : Slot}

abbrev device (D : Silk S A) : Device S A where
  X := D.slot
  loc := D.loc
  w := D.w
  isScore := D.isScore
  val := D.val

abbrev map (D : Silk S A) (f : A → B) : Silk S B :=
  { D with val := fun x => f (D.val x) }

abbrev pure (a : A) : Silk S A where
  slot := 1
  loc := Layout.subsingle S Unit
  w := fun _ => 0
  isScore := .const _ _
  val := fun _ => a

abbrev atom (s : S) (w : X → ℝ) (a : X → A) : Silk S A where
  slot := X
  loc := .atom s X
  w := w
  isScore := Layout.isScore_atom s w
  val := a

abbrev join (D : Silk S A) (E : Silk S B) (f : A → B → C) : Silk S C where
  slot := D.slot * E.slot
  loc := D.loc.prod E.loc
  w := fun p => D.w p.1 + E.w p.2
  isScore := D.isScore.prod E.isScore
  val := fun p => f (D.val p.1) (E.val p.2)

abbrev prod [Mul A] (D E : Silk S A) : Silk S A := D.join E (· * ·)

abbrev pi [CommMonoid A] {I : Type} [Fintype I] [DecidableEq I]
    (D : I → Silk S A) : Silk S A where
  slot := .of (∀ i, (D i).slot)
  loc := .pi fun i => (D i).loc
  w := fun x => ∑ i, (D i).w (x i)
  isScore := .pi fun i => (D i).isScore
  val := fun x => ∏ i, (D i).val (x i)

abbrev bonus (D : Silk S A) (c : ℝ) : Silk S A :=
  { D with
    w := fun x => D.w x + c
    isScore := D.isScore.add (.const _ _) }

abbrev send (D : Silk S A) (f : S → T) : Silk T A :=
  { D with
    loc := D.loc.map f
    isScore := D.isScore.map f }

abbrev scale (D : Silk S A) (r : ℝ) : Silk S A :=
  { D with
    w := fun x => r * D.w x
    isScore := D.isScore.const_mul r }

abbrev dilate [SMul ℝ S] (D : Silk S A) (r : ℝ) : Silk S A :=
  (D.send (r • ·)).scale r

theorem same {L M : Layout S X} {w v : X → ℝ}
    {hw : L.IsScore w} {hv : M.IsScore v}
    {x y : X → A} (h : L = M) (k : w = v) (l : x = y) :
    mk X L w hw x = mk X M v hv y := by subst_vars; rfl

variable {I : Type} [Fintype I] [DecidableEq I]

section send

variable (D : Silk S A) (f : S → T)

theorem send_id : D.send id = D :=
  same (Layout.map_id _) rfl rfl

theorem send_send (g : T → U) : (D.send f).send g = D.send (g ∘ f) :=
  same (Layout.map_comp ..).symm rfl rfl

theorem send_pure (a : A) : (pure a).send f = pure a := by
  refine same ?_ rfl rfl
  ext
  simp

theorem send_atom (s : S) (w : X → ℝ) (a : X → A) :
    (atom s w a).send f = atom (f s) w a :=
  same (Layout.map_atom ..) rfl rfl

theorem send_map (g : A → B) :
    (D.map g).send f = (D.send f).map g := rfl

theorem send_join (E : Silk S B) (g : A → B → C) :
    (D.join E g).send f = (D.send f).join (E.send f) g :=
  same (Layout.map_prod ..) rfl rfl

theorem send_prod [Mul A] (E : Silk S A) :
    (D.prod E).send f = (D.send f).prod (E.send f) := send_join ..

theorem send_pi [CommMonoid A] (E : I → Silk S A) :
    (pi E).send f = pi fun i => (E i).send f :=
  same (Layout.map_pi ..) rfl rfl

theorem send_bonus (c : ℝ) :
    (D.bonus c).send f = (D.send f).bonus c := rfl

theorem send_scale (r : ℝ) :
    (D.scale r).send f = (D.send f).scale r := rfl

end send

section scale

variable (D : Silk S A) (r : ℝ)

theorem scale_one : D.scale 1 = D :=
  same rfl (funext fun _ => one_mul _) rfl

theorem scale_scale (s : ℝ) : (D.scale r).scale s = D.scale (s * r) :=
  same rfl (funext fun _ => (mul_assoc ..).symm) rfl

theorem scale_pure (a : A) :
    (pure (S := S) a).scale r = pure a :=
  same rfl (funext fun _ => mul_zero _) rfl

theorem scale_atom (s : S) (w : X → ℝ) (a : X → A) :
    (atom s w a).scale r = atom s (fun x => r * w x) a := rfl

theorem scale_map (g : A → B) :
    (D.map g).scale r = (D.scale r).map g := rfl

theorem scale_join (E : Silk S B) (g : A → B → C) :
    (D.join E g).scale r = (D.scale r).join (E.scale r) g :=
  same rfl (funext fun _ => mul_add ..) rfl

theorem scale_prod [Mul A] (E : Silk S A) :
    (D.prod E).scale r = (D.scale r).prod (E.scale r) := scale_join ..

theorem scale_pi [CommMonoid A] (E : I → Silk S A) :
    (pi E).scale r = pi fun i => (E i).scale r :=
  same rfl (funext fun _ => Finset.mul_sum ..) rfl

theorem scale_bonus (c : ℝ) :
    (D.bonus c).scale r = (D.scale r).bonus (r*c) :=
  same rfl (funext fun _ => mul_add ..) rfl

end scale

section dilate

variable [MulAction ℝ S] (D : Silk S A) (r : ℝ)

theorem dilate_one : D.dilate 1 = D := by
  unfold dilate
  rw [scale_one, show ((1 : ℝ) • · : S → S) = id from funext fun _ => one_smul .., send_id]

theorem dilate_dilate (s : ℝ) : (D.dilate r).dilate s = D.dilate (s * r) := by
  unfold dilate
  rw [send_scale, scale_scale, send_send,
    show ((s*r) • · : S → S) = _ from funext fun _ => mul_smul ..]
  rfl

theorem dilate_pure (a : A) :
    (pure (S := S) a).dilate r = pure a := by
  unfold dilate
  rw [send_pure, scale_pure]

theorem dilate_atom (s : S) (w : X → ℝ) (a : X → A) :
    (atom s w a).dilate r = atom (r • s) (fun x => r * w x) a := by
  unfold dilate
  rw [send_atom, scale_atom]

theorem dilate_map (g : A → B) :
    (D.map g).dilate r = (D.dilate r).map g := rfl

theorem dilate_join (E : Silk S B) (g : A → B → C) :
    (D.join E g).dilate r = (D.dilate r).join (E.dilate r) g := by
  unfold dilate
  rw [send_join, scale_join]

theorem dilate_prod [Mul A] (E : Silk S A) :
    (D.prod E).dilate r = (D.dilate r).prod (E.dilate r) := dilate_join ..

theorem dilate_pi [CommMonoid A] (E : I → Silk S A) :
    (pi E).dilate r = pi fun i => (E i).dilate r := by
  unfold dilate
  rw [send_pi, scale_pi]

theorem dilate_bonus (c : ℝ) :
    (D.bonus c).dilate r = (D.dilate r).bonus (r*c) := by
  unfold dilate
  rw [send_bonus, scale_bonus]

end dilate
end Silk
end OAI.NumberTheory.BSD.C02

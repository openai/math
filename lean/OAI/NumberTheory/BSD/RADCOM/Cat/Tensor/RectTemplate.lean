module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-!
# Local builder for tensor rectangles

`t : C.RectTemplate`: supply a product on cuts bounded in each host, with
typed laws. We extend bilinearly for arbitrary cuts. `t.rectangle` is
the resulting `C.Rectangle`, with `t.mul_eq` for agreement on typed inputs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

structure RectTemplate (C : Sheet) [C.Tensor] where
  op : C.Ob → C.Ob → C.Cut → C.Cut → C.Cut
  unit {X : C.Ob} {U : C.Cut} : U ≤ X.full → op X 1 U (1 : C.Ob).full = U
  assoc {X Y Z : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ Y.full → W ≤ Z.full →
    op (X*Y) Z (op X Y U V) W = op X (Y*Z) U (op Y Z V W)
  full (X Y) : op X Y X.full Y.full = (X*Y).full
  sup {X Y : C.Ob} {U V W : C.Cut} :
    U ≤ X.full → V ≤ X.full → W ≤ Y.full →
    op X Y (U ⊔ V) W = op X Y U W ⊔ op X Y V W
  map {f g : C.Arr} {U V : C.Cut} :
    U ≤ f.src.full → V ≤ g.src.full →
    (f*g).map (op f.src g.src U V) = op f.tgt g.tgt (f.map U) (g.map V)
  swap {X Y : C.Ob} {U V : C.Cut} :
    U ≤ X.full → V ≤ Y.full → (X.swap Y).map (op X Y U V) = op Y X V U

namespace RectTemplate
open Ob Arr Cut

variable {C : Sheet} [C.Tensor]
  (t : C.RectTemplate)
  {X Y : C.Ob} {U V W : C.Cut}

theorem le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    t.op X Y U V ≤ (X*Y).full := by
  rw [← t.swap hv hu, ← tgt_swap Y X]
  exact map_le_full ..

theorem unit_left (hu : U ≤ X.full) : t.op 1 X (1 : C.Ob).full U = U := by
  rw [← t.swap hu le_rfl, t.unit hu, swap_one_right, map_id, inf_of_le_left hu]

theorem bot_left (X : C.Ob) (hv : V ≤ Y.full) : t.op X Y ⊥ V = ⊥ := by
  have h := t.map (f := X.zero X) (g := Y.id) bot_le hv
  rw [zero_mul_arr, map_zero_arr, map_zero_arr, map_id, inf_of_le_left hv] at h
  exact h.symm

theorem bot_right (hu : U ≤ X.full) (Y : C.Ob) : t.op X Y U ⊥ = ⊥ := by
  rw [← t.swap bot_le hu, t.bot_left _ hu, map_bot]

theorem sup_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    t.op X Y U (V ⊔ W) = t.op X Y U V ⊔ t.op X Y U W := by
  rw [← t.swap (sup_le hv hw) hu, t.sup hv hw hu, map_sup, t.swap hv hu, t.swap hw hu]

def product (U V : C.Cut) : C.Cut :=
  extend (fun X P => extend (fun Y Q => t.op X Y P Q) V) U

private theorem extend_bot_left (V : C.Cut) (X : C.Ob) :
    extend (fun Y Q => t.op X Y ⊥ Q) V = ⊥ := by
  apply bot_unique
  exact Finset.sup_le fun Y _ => (t.bot_left X (Y := Y) inf_le_right).le

theorem product_le :
    t.product U V ≤ W ↔
    ∀ X Y, t.op X Y (U ⊓ X.full) (V ⊓ Y.full) ≤ W := by
  rw [product, extend_le _ (t.extend_bot_left V)]
  apply forall_congr'
  intro X
  exact extend_le _ (t.bot_right inf_le_right)

theorem product_single (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    t.product U V = t.op X Y U V := by
  rw [product, extend_single _ (t.extend_bot_left V) hu]
  exact extend_single _ (t.bot_right hu) hv

theorem bot_product (V : C.Cut) : t.product ⊥ V = ⊥ := extend_bot _

theorem product_bot (U : C.Cut) : t.product U ⊥ = ⊥ := by
  apply bot_unique
  rw [product_le]
  intro X Y
  rw [bot_inf_eq, t.bot_right inf_le_right]

theorem sup_product (U V W : C.Cut) :
    t.product (U ⊔ V) W = t.product U W ⊔ t.product V W := by
  apply eq_of_forall_ge_iff
  intro T
  rw [sup_le_iff, product_le, product_le, product_le, ← forall_and]
  apply forall_congr'
  intro X
  rw [← forall_and]
  apply forall_congr'
  intro Y
  rw [sup_inf_full_distrib, t.sup inf_le_right inf_le_right inf_le_right, sup_le_iff]

theorem product_sup (U V W : C.Cut) :
    t.product U (V ⊔ W) = t.product U V ⊔ t.product U W := by
  apply eq_of_forall_ge_iff
  intro T
  rw [sup_le_iff, product_le, product_le, product_le, ← forall_and]
  apply forall_congr'
  intro X
  rw [← forall_and]
  apply forall_congr'
  intro Y
  rw [sup_inf_full_distrib, t.sup_right inf_le_right inf_le_right inf_le_right, sup_le_iff]

theorem product_assoc (U V W : C.Cut) :
    t.product (t.product U V) W = t.product U (t.product V W) := by
  induction U using induction_sup with
  | sup _ _ ih₁ ih₂ => rw [sup_product, sup_product, sup_product, ih₁, ih₂]
  | single X U hu =>
    induction V using induction_sup with
    | sup _ _ ih₁ ih₂ =>
      rw [product_sup, sup_product, sup_product, product_sup, ih₁, ih₂]
    | single Y V hv =>
      induction W using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [product_sup, product_sup, product_sup, ih₁, ih₂]
      | single Z W hw =>
        rw [t.product_single hu hv, t.product_single hv hw,
            t.product_single (t.le_full hu hv) hw,
            t.product_single hu (t.le_full hv hw), t.assoc hu hv hw]

@[instance_reducible] def rectangle : C.Rectangle where
  cutMonoid := {
    mul := t.product
    one := (1 : C.Ob).full
    mul_assoc := t.product_assoc
    one_mul := by
      intro U
      change t.product (1 : C.Ob).full U = _
      induction U using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [product_sup, ih₁, ih₂]
      | single _ _ hu => rw [t.product_single le_rfl hu, t.unit_left hu]
    mul_one := by
      intro U
      change t.product U (1 : C.Ob).full = _
      induction U using induction_sup with
      | sup _ _ ih₁ ih₂ => rw [sup_product, ih₁, ih₂]
      | single _ _ hu => rw [t.product_single hu le_rfl, t.unit hu]
  }
  full_one := rfl
  full_mul X Y := by
    change _ = t.product X.full Y.full
    rw [t.product_single le_rfl le_rfl, t.full]
  bot_mul := t.bot_product
  mul_bot := t.product_bot
  sup_mul := t.sup_product
  mul_sup := t.product_sup
  map_mul {f g U V} hu hv := by
    change (f*g).map (t.product U V) = t.product (f.map U) (g.map V)
    rw [t.product_single hu hv, t.product_single (map_le_full ..) (map_le_full ..), t.map hu hv]
  map_swap {X Y U V} hu hv := by
    change (X.swap Y).map (t.product U V) = t.product V U
    rw [t.product_single hu hv, t.product_single hv hu, t.swap hu hv]

theorem mul_eq (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    letI := t.rectangle
    U * V = t.op X Y U V :=
  t.product_single hu hv

end RectTemplate
end OAI.NumberTheory.BSD.RADCOM.Sheet

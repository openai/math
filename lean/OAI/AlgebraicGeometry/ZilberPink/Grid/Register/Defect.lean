module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

class FeeKit (M : World) : Prop extends SmallKit M where
  nonneg {a : ★ Arena} {A : Wire} {B : Wire} (f : Hom A B) (x : A.Register a) (y : B.Register a) : 0 ≤ fee f x y
  zero {a : ★ Arena} {A : Wire} {B : Wire} (x : A.Register a) (y : B.Register a) : fee 0 x y = 0
  comp {a : ★ Arena} {A : Wire} {B : Wire} {C : Wire} (f : Hom A B) (g : Hom B C) (x : A.Register a) (y : B.Register a) (z : C.Register a) :
    fee (g.comp f) x z ≤ fee g y z + fee f x y
  add {a : ★ Arena} {A : Wire} {B : Wire} (f g : Hom A B) (x : A.Register a) (y : B.Register a) :
    fee (f + g) x y ≤ fee f x y + fee g x y + fee (.id A) x x
  fee_id {a : ★ Arena} {A : Wire} (x y : A.Register a) : fee (.id A) x y = D x y
  D_sub {a : ★ Arena} {A : Wire} (t : Temp) (x y : A.Register a) : D x y - D y x = temp t x - temp t y
  cold_caps (a : ★ Arena) (t : Temp) (A : Wire) : (cold a t A).Caps t
  cold_temp (a : ★ Arena) (t : Temp) (A : Wire) : temp t (cold a t A) = 0
  cold_fee {a : ★ Arena} {A : Wire} {B : Wire} {t : Temp} (f : Hom A B) (y : B.Register a) :
    y.Caps t → fee f (cold a t A) y = 0
  hot_caps (a : ★ Arena) (t : Temp) (A : Wire) : (hot a t A).Caps t
  hot_temp (a : ★ Arena) (t : Temp) (A : Wire) : temp t (hot a t A) = t.width * A.cost
  hot_fee {a : ★ Arena} {A : Wire} {B : Wire} {t : Temp} (f : Hom A B) (x : A.Register a) :
    x.Caps t → fee f x (hot a t B) = 0

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Arena DigitWindows.PairedData in
theorem FeeKit.event : ∀ᵂ M, FeeKit M := by
  eventually M =>
  refine' { toSmallKit := ‡SmallKit.event, .. }
  all_goals transfer

  · intros; exact defect_nonneg ..
  · intros; rw [tr_zero]; exact defect_zero ..
  · intro a A B C f g x y z
    rw [tr_comp]
    exact defect_comp (B.tr C g) (A.tr B f) z y x
  · intro a A B f g x y
    rw [tr_add,tr_id]
    exact defect_add (A.tr B f) (A.tr B g) y x x
  · intros; rw [tr_id]; rfl
  · intros; rw [Arena.D_sub]; ring
  · exact fun a t _ => caps_anchor a le_rfl t.le
  · intros; rw [length_anchor,sub_self]
  · intros _ _ _ _ _ _ h
    exact defect_eq_zero_of_caps _ h.lower (upper_anchor _ _)
  · exact fun a t _ => caps_anchor a t.le le_rfl
  · intros; rw [length_anchor,Therm.width,width_eq,sub_mul]
  · intros _ _ _ _ _ _ h
    exact defect_eq_zero_of_caps _ (lower_anchor _ _) h.upper

lemma tiny_div_of_le [M : World] [Arith M] {x y ρ : ★ ℝ}
    (h : 0 ≤ x) (l : x ≤ y) (p : Tiny (y/ρ)) : Tiny (x/ρ) :=
  p.abs.of_abs_le (by
                       rw [abs_div,abs_div,abs_of_nonneg h,abs_of_nonneg (h.trans l)]
                       exact div_le_div_of_nonneg_right l (abs_nonneg _))

variable [M : World] [Arith M] [FeeKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire} {x : A.Register a} {y : B.Register a}

namespace Free
variable {f g : Hom A B}

lemma of_le {d : ★ ℝ} (h : fee f x y ≤ d) (k : Tiny (d/ρ)) : Free ρ f x y :=
  tiny_div_of_le (FeeKit.nonneg ..) h k

lemma of_eq_zero (h : fee f x y = 0) : Free ρ f x y := of_le h.le (by simp)

lemma zero (x : A.Register a) (y : B.Register a) : Free ρ 0 x y := of_eq_zero (FeeKit.zero ..)

lemma comp {z : C.Register a} {g : Hom B C} (k : Free ρ g y z) (h : Free ρ f x y) :
    Free ρ (g.comp f) x z :=
  of_le (FeeKit.comp _ _ _ y _) (by rw [add_div]; exact Tiny.add k h)

lemma add (h : Free ρ f x y) (k : Free ρ g x y) (d : Free ρ (.id _) x x) :
    Free ρ (f + g) x y :=
  of_le (FeeKit.add ..) (by rw [add_div,add_div]; exact Tiny.add (Tiny.add h k) d)

end Free

lemma free_cold (h : y.Caps t) (f : Hom A B) : Free ρ f (cold a t A) y :=
  .of_eq_zero (FeeKit.cold_fee _ _ h)

lemma free_hot (h : x.Caps t) (f : Hom A B) : Free ρ f x (hot a t B) :=
  .of_eq_zero (FeeKit.hot_fee _ _ h)

lemma live_cold (A : Wire) : Live ρ t (cold a t A) :=
  let h := FeeKit.cold_caps a t A
  ⟨h,free_cold h _,free_cold h _⟩

lemma live_hot (A : Wire) : Live ρ t (hot a t A) :=
  let h := FeeKit.hot_caps a t A
  ⟨h,free_hot h _,free_hot h _⟩

namespace RegisterModel

open ValuedLattice

lemma rep_cold (b : RegisterModel ρ a t) (A : Wire) : b.Rep (cold a t A) ⊥ := by
  have h := b.rep_obj (live_cold A)
  obtain ⟨y,k⟩ := exists_rep (⊥ : b.Obj A)
  exact ⟨h.live,le_bot_iff.mp ((arr_id ..).mp ((h.arr k _).mpr (free_cold k.caps _)))⟩

lemma rep_hot (b : RegisterModel ρ a t) (A : Wire) : b.Rep (hot a t A) ⊤ := by
  have h := b.rep_obj (live_hot A)
  obtain ⟨y,k⟩ := exists_rep (⊤ : b.Obj A)
  exact ⟨h.live,top_le_iff.mp ((arr_id ..).mp ((k.arr h _).mpr (free_hot k.caps _)))⟩

end RegisterModel

end OAI.AlgebraicGeometry.ZilberPink.Grid

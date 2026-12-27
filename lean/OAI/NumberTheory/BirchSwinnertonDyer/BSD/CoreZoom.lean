module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Region
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.ULCAT
import Mathlib.Tactic.FieldSimp

/-!
# Constant rescaling

Use `X.zoom r`, always defined, with identity factor for nonpositive r.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.CAT.Zoom
open H2

variable {X : Type*} {r : ℝ}

theorem factor_of_pos (h : 0 < r) : factor r = r := _root_.ite_eq_left h

@[ext] theorem ext {x y : Zoom r X} (h : x.val = y.val) : x = y := congrArg Zoom.mk h

instance [Zero X] : Zero (Zoom r X) := ⟨⟨0⟩⟩

@[simp] theorem val_zero [Zero X] : (0 : Zoom r X).val = 0 := rfl

instance [MetricSpace X] [CAT0 X] [Zero X] [IsCone X] : IsCone (Zoom r X) where
  exists_dilations := by
    refine ⟨fun t x => ⟨scale t x.1⟩, ?_⟩
    constructor
    · exact fun x => ext (scale_zero x.1)
    · exact fun x => ext (scale_one x.1)
    · intro x s t hs ht
      rw [dist_def, dist_def]
      simp [ray_scale x.1 hs ht, mul_left_comm]
    · intro t ht x y
      rw [dist_def, dist_def]
      simp [dist_scale_scale ht, mul_left_comm]

variable [Lattice X]

instance : Lattice (Zoom r X) := by
  letI : Max (Zoom r X) := ⟨fun x y => ⟨x.1 ⊔ y.1⟩⟩
  letI : Min (Zoom r X) := ⟨fun x y => ⟨x.1 ⊓ y.1⟩⟩
  letI : LE (Zoom r X) := ⟨fun x y => x.1 ≤ y.1⟩
  letI : LT (Zoom r X) := ⟨fun x y => x.1 < y.1⟩
  exact Function.Injective.lattice val (fun _ _ => ext) Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem val_sup (x y : Zoom r X) : (x ⊔ y).1 = x.1 ⊔ y.1 := rfl
@[simp] theorem val_inf (x y : Zoom r X) : (x ⊓ y).1 = x.1 ⊓ y.1 := rfl

variable [Shifted X]

instance : Shifted (Zoom r X) where
  mass := mass X
  vol x := factor r * vol x.1
  shift t x := ⟨shift (t / factor r) x.1⟩
  mass_nonneg := mass_nonneg
  vol_mono _ _ h := mul_le_mul_of_nonneg_left (vol_mono h) (factor_pos _).le
  vol_modular x y := by rw [val_inf, val_sup, ←mul_add, vol_modular, mul_add]
  shift_zero x := ext (by simp)
  shift_shift s t x := ext (by simp [add_div])
  vol_shift t x := by simp [mul_add, ←mul_assoc, mul_div_cancel₀ _ (factor_pos r).ne']
  shift_mono {s t x y} h k := shift_mono (x:=x.1) (y:=y.1)
    (div_le_div_of_nonneg_right h (factor_pos r).le) k

@[simp] theorem val_shift (t) (x : Zoom r X) :
    (shift t x).1 = shift (t / factor r) x.1 := rfl

theorem vol_def (x : Zoom r X) : vol x = factor r * vol x.1 := rfl

instance [Zero X] [Based X] : Based (Zoom r X) where
  vol_zero := by simp [vol_def]

instance [MetricSpace X] [Loose X] : Loose (Zoom r X) where
  dist_sq_sort x y z w := by
    simp only [dist_def, mul_pow, val_sup, val_inf, ←mul_add]
    exact mul_le_mul_of_nonneg_left (dist_sq_sort ..) (sq_nonneg _)
  dist_sq_shift t x y := by
    rw [dist_def, dist_def, val_shift, mul_pow, dist_sq_shift, vol_def, vol_def]
    change _ = _ + _ * mass X
    have := factor_pos r
    field_simp

end BSD.CAT.Zoom

open CategoryTheory MonoidalCategory
namespace BSD.H2
open CAT Zoom

variable {G : Rig} {A B C : G}

namespace Raw

def zoom (X : Raw G) (r : ℝ) : Raw G where
  pt A := Zoom r (X.pt A)
  act e x := ⟨e ◃ x.1⟩
  ten x y := ⟨x.1 ⊗ₛ y.1⟩
  blk s x y := ⟨s⟬x.1, y.1⟭⟩
  proj s z := ⟨prj s z.1⟩
  restr s z := ⟨rst s z.1⟩
  act_refl x := Zoom.ext (X.act_refl x.1)
  act_trans e f x := Zoom.ext (X.act_trans e f x.1)
  dist_act e x y := congrArg (Zoom.factor r * ·) (X.dist_act e x.1 y.1)
  dist_ten_left x y z := congrArg (Zoom.factor r * ·) (X.dist_ten_left x.1 y.1 z.1)
  dist_ten_right x y z := congrArg (Zoom.factor r * ·) (X.dist_ten_right x.1 y.1 z.1)
  act_tensor e f x y := Zoom.ext (X.act_tensor e f x.1 y.1)
  act_assoc x y z := Zoom.ext (X.act_assoc x.1 y.1 z.1)
  act_braid x y := Zoom.ext (X.act_braid x.1 y.1)
  mass_eq A := X.mass_eq A
  act_zero e := Zoom.ext (X.act_zero e)
  act_sup e x y := Zoom.ext (X.act_sup e x.1 y.1)
  act_shift e t x := Zoom.ext (X.act_shift e (_ / Zoom.factor r) x.1)
  ten_zero_zero A B := Zoom.ext (X.ten_zero_zero A B)
  sup_ten x y z := Zoom.ext (X.sup_ten x.1 y.1 z.1)
  inf_ten x y z := Zoom.ext (X.inf_ten x.1 y.1 z.1)
  shift_ten t x y := Zoom.ext (X.shift_ten (_ / Zoom.factor r) x.1 y.1)
  blk_zero s := Zoom.ext (X.blk_zero s)
  blk_sup s x y z w := Zoom.ext (X.blk_sup s x.1 y.1 z.1 w.1)
  blk_inf s x y z w := Zoom.ext (X.blk_inf s x.1 y.1 z.1 w.1)
  blk_shift s t x y := Zoom.ext (X.blk_shift s (_ / Zoom.factor r) x.1 y.1)
  dist_blk_sq s x y z w := by
    rw [dist_def, dist_def, dist_def]
    change (Zoom.factor r * dist s⟬x.1, y.1⟭ s⟬z.1, w.1⟭) ^ 2 = _
    rw [mul_pow, dist_blk_sq]
    ring
  blk_swap s x y := Zoom.ext (X.blk_swap s x.1 y.1)
  blk_assoc s l r x y z := Zoom.ext (X.blk_assoc s l r x.1 y.1 z.1)
  act_mapIso_blk s t e f x y := Zoom.ext (X.act_mapIso_blk s t e f x.1 y.1)
  blk_ten s x y z := Zoom.ext (X.blk_ten s x.1 y.1 z.1)
  shear_id s x y h := Zoom.ext (X.shear_id s (x:=x.1) (y:=y.1) h)
  le_upper s z := X.le_upper s z.1
  upper_le s z x := X.upper_le s z.1 x.1
  lower_le s z := X.lower_le s z.1
  le_lower s z y := X.le_lower s z.1 y.1

variable (X : Raw G) {r c : ℝ}

/-- Embedding that rescales all distances. -/
def zoomEmb (h : factor r = c) : X.Embedding (X.zoom r) (𝟭 G) c where
  pos := h ▸ factor_pos r
  map x := ⟨x⟩
  dist_map x y := congrArg (· * dist x y) h
  map_zero _ := rfl
  map_sup _ _ := rfl
  map_inf _ _ := rfl
  map_shift t x := by
    apply Zoom.ext
    change shift t x = shift (_ / factor r) x
    rw [←h, mul_div_cancel_left₀ _ (factor_pos _).ne']
  map_act _ _ := rfl
  map_ten _ _ := ((X.zoom r).act_refl _).symm
  map_blk _ _ _ := rfl

/-- The inverse embedding. -/
def valEmb (h : factor r = c) : (X.zoom r).Embedding X (𝟭 G) c⁻¹ where
  pos := inv_pos.mpr (h ▸ factor_pos r)
  map x := x.1
  dist_map := by
    intro A x y
    change dist x.1 y.1 = c⁻¹ * (factor r * _)
    rw [←h, inv_mul_cancel_left₀ (factor_pos r).ne']
  map_zero _ := rfl
  map_sup _ _ := rfl
  map_inf _ _ := rfl
  map_shift t x := by rw [←h, ←div_eq_inv_mul]; rfl
  map_act _ _ := rfl
  map_ten _ _ := (X.act_refl _).symm
  map_blk _ _ _ := rfl

instance [X.Geo] : (X.zoom r).Geo where
  complete A := inferInstanceAs (CompleteSpace (Zoom r (X.pt A)))
  cat A := inferInstanceAs (CAT0 (Zoom r (X.pt A)))

instance [X.Geo] [X.Conical] : (X.zoom r).Conical where
  cone A := inferInstanceAs (IsCone (Zoom r (X.pt A)))

instance [X.AllTight] : (X.zoom r).AllTight := (X.valEmb rfl).allTight

instance [X.Factor] : (X.zoom r).Factor := (X.valEmb rfl).factor

namespace zoom
variable {X}

@[simp] theorem val_zero (X : Raw G) (r : ℝ) (A : G) : (0 : (X.zoom r).pt A).1 = 0 := rfl

@[simp] theorem val_sup (x y : (X.zoom r).pt A) : (x ⊔ y).1 = x.1 ⊔ y.1 := rfl

@[simp] theorem val_inf (x y : (X.zoom r).pt A) : (x ⊓ y).1 = x.1 ⊓ y.1 := rfl

@[simp] theorem val_shift (t) (x : (X.zoom r).pt A) :
    (shift t x).1 = shift (t / factor r) x.1 := rfl

@[simp] theorem val_act (e : A ≅ B) (x : (X.zoom r).pt A) : (e ◃ x).1 = e ◃ x.1 := rfl

@[simp] theorem val_ten (x : (X.zoom r).pt A) (y : (X.zoom r).pt B) :
    (x ⊗ₛ y).1 = x.1 ⊗ₛ y.1 := rfl

@[simp] theorem val_blk (s : SumFrame A B C) (x : (X.zoom r).pt A) (y : (X.zoom r).pt B) :
    (s⟬x, y⟭).1 = s⟬x.1, y.1⟭ := rfl

@[simp] theorem val_proj (s : SumFrame A B C) (z : (X.zoom r).pt C) :
    (prj s z).1 = prj s z.1 := rfl

@[simp] theorem val_restr (s : SumFrame A B C) (z : (X.zoom r).pt C) :
    (rst s z).1 = rst s z.1 := rfl

theorem vol_def (x : (X.zoom r).pt A) : vol x = factor r * vol x.1 := rfl

theorem dist_def (x y : (X.zoom r).pt A) : dist x y = factor r * dist x.1 y.1 := rfl

theorem near_val (x y : (X.zoom r).pt A) : Near x.1 y.1 ↔ Near x y :=
  (X.valEmb rfl).near_map ..

section
variable [X.Geo]

@[simp] theorem val_mix (t) (x y : (X.zoom r).pt A) : (mix t x y).1 = mix t x.1 y.1 :=
  (X.valEmb rfl).map_mix ..

@[simp] theorem val_mid (x y : (X.zoom r).pt A) : (mid x y).1 = mid x.1 y.1 :=
  (X.valEmb rfl).map_mid ..

variable [X.Conical]

@[simp] theorem val_scale (t) (x : (X.zoom r).pt A) : (scale t x).1 = scale t x.1 :=
  (X.valEmb rfl).map_scale ..

@[simp] theorem val_plus (x y : (X.zoom r).pt A) : (plus x y).1 = plus x.1 y.1 :=
  (X.valEmb rfl).map_plus ..
end

end zoom
end Raw

namespace System

variable {P : Places} (S : System P G) {r c : ℝ}

abbrev zoom (r : ℝ) : System P G where
  gen := S.gen.zoom r
  loc v := (S.loc v).zoom r
  R v _ x := ⟨S.R v x.1⟩
  dist_R v _ x y := mul_le_mul_of_nonneg_left (S.dist_R v x.1 y.1) (factor_pos r).le
  norm_R v _ x := congrArg (factor r * ·) (S.norm_R v x.1)
  R_shift v _ t x := Zoom.ext (S.R_shift v (t / factor r) x.1)
  R_act v _ _ e x := Zoom.ext (S.R_act v e x.1)
  R_ten v _ _ x y := Zoom.ext (S.R_ten v x.1 y.1)
  R_blk v _ _ _ s x y := Zoom.ext (S.R_blk v s x.1 y.1)

@[simp] theorem val_R (v : P) (x : (S.zoom r).gen.pt A) :
    ((S.zoom r).R v x).1 = S.R v x.1 := rfl

abbrev zoomEmb (h : factor r = c) : S.Embedding (S.zoom r) c where
  F := 𝟭 _
  cnt_obj _ := rfl
  gen := S.gen.zoomEmb h
  loc v := (S.loc v).zoomEmb h
  map_R _ _ _ := rfl

abbrev valEmb (h : factor r = c) : (S.zoom r).Embedding S c⁻¹ where
  F := 𝟭 _
  cnt_obj _ := rfl
  gen := S.gen.valEmb h
  loc v := (S.loc v).valEmb h
  map_R _ _ _ := rfl

end System
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer

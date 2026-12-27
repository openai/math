module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Bouquet.Bloom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Nest.Sort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.IsExpense.Subadd

/-!
# Arithmetic of entropy spaces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory

open _root_.Filter Filter Topology Set

variable {P : Places} {G : Rig} {σ : Scale} {A C : Label σ}
  {B : Anchored P G σ} (Q : Bouquet B) {j : Option P}

namespace Bouquet
open Nest Bath

abbrev Core (A : Label σ) := (Q.nest none).Bath A
abbrev Local (v : P) (A : Label σ) := (Q.nest (some v)).Bath A

/-- Inclusion. -/
def view (x : (Q.nest j).Bath A) := Q.reveal x.val

@[simp] theorem view_dist (x y : (Q.nest j).Bath A) :
    dist (Q.view x) (Q.view y) = dist x y := rfl

theorem isometry : Isometry (Q.view (A := A) (j := j)) :=
  Isometry.of_dist_eq Q.view_dist

@[fun_prop] theorem continuous_view : Continuous (Q.view (A := A) (j := j)) :=
  Q.isometry.continuous

@[simp] theorem view_zero : Q.view (0 : (Q.nest j).Bath A) = 0 := rfl

theorem view_plus (x y : Q.Core A) : Q.view (plus x y) = plus (Q.view x) (Q.view y) := by
  simp [view,plus,mid]

@[simp] theorem pair_view (x y : (Q.nest j).Bath A) :
    pair (Q.view x) (Q.view y) = pair x y := rfl

def height (x : Q.Core A) : WithTop ℝ := B.h (Q.view x)

@[simp] theorem height_zero : Q.height (0 : Q.Core A) = 0 := B.h_zero _

@[simp] theorem view_scale (t) (x : Q.Core A) :
    Q.view (CAT.scale t x) = CAT.scale t (Q.view x) := by simp [view]

@[simp] theorem view_shift (t) (x : (Q.nest j).Bath A) :
    Q.view (shift t x) = (B.spin j A).shift t (Q.view x) := rfl

@[simp] theorem norm_view (x : (Q.nest j).Bath A) : dist 0 (Q.view x) = dist 0 x := rfl

private theorem height_shift_le (t) (x : Q.Core A) :
    Q.height (shift t x) ≤ Q.height x := by
  rw [height, view_shift, ← B.plus_c]
  refine (B.h_plus ..).trans ?_
  rw [B.h_c trivial, add_zero]; exact le_rfl

@[simp] theorem height_shift (t) (x : Q.Core A) : Q.height (shift t x) = Q.height x :=
  le_antisymm (Q.height_shift_le ..) (by simpa using Q.height_shift_le (-t) (shift t x))

@[simp] theorem height_pairUp (x : Q.Core A) (y : Q.Core C) :
    Q.height (pairUp x y) = Q.height x + Q.height y :=
  B.h_label_ten B.toHSystem (Q.view x) (Q.view y)

@[simp] theorem height_turn {e : A ≅ C} (h : (Q.nest none).Gate e) (x : Q.Core A) :
    Q.height (turn h x) = Q.height x :=
  B.h_label_act B.toHSystem e (Q.view x)

theorem lsc_height (A) : LowerSemicontinuous (Q.height (A := A)) :=
  (B.lsc_h _).comp Q.continuous_view

/-- Specialization. -/
def sun (A : Label σ) (v : P) : Solar (Q.Core A) (Q.Local v A) where
  toFun x := ⟨Q.reduce v x.val, MapsTo.closure (f := Q.reduce v) (fun _ => Q.reduce_emitter v)
    (LipschitzWith.of_dist_le_mul (K := 1)
      (fun x y => by simpa using Q.dist_reduce v x y)).continuous x.closed_mem⟩
  monotone' _ _ e := Q.reduce_emit v e
  shift' t x := Subtype.ext (Q.reduce_move v x.val t)
  norm' x := Q.norm_reduce v x.val
  dist_le' x y := Q.dist_reduce v x.val y.val

@[simp] theorem view_sun (v : P) (x : Q.Core A) :
    Q.view (Q.sun A v x) = B.R v (Q.view x) := rfl

theorem J_view (v : P) (x : Q.Core A) (y : Q.Local v A) :
    (B.solar _ v).J (Q.view x) (Q.view y) = (Q.sun A v).J x y := by
  apply le_antisymm
  · refine Solar.J_le _ _ _ (dist 0 y ^ 2 / 2) ?_
    intro t ht
    rw [← view_scale, System.solar_apply, ← view_sun, pair_view]
    exact Solar.pair_le_J _ ht ..
  · refine Solar.le_J _ _ _ 0 ?_
    intro t ht
    rw [← view_scale, System.solar_apply, ← view_sun, pair_view, add_zero]
    exact Solar.J_le_pair _ ht ..

theorem view_pairUp (x : (Q.nest j).Bath A) (y : (Q.nest j).Bath C) :
    Q.view (pairUp x y) = B.ten (Q.view x) (Q.view y) := rfl

theorem view_turn {e : A ≅ C} (h : (Q.nest j).Gate e) (x : (Q.nest j).Bath A) :
    Q.view (turn h x) = B.act e (Q.view x) := rfl

theorem centered_view (x : (Q.nest j).Bath A) : Centered (Q.view x) :=
  Q.centered (Q.reveal_mem _)

theorem sun_pairUp (v : P) (x : Q.Core A) (y : Q.Core C) :
    Q.sun _ v (pairUp x y) = pairUp (Q.sun _ v x) (Q.sun _ v y) := by
  apply Q.isometry.injective
  rw [view_sun, view_pairUp, view_pairUp, view_sun, view_sun, Assignment.R_label_ten]

theorem sun_turn (v : P) {e : A ≅ C} (h : (Q.nest none).Gate e)
    (k : (Q.nest (some v)).Gate e) (x : Q.Core A) :
    Q.sun _ v (turn h x) = turn k (Q.sun _ v x) := by
  apply Q.isometry.injective
  rw [view_sun, view_turn, view_turn, view_sun, Assignment.R_label_act]

theorem J_pairUp (v : P) (x : Q.Core A) (y : Q.Core C)
    (z : Q.Local v A) (w : Q.Local v C) :
    (Q.sun _ v).J (pairUp x y) (pairUp z w) =
      (Q.sun _ v).J x z + (Q.sun _ v).J y w := by
  rw [← J_view, view_pairUp, view_pairUp, Assignment.ten, Assignment.ten,
    System.J_act, System.J_ten, J_view, J_view,
    (centered_iff _).mp (Q.centered_view x), (centered_iff _).mp (Q.centered_view y)]
  ring

variable (S : Finset P) (z : ∀ v, Q.Local v A)

abbrev fuel : Q.Core A → WithTop ℝ :=
  aug P.weight (Q.sun _) Q.height S z

theorem aug_view (x : Q.Core A) :
    aug P.weight (B.solar _) B.h S (fun v => Q.view (z v)) (Q.view x) =
      Q.fuel S z x := by
  simp only [fuel,aug,Jsum,J_view,height]

theorem lsc_fuel : LowerSemicontinuous (Q.fuel S z) := by
  have h := ((B.isAR _).isExpense_aug S (fun v => Q.view (z v))).lsc.comp (Q.continuous_view (A := A) (j := none))
  simpa only [Function.comp_def, aug_view] using h

theorem fuel_plus (x y : Q.Core A) :
    Q.fuel S z (plus x y) ≤ Q.fuel S z x + Q.fuel S z y := by
  rw [← aug_view, ← aug_view, ← aug_view, view_plus]
  exact ((B.isAR _).isExpense_aug ..).subadd ..

@[simp] theorem fuel_anchor (t) :
    Q.fuel S z (shift t 0) = ↑(-(t * ∑ v ∈ S, P.weight v * vol (z v)) : ℝ) := by
  simp only [fuel, aug, Jsum_shift_left, height_shift, height_zero, Jsum_zero_left, zero_add]

@[simp] theorem fuel_zero : Q.fuel S z 0 = 0 := by
  simpa using Q.fuel_anchor S z 0

variable (w : ∀ v, Q.Local v C)

theorem fuel_pairUp (x : Q.Core A) (y : Q.Core C) :
    Q.fuel S (fun v => pairUp (z v) (w v)) (pairUp x y) =
      Q.fuel S z x + Q.fuel S w y := by
  simp only [fuel, aug, Jsum, J_pairUp, height_pairUp, mul_add, Finset.sum_add_distrib,
    neg_add, WithTop.coe_add]
  exact add_add_add_comm ..

/-- Heat then cool, written as adding axis directions in the cone. -/
private def flash (t : ℝ) (x : Q.Core (A ⊗ C)) : Q.Core (A ⊗ C) :=
  plus (plus x (pairUp (shift t 0) 0)) (pairUp (shift (-t) 0) 0)

private theorem fuel_flash (t : ℝ) (x : Q.Core (A ⊗ C)) :
    Q.fuel S (fun v => pairUp (z v) (w v)) (Q.flash t x) ≤
      Q.fuel S (fun v => pairUp (z v) (w v)) x := by
  refine (Q.fuel_plus ..).trans ((add_le_add (Q.fuel_plus ..) le_rfl).trans ?_)
  simp only [add_assoc, fuel_pairUp, fuel_anchor, fuel_zero, add_zero, ← WithTop.coe_add,
    neg_mul, neg_neg, neg_add_cancel, WithTop.coe_zero, le_refl]

private theorem val_plus (x y : Q.Core A) :
    (plus x y).val = plus x.val y.val := by simp [plus,mid]

private theorem val_flash {t} (ht : 0 ≤ t) (x : Q.Core (A ⊗ C)) :
    (Q.flash t x).val = (Q.nest none).bake t x.val := by
  have e (D : Direction ((Q.nest none).pt (A ⊗ C))) (p) :
      plus p (D.flow 0 t) = D.flow p t := by
    rw [D.flow_eq_plus, plus_zero_left, D.flow_eq_plus]
  rw [flash, val_plus, val_plus, val_pairUp, val_pairUp, val_anchor, val_anchor,
    val_zero, ← (Q.nest none).hot_origin A C ht, ← (Q.nest none).cold_origin A C ht, e, e]
  rfl

private theorem flash_limit (x : Q.Core (A ⊗ C)) :
    Tendsto (fun t => Q.flash t x) atTop (𝓝 (pairUp (fstGrade x) (sndGrade x))) := by
  have h : Isometry (Bath.val : Q.Core (A ⊗ C) → _) := fun _ _ => rfl
  apply h.isEmbedding.tendsto_nhds_iff.mpr
  exact (Bath.grade x).tendsto.congr'
    ((eventually_ge_atTop 0).mono (fun t ht => (Q.val_flash ht x).symm))

/-- Augmented costs decrease under grading. -/
theorem fuel_grade (x : Q.Core (A ⊗ C)) :
    Q.fuel S z (fstGrade x) + Q.fuel S w (sndGrade x) ≤
      Q.fuel S (fun v => pairUp (z v) (w v)) x := by
  rw [← fuel_pairUp]
  exact ((Q.lsc_fuel S _).isClosed_preimage _).mem_of_tendsto (Q.flash_limit x)
    (.of_forall fun _ => Q.fuel_flash ..)

private theorem fuel_fix (e : A ≅ A) (h : (Q.nest none).Gate e)
    (k : ∀ v, e ◃ (z v).val = (z v).val) (x : Q.Core A) :
    Q.fuel S z (turn h x) = Q.fuel S z x := by
  have hk : (fun v => B.F.mapIso e ◃ Q.view (z v)) = fun v => Q.view (z v) :=
    funext fun v => congrArg Q.reveal (k v)
  have eq := B.aug_act S (B.F.mapIso e) (fun v => Q.view (z v)) (Q.view x)
  rw [hk] at eq
  rw [← aug_view, ← aug_view]
  exact eq

theorem fuel_submod (x y : Q.Core A) :
    Q.fuel S z (x ⊓ y) + Q.fuel S z (x ⊔ y) ≤ Q.fuel S z x + Q.fuel S z y := by
  refine (Q.fuel_grade S z z (tumble x y)).trans ?_
  rw [tumble, fuel_fix, fuel_pairUp]
  exact fun v => sumShear_fix _ _ (Bath.self (z v))


theorem ar (A) : IsAR P.weight (Q.sun A) Q.height where
  wt_pos := P.pos
  zero := Q.height_zero
  nonneg x := B.h_nonneg (Q.view x)
  lsc := Q.lsc_height _
  map_scale ht x := by rw [height, view_scale, B.h_scale ht]; rfl
  map_shift := Q.height_shift
  aug_submod := Q.fuel_submod

end Bouquet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

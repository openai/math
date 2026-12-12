module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Intervals
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Real

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

@[implicit_reducible] def digitCost [M : World] (i : ★ ℤ) : ★ ℝ := i * sLog 2

namespace Band

class LevelKit (M : World) : Prop extends BaseKit M where
  cost_add (i j : ★ ℤ) : digitCost (i+j) = digitCost i + digitCost j
  cost_mono {i j : ★ ℤ} : i ≤ j → digitCost i ≤ digitCost j
  approx (x : ★ ℝ) : ∃ i, 0 ≤ x - digitCost i ∧ x - digitCost i ≤ 2

theorem LevelKit.event : ∀ᵂ M, LevelKit M := by
  eventually M =>
  refine' { toBaseKit := ‡BaseKit.event, .. }
  all_goals transfer
  · intros; rw [Int.cast_add,add_mul]
  · exact fun h => mul_le_mul_of_nonneg_right (Int.cast_le.mpr h)
      (Real.log_nonneg (by norm_num))
  · intro x
    let y := x / Real.log 2
    have t : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have a := (le_div_iff₀ t).mp (Int.floor_le y)
    have b := (div_lt_iff₀ t).mp (Int.lt_floor_add_one y)
    exact ⟨⌊y⌋, sub_nonneg.mpr a, by push_cast; linarith [Real.log_le_sub_one_of_pos (x:=2) (by norm_num)]⟩

end Band

variable [M : World] [Arith M] [Band.LevelKit M]

def level (ρ : ★ ℝ) : ★ ℤ →+ ★ ℝ where
  toFun i := zoom ρ (digitCost i)
  map_add' i j := by rw [Band.LevelKit.cost_add,map_add]
  map_zero' := by
    have := Band.LevelKit.cost_add (M := M) 0 0
    rw [add_zero,left_eq_add] at this
    rw [this,map_zero]

variable {ρ : ★ ℝ}

theorem level_apply (ρ : ★ ℝ) (i : ★ ℤ) : level ρ i = zoom ρ (digitCost i) := rfl

theorem level_mono (h : 0 ≤ ρ) : Monotone (level ρ) :=
  fun _ _ a => zoom_mono h (Band.LevelKit.cost_mono a)

@[simp] theorem trim_level (ρ : ★ ℝ) (i : ★ ℤ) : trim (level ρ i) = level ρ i := trim_zoom ..

theorem exists_level (h : Huge ρ) (x : ★ ℝ) : ∃ i, level ρ i = trim x := by
  obtain ⟨i,a,b⟩ := Band.LevelKit.approx (x*ρ)
  have e := zoom_small h ((Limited.ofNat 2).of_le a b)
  rw [map_sub,sub_eq_zero,zoom_apply,mul_div_cancel_right₀ _ h.pos.ne'] at e
  exact ⟨i,e.symm⟩

namespace Band

def left (ρ : ★ ℝ) (J : Band) := level ρ J.lo
def right (ρ : ★ ℝ) (J : Band) := level ρ J.hi
def Bounded (ρ : ★ ℝ) (J : Band) := Limited (J.left ρ) ∧ Limited (J.right ρ)
def Holds (ρ : ★ ℝ) (J : Band) (w : ★ ℝ) := J.left ρ ≤ -w ∧ w ≤ J.right ρ

variable {J K : Band} {w : ★ ℝ}

theorem left_le_right (h : 0 ≤ ρ) (J : Band) : J.left ρ ≤ J.right ρ := level_mono h J.le

theorem left_anti (h : 0 ≤ ρ) (le : J ≤ K) : K.left ρ ≤ J.left ρ := level_mono h (lo_anti le)
theorem right_mono (h : 0 ≤ ρ) (le : J ≤ K) : J.right ρ ≤ K.right ρ := level_mono h (hi_mono le)

theorem left_sup (h : 0 ≤ ρ) (J K : Band) :
    (J ⊔ K).left ρ = min (J.left ρ) (K.left ρ) := by
  rw [left,lo_sup,(level_mono h).map_min]; rfl

theorem right_sup (h : 0 ≤ ρ) (J K : Band) :
    (J ⊔ K).right ρ = max (J.right ρ) (K.right ρ) := by
  rw [right,hi_sup,(level_mono h).map_max]; rfl

@[simp] theorem left_shift (J : Band) (c : ★ ℤ) :
    (J.shift c).left ρ = J.left ρ + level ρ c := by simp [left]
@[simp] theorem right_shift (J : Band) (c : ★ ℤ) :
    (J.shift c).right ρ = J.right ρ + level ρ c := by simp [right]

@[simp] theorem trim_left (J : Band) : trim (J.left ρ) = J.left ρ := trim_level ..
@[simp] theorem trim_right (J : Band) : trim (J.right ρ) = J.right ρ := trim_level ..

theorem holds_sup (h : 0 ≤ ρ) (g : J.Holds ρ w) (le : J ≤ K) : K.Holds ρ w :=
  ⟨(left_anti h le).trans g.1,g.2.trans (right_mono h le)⟩

theorem Holds.mono (g : J.Holds ρ w) {x} (l : x ≤ w) : J.Holds ρ x :=
  ⟨g.1.trans (neg_le_neg l),l.trans g.2⟩

theorem Bounded.mono (g : K.Bounded ρ) (h : 0 ≤ ρ) (le : J ≤ K) : J.Bounded ρ :=
  ⟨g.1.between g.2 (left_anti h le) ((J.left_le_right h).trans (right_mono h le)),
   g.1.between g.2 ((left_anti h le).trans (J.left_le_right h)) (right_mono h le)⟩

theorem Bounded.sup (g : J.Bounded ρ) (k : K.Bounded ρ) (h : 0 ≤ ρ) :
    (J ⊔ K).Bounded ρ := by
  rw [Bounded,left_sup h,right_sup h]
  exact ⟨g.1.min k.1,g.2.max k.2⟩

theorem exists_levels (h : Huge ρ) {x y} (l : trim x ≤ trim y) :
    ∃ J : Band, J.left ρ = trim x ∧ J.right ρ = trim y := by
  obtain ⟨i,a⟩ := exists_level h x
  obtain ⟨j,b⟩ := exists_level h y
  obtain ⟨J,c,d⟩ := exists_mk (le_max_left i j)
  exact ⟨J,by simp [left,right,c,d,(level_mono h.nonneg).map_max,a,b,l]⟩

theorem exists_holds (h : Huge ρ) (l : Limited w) :
    ∃ J : Band, J.Bounded ρ ∧ J.Holds ρ w := by
  obtain ⟨n,t⟩ := l
  have u : w ≤ n := (abs_le.mp t).2
  obtain ⟨J,a,b⟩ := exists_levels h (trim_mono (show -(n:★ ℝ) ≤ n by simp))
  exact ⟨J,by simp [Bounded,Holds,a,b,u]⟩

end Band

end OAI.AlgebraicGeometry.ZilberPink.Grid

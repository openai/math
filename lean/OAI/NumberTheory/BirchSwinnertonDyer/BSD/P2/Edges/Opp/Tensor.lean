module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Drop
import Mathlib.Tactic.LinearCombination

/-!
# Two-factor tensor algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp

open SharedCat

variable {O : H.Arith} {U V : Glass O}

section Plus

@[simp] theorem plus_top (x : Cut U) : x ⊞ₑ (⊤ : Cut V) = ⊤ :=
  cod_eq_zero.mp (by rw [cod_plus, cod_top, mul_zero])

@[simp] theorem top_plus (y : Cut V) : (⊤ : Cut U) ⊞ₑ y = ⊤ :=
  cod_eq_zero.mp (by rw [cod_plus, cod_top, zero_mul])

@[simp] theorem bot_plus_bot : (⊥ : Cut U) ⊞ₑ (⊥ : Cut V) = ⊥ :=
  cod_eq_dim.mp (by rw [cod_plus, cod_bot, cod_bot, dim_pair])

theorem plus_mono {x a : Cut U} {y b : Cut V} (hx : x ≤ a) (hy : y ≤ b) :
    x ⊞ₑ y ≤ a ⊞ₑ b := by
  rw [← sup_eq_right, ← plus_sup, sup_of_le_right hx, sup_of_le_right hy]

theorem sup_plus (x a : Cut U) (y : Cut V) :
    (x ⊔ a) ⊞ₑ y = x ⊞ₑ y ⊔ a ⊞ₑ y := by rw [← plus_sup, sup_idem]

theorem plus_sup_right (x : Cut U) (y b : Cut V) :
    x ⊞ₑ (y ⊔ b) = x ⊞ₑ y ⊔ x ⊞ₑ b := by rw [← plus_sup, sup_idem]

@[simp] theorem dirDist_plus_left (x a : Cut U) (y : Cut V) :
    dirDist (x ⊞ₑ y) (a ⊞ₑ y) = dirDist x a * cod y := by
  rw [dirDist_cod, ← sup_plus, cod_plus, cod_plus, ← sub_mul, ← dirDist_cod]

@[simp] theorem dirDist_plus_right (x : Cut U) (y b : Cut V) :
    dirDist (x ⊞ₑ y) (x ⊞ₑ b) = cod x * dirDist y b := by
  rw [dirDist_cod, ← plus_sup_right, cod_plus, cod_plus, ← mul_sub, ← dirDist_cod]

theorem inf_plus (x a : Cut U) (y : Cut V) :
    (x ⊓ a) ⊞ₑ y = x ⊞ₑ y ⊓ a ⊞ₑ y := by
  refine eq_of_le_of_size_le (le_inf (plus_mono inf_le_left le_rfl)
    (plus_mono inf_le_right le_rfl)) ?_
  have h : dirDist (x ⊞ₑ y) ((x ⊓ a) ⊞ₑ y) = dirDist (x ⊞ₑ y) (a ⊞ₑ y) := by simp
  rw [dirDist_of_ge (plus_mono inf_le_left le_rfl), dirDist, sub_right_inj] at h
  exact h.ge

theorem plus_inf (x : Cut U) (y b : Cut V) :
    x ⊞ₑ (y ⊓ b) = x ⊞ₑ y ⊓ x ⊞ₑ b := by
  refine eq_of_le_of_size_le (le_inf (plus_mono le_rfl inf_le_left)
    (plus_mono le_rfl inf_le_right)) ?_
  have h : dirDist (x ⊞ₑ y) (x ⊞ₑ (y ⊓ b)) = dirDist (x ⊞ₑ y) (x ⊞ₑ b) := by simp
  rw [dirDist_of_ge (plus_mono le_rfl inf_le_left), dirDist, sub_right_inj] at h
  exact h.ge

theorem Ratl.plus {x : Cut U} {y : Cut V} (hx : Ratl x) (hy : Ratl y) :
    Ratl (x ⊞ₑ y) := rat_plus hx hy

theorem Free.plus {x : Cut U} {y : Cut V} (hx : Free x) (hy : Free y) :
    Free (x ⊞ₑ y) := ⟨hx.rat.plus hy.rat, by simp [cost_plus hx.rat hy.rat,
      hx.cost_zero, hy.cost_zero]⟩

end Plus

section Cylinders

@[simp] theorem lc_bot : lc (⊥ : Cut U) V = ⊥ := bot_plus_bot
@[simp] theorem rc_bot : rc U (⊥ : Cut V) = ⊥ := bot_plus_bot
@[simp] theorem lc_top : lc (⊤ : Cut U) V = ⊤ := top_plus _
@[simp] theorem rc_top : rc U (⊤ : Cut V) = ⊤ := plus_top _

theorem lc_mono {x a : Cut U} (h : x ≤ a) (V : Glass O) : lc x V ≤ lc a V := plus_mono h le_rfl
theorem rc_mono (U : Glass O) {y b : Cut V} (h : y ≤ b) : rc U y ≤ rc U b := plus_mono le_rfl h

theorem lc_le_plus (x : Cut U) (y : Cut V) : lc x V ≤ x ⊞ₑ y := plus_mono le_rfl bot_le
theorem rc_le_plus (x : Cut U) (y : Cut V) : rc U y ≤ x ⊞ₑ y := plus_mono bot_le le_rfl

theorem plus_cyl (x : Cut U) (y : Cut V) : x ⊞ₑ y = lc x V ⊔ rc U y := by
  rw [lc, rc, ← plus_sup, sup_bot_eq, bot_sup_eq]

@[simp] theorem lc_sup (x y : Cut U) (V : Glass O) : lc (x ⊔ y) V = lc x V ⊔ lc y V :=
  sup_plus ..

@[simp] theorem lc_inf (x y : Cut U) (V : Glass O) : lc (x ⊓ y) V = lc x V ⊓ lc y V :=
  inf_plus ..

@[simp] theorem dirDist_lc (x y : Cut U) (V : Glass O) :
    dirDist (lc x V) (lc y V) = dirDist x y * dim V := by simp [lc]

@[simp] theorem rc_sup (x y : Cut U) (V : Glass O) : rc V (x ⊔ y) = rc V x ⊔ rc V y :=
  plus_sup_right ..

@[simp] theorem rc_inf (x y : Cut U) (V : Glass O) : rc V (x ⊓ y) = rc V x ⊓ rc V y :=
  plus_inf ..

@[simp] theorem dirDist_rc (x y : Cut U) (V : Glass O) :
    dirDist (rc V x) (rc V y) = dim V * dirDist x y := by simp [rc]

@[simp] theorem size_lc (x : Cut U) (V : Glass O) :
    size (lc x V) = size x * dim V := by
  simpa only [lc_bot, dirDist_bot] using dirDist_lc x ⊥ V

@[simp] theorem cod_lc (x : Cut U) (V : Glass O) :
    cod (lc x V) = cod x * dim V := by simp [lc]

theorem Ratl.lc {x : Cut U} (hx : Ratl x) (V : Glass O) : Ratl (lc x V) :=
  Ratl.plus hx rat_bot

theorem Free.lc {x : Cut U} (hx : Free x) (V : Glass O) : Free (lc x V) :=
  Free.plus hx free_bot

theorem cost_lc {x : Cut U} (hx : Ratl x) (V : Glass O) :
    cost (lc x V) = cost x * dim V := by simp [lc, cost_plus hx rat_bot]

@[simp] theorem size_rc (x : Cut U) (V : Glass O) :
    size (rc V x) = dim V * size x := by
  simpa only [rc_bot, dirDist_bot] using dirDist_rc x ⊥ V

@[simp] theorem cod_rc (x : Cut U) (V : Glass O) :
    cod (rc V x) = dim V * cod x := by simp [rc]

theorem Ratl.rc {x : Cut U} (hx : Ratl x) (V : Glass O) : Ratl (rc V x) :=
  Ratl.plus rat_bot hx

theorem Free.rc {x : Cut U} (hx : Free x) (V : Glass O) : Free (rc V x) :=
  Free.plus free_bot hx

theorem cost_rc {x : Cut U} (hx : Ratl x) (V : Glass O) :
    cost (rc V x) = dim V * cost x := by simp [rc, cost_plus rat_bot hx]

end Cylinders

section Rectangles

@[simp] theorem rect_top (x : Cut U) : x ⊠ (⊤ : Cut V) = lc x V := by simp [rect]

@[simp] theorem top_rect (y : Cut V) : (⊤ : Cut U) ⊠ y = rc U y := by simp [rect]

@[simp] theorem rect_bot (x : Cut U) : x ⊠ (⊥ : Cut V) = ⊥ := by simp [rect]

@[simp] theorem bot_rect (y : Cut V) : (⊥ : Cut U) ⊠ y = ⊥ := by simp [rect]

theorem rect_le_lc (x : Cut U) (y : Cut V) : x ⊠ y ≤ lc x V := inf_le_left
theorem rect_le_rc (x : Cut U) (y : Cut V) : x ⊠ y ≤ rc U y := inf_le_right

theorem rect_le_plus_of_left {x a : Cut U} {y b : Cut V} (h : x ≤ a) :
    x ⊠ y ≤ a ⊞ₑ b :=
  (rect_le_lc ..).trans (plus_mono h bot_le)

theorem rect_le_plus_of_right {x a : Cut U} {y b : Cut V} (h : y ≤ b) :
    x ⊠ y ≤ a ⊞ₑ b :=
  (rect_le_rc ..).trans (plus_mono bot_le h)

theorem rect_mono {x a : Cut U} {y b : Cut V} (hx : x ≤ a) (hy : y ≤ b) :
    x ⊠ y ≤ a ⊠ b := inf_le_inf (lc_mono hx _) (rc_mono _ hy)

theorem rect_inf (x a : Cut U) (y b : Cut V) :
    (x ⊓ a) ⊠ (y ⊓ b) = x ⊠ y ⊓ a ⊠ b := by
  simp only [rect, lc_inf, rc_inf]
  ac_rfl

@[simp] theorem size_rect (x : Cut U) (y : Cut V) :
    size (x ⊠ y) = size x * size y := by
  have h := size_mod (lc x V) (rc U y)
  rw [← plus_cyl, size_lc, size_rc] at h
  have h' := cod_plus x y
  rw [cod, dim_pair, cod, cod] at h'
  unfold rect
  linear_combination h + h'

@[simp] theorem dirDist_rect_left (x a : Cut U) (y : Cut V) :
    dirDist (x ⊠ y) (a ⊠ y) = dirDist x a * size y := by
  rw [dirDist, ← rect_inf, inf_idem, size_rect, size_rect, dirDist, sub_mul]

theorem sup_rect (x a : Cut U) (y : Cut V) :
    (x ⊔ a) ⊠ y = x ⊠ y ⊔ a ⊠ y := by
  refine Eq.symm <| eq_of_le_of_size_le (sup_le (rect_mono le_sup_left le_rfl)
    (rect_mono le_sup_right le_rfl)) ?_
  have h := size_mod (x ⊠ y) (a ⊠ y)
  rw [← rect_inf, inf_idem, size_rect, size_rect, size_rect] at h
  rw [size_rect]
  apply le_of_eq
  linear_combination size y * size_mod x a - h

@[simp] theorem dirDist_rect_right (x a : Cut U) (y : Cut V) :
    dirDist (y ⊠ x) (y ⊠ a) = size y * dirDist x a := by
  rw [dirDist, ← rect_inf, inf_idem, size_rect, size_rect, dirDist, mul_sub]

theorem rect_sup (x a : Cut U) (y : Cut V) :
    y ⊠ (x ⊔ a) = y ⊠ x ⊔ y ⊠ a := by
  refine Eq.symm <| eq_of_le_of_size_le (sup_le (rect_mono le_rfl le_sup_left)
    (rect_mono le_rfl le_sup_right)) ?_
  have h := size_mod (y ⊠ x) (y ⊠ a)
  rw [← rect_inf, inf_idem, size_rect, size_rect, size_rect] at h
  rw [size_rect]
  apply le_of_eq
  linear_combination size y * size_mod x a - h

theorem dirDist_rect (x a : Cut U) (y b : Cut V) :
    dirDist (x ⊠ y) (a ⊠ b) ≤ dirDist x a * size y + size a * dirDist y b := by
  apply (dirDist_triangle _ (a ⊠ y) _).trans
  rw [dirDist_rect_left, dirDist_rect_right]

theorem Ratl.rect {x : Cut U} {y : Cut V} (hx : Ratl x) (hy : Ratl y) :
    Ratl (x ⊠ y) := (hx.lc V).inf (hy.rc U)

theorem Free.rect {x : Cut U} {y : Cut V} (hx : Free x) (hy : Free y) :
    Free (x ⊠ y) := (hx.lc V).inf (hy.rc U)

end Rectangles

section Exchange

private theorem exchange_nested {x a : Cut U} {y b : Cut V}
    (hx : a ≤ x) (hy : b ≤ y) :
    x ⊠ y ⊔ a ⊞ₑ b = x ⊞ₑ b ⊓ a ⊞ₑ y := by
  have h₁ : rc U b ≤ lc a V ⊔ rc U y := (rc_mono _ hy).trans le_sup_right
  simp only [rect, plus_cyl]
  rw [sup_comm (lc x V), sup_inf_assoc_of_le _ h₁,
    inf_comm (lc x V) (_ ⊔ _), sup_inf_assoc_of_le _ (lc_mono hx V)]
  ac_rfl

/-- Join of a rectangle and a cylinder sum. -/
theorem rect_sup_plus (x a : Cut U) (y b : Cut V) :
    x ⊠ y ⊔ a ⊞ₑ b = (x ⊔ a) ⊞ₑ b ⊓ a ⊞ₑ (y ⊔ b) := by
  rw [← exchange_nested le_sup_right le_sup_right]
  refine le_antisymm (sup_le_sup (rect_mono le_sup_left le_sup_left) le_rfl)
    (sup_le ?_ le_sup_right)
  rw [sup_rect, rect_sup]
  exact sup_le (sup_le le_sup_left ((rect_le_plus_of_right le_rfl).trans le_sup_right))
    ((rect_le_plus_of_left le_rfl).trans le_sup_right)

theorem cod_mod (x y : Cut U) : cod (x ⊔ y) + cod (x ⊓ y) = cod x + cod y := by
  unfold cod
  linear_combination -(size_mod x y)

theorem dirDist_rect_plus (x a : Cut U) (y b : Cut V) :
    dirDist (x ⊠ y) (a ⊞ₑ b) = dirDist x a * dirDist y b := by
  have h := cod_mod ((x ⊔ a) ⊞ₑ b) (a ⊞ₑ (y ⊔ b))
  rw [← plus_sup, sup_of_le_left le_sup_right,
    sup_of_le_right le_sup_right, cod_plus, cod_plus, cod_plus] at h
  rw [dirDist_cod, dirDist_cod x, dirDist_cod y, rect_sup_plus, cod_plus]
  linear_combination -h

theorem rect_inf_plus (x a : Cut U) (y b : Cut V) :
    x ⊠ y ⊓ a ⊞ₑ b = (x ⊓ a) ⊠ y ⊔ x ⊠ (y ⊓ b) := by
  refine Eq.symm <| eq_of_le_of_size_le (sup_le (le_inf (rect_mono inf_le_left le_rfl)
    (rect_le_plus_of_left inf_le_right)) (le_inf (rect_mono le_rfl inf_le_left)
    (rect_le_plus_of_right inf_le_right))) ?_
  have h₁ := dirDist_rect_plus x a y b
  simp only [dirDist, size_rect] at h₁
  have h₂ := size_mod ((x ⊓ a) ⊠ y) (x ⊠ (y ⊓ b))
  rw [← rect_inf, inf_of_le_left inf_le_left, inf_of_le_right inf_le_left,
    size_rect, size_rect, size_rect] at h₂
  apply le_of_eq
  linear_combination -h₁ - h₂

variable {U' V' : Glass O}

theorem pre_pair_bot (f : Drop U U') (g : Drop V V') :
    pre (f ⧓ₑ g) ⊥ = pre f ⊥ ⊞ₑ pre g ⊥ := by simpa using pre_pair_plus f g ⊥ ⊥

theorem pre_pair_rect (f : Drop U U') (g : Drop V V') (x : Cut U') (y : Cut V') :
    pre (f ⧓ₑ g) (x ⊠ y) = pre f x ⊠ pre g y ⊔ pre (f ⧓ₑ g) ⊥ := by
  rw [pre_pair_bot, exchange_nested (pre_mono f bot_le) (pre_mono g bot_le)]
  exact (pre_inf ..).trans (congrArg₂ _ (pre_pair_plus f g x ⊥) (pre_pair_plus f g ⊥ y))

end Exchange

section Finset

variable {ι : Type*}

theorem fin_sup_rect_left (s : Finset ι) (x : ι → Cut U) (y : Cut V) :
    (s.sup x) ⊠ y = s.sup (fun i => x i ⊠ y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, sup_rect, ih]

theorem fin_sup_rect_right (s : Finset ι) (x : ι → Cut U) (y : Cut V) :
    y ⊠ (s.sup x) = s.sup (fun i => y ⊠ x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, rect_sup, ih]

end Finset
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp

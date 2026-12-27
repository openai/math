module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tools

/-!
# Spoke costs

Every cash quantity here is in *root pole units*, except leaf pin
duration `pull`. We take room for a two-endpoint transfer between
widths and allow each new adjustment to choose among three places.
At the critical width we also store enough for a return that will
run at **every other** spoke.

No choices here depend on the coefficient (or cutoff).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke

open P2

variable (w : Spoke)

/-- Price of clearing a pad against a leaf pin. d is pad mass, s pin duration. -/
def lock (d : ℝ) (v : Place ℚ) (s : ℝ) : ℝ :=
  (w.pad d).price (w.stop d) v s

lemma lock_nonneg (d v) {s} (hs : 0 ≤ s) : 0 ≤ w.lock d v s :=
  (w.pad d).price_nonneg _ v hs

variable (z b : ℝ)

/-- A pin duration in leaf units to move widths for forest bounds. -/
def pull : ℝ := |b| + w.mass + |z|

lemma pull_nonneg : 0 ≤ w.pull z b := by
  have := w.mass_nonneg
  unfold pull
  positivity

/-- Forest concentration cost. Includes the root mass and allowance at
a corner paying the negative spoke; also two fees for guard queries. -/
def core : ℝ :=
  2 * (w.nu + (-w.seam).credit z + 2 * w.price .three (w.pull z b))

lemma core_nonneg : 0 ≤ w.core z b := by
  have := w.nu_nonneg
  have := (-w.seam).credit_nonneg z
  have := w.price_nonneg .three (w.pull_nonneg z b)
  unfold core
  positivity

/-- Cost of a single-leaf return after critical activation. Lower
leaf width by scale at 2, then impose (temporarily) a leaf pin at 3. -/
def returnCost : ℝ :=
  w.price .two |z| + w.lock z .three w.mass

lemma returnCost_nonneg : 0 ≤ w.returnCost z :=
  add_nonneg (w.price_nonneg _ (abs_nonneg _)) (w.lock_nonneg _ _ w.mass_nonneg)

/-- Cost at critical width. -/
def critical : ℝ := w.core z w.mass + w.returnCost z

/-- Store for each active spoke. -/
def cash : ℝ :=
  max (w.core z b) (w.critical z + 3 * w.toll .three (b - w.mass))

lemma core_le_cash : w.core z b ≤ w.cash z b := le_max_left ..

lemma cash_nonneg : 0 ≤ w.cash z b := (w.core_nonneg z b).trans (w.core_le_cash ..)

@[simp] lemma cash_mass : w.cash z w.mass = w.critical z := by
  simp only [cash, sub_self, toll_zero, mul_zero, add_zero]
  exact max_eq_right (le_add_of_nonneg_right (w.returnCost_nonneg z))

lemma critical_nonneg : 0 ≤ w.critical z := w.cash_mass z ▸ w.cash_nonneg z w.mass

lemma cash_mass_add : w.cash z w.mass + 3 * w.toll .three (b-w.mass) ≤ w.cash z b := by
  rw [cash_mass]; exact le_max_right ..

lemma cash_mass_le : w.cash z w.mass ≤ w.cash z b :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) (w.toll_nonneg ..))).trans (w.cash_mass_add ..)

/-- Supplementary cost for strict activation. -/
def bonus (b : ℝ) : ℝ := (-w.seam).credit (b - w.mass)

lemma bonus_nonneg : 0 ≤ w.bonus b := (-w.seam).credit_nonneg _


namespace Zoom
variable {w} {w' : Spoke} {a : ℝ}

lemma lock (h : Zoom a w w') (d v s) :
    w'.lock (a*d) v (a*s) = a * w.lock d v s := by
  rw [Spoke.lock, h.pad, h.stop, Seam.price_smul _ _ _ h.pos]
  rfl

lemma pull (h : Zoom a w w') (z b) : w'.pull (a*z) (a*b) = a * w.pull z b := by
  simp [Spoke.pull,h.mass,abs_of_pos h.pos,mul_add]

lemma credit (h : Zoom a w w') (z) :
    (-w'.seam).credit (a*z) = a * (-w.seam).credit z := by
  rw [h.seam, ←smul_neg, Seam.credit_smul h.pos]

lemma core (h : Zoom a w w') (z b) :
    w'.core (a*z) (a*b) = a * w.core z b := by
  rw [Spoke.core, Spoke.core, h.nu, h.credit, h.pull, h.price]; ring

lemma returnCost (h : Zoom a w w') (z) : w'.returnCost (a*z) = a * w.returnCost z := by
  rw [Spoke.returnCost, Spoke.returnCost, abs_mul, abs_of_pos h.pos, h.price,
    h.mass, h.lock, mul_add]

lemma critical (h : Zoom a w w') (z) : w'.critical (a*z) = a * w.critical z := by
  rw [Spoke.critical, Spoke.critical, h.mass, h.core, h.returnCost, mul_add]

lemma bonus (h : Zoom a w w') (b) : w'.bonus (a*b) = a * w.bonus b := by
  rw [Spoke.bonus, Spoke.bonus, h.mass, ← mul_sub, h.credit]

lemma cash (h : Zoom a w w') (z b) : w'.cash (a*z) (a*b) = a * w.cash z b := by
  rw [Spoke.cash, Spoke.cash, h.core, h.critical, h.mass, ← mul_sub, h.toll,
    mul_max_of_nonneg _ _ h.pos.le, mul_add, mul_left_comm (3 : ℝ)]

end Zoom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke

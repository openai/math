module

public import OAI.Combinatorics.Langlands.LatExpr
public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Valuations and costs on lattice expressions
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands.LatExpr

open NumberTheory.Langlands

variable {α X Y : Type*}

def Modular (c : LatExpr α → ℝ) : Prop :=
  ∀ a b, c (.sup a b) + c (.inf a b) = c a + c b

lemma Modular.mul {c : LatExpr α → ℝ} (hc : Modular c) (r : ℝ) :
    Modular (fun e => r * c e) := by
  intro a b
  rw [← mul_add, hc, mul_add]

/-- Equality of two valuations, from one inequality and equality on generators. -/
lemma Modular.unique {c d : LatExpr α → ℝ} (hc : Modular c) (hd : Modular d)
    (gen : ∀ x, c (.leaf x) = d (.leaf x)) (le : ∀ a, c a ≤ d a) (a) : c a = d a := by
  induction a with
  | leaf x => exact gen x
  | sup a b ih ij | inf a b ih ij =>
    linarith only [ih, ij, le (.sup a b), le (.inf a b), hc a b, hd a b]

variable [Lattice X] [Lattice Y]

lemma eval_sub (F : X → Y)
    (sup : ∀ x y, F (x ⊔ y) ≤ F x ⊔ F y)
    (inf : ∀ x y, F (x ⊓ y) ≤ F x ⊓ F y)
    (e : LatExpr α) {f : α → X} {g : α → Y} (le : ∀ x, F (f x) ≤ g x) :
    F (e.eval f) ≤ e.eval g :=
  e.eval_rel (fun x y => F x ≤ y)
    (fun a b => (sup ..).trans (sup_le_sup a b))
    (fun a b => (inf ..).trans (inf_le_inf a b)) le

lemma eval_eq (F : X → Y)
    (sup : ∀ x y, F (x ⊔ y) = F x ⊔ F y)
    (inf : ∀ x y, F (x ⊓ y) = F x ⊓ F y)
    (e : LatExpr α) {f : α → X} {g : α → Y} (eq : ∀ x, F (f x) = g x) :
    F (e.eval f) = e.eval g :=
  e.eval_rel (fun x y => F x = y) (by rintro _ _ _ _ rfl rfl; apply sup)
    (by rintro _ _ _ _ rfl rfl; apply inf) eq

variable [Ranked X]

lemma modular_rk (f : α → X) : Modular (fun e => rk (e.eval f)) :=
  fun _ _ => Ranked.rk_sup_add_rk_inf _ _

lemma modular_gap_top [OrderTop X] (f : α → X) :
    Modular (fun e => gap ⊤ (e.eval f)) := by
  intro a b
  simp only [gap_eq, top_sup_eq]
  linarith only [modular_rk f a b]

lemma gap_eval_le_cost (e : LatExpr α) {f g : α → X} {c : α → ℝ}
    (le : ∀ x, gap (f x) (g x) ≤ c x) :
    gap (e.eval f) (e.eval g) ≤ e.cost c :=
  le_cost add_le_add e gap gap_sup₂ gap_inf₂ le

lemma rdist_eval_le_cost (e : LatExpr α) {f g : α → X} {c : α → ℝ}
    (le : ∀ x, rdist (f x) (g x) ≤ c x) :
    rdist (e.eval f) (e.eval g) ≤ e.cost c :=
  le_cost add_le_add e rdist
    (fun x y z w => (le_add_of_nonneg_right (rdist_nonneg ..)).trans
      (rdist_sup_add_rdist_inf x y z w))
    (fun x y z w => (le_add_of_nonneg_left (rdist_nonneg ..)).trans
      (rdist_sup_add_rdist_inf x y z w)) le

end OAI.Combinatorics.Langlands.LatExpr

module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Guard
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Gate

/-!
From the decoration to a signed price witness.

Use the squared-distance inequality on scores from P1.
Minimize (approximately)

    cost F G + α price(F, top) - β price(G, pin),

F supported on the panel lattice, G on all terms.
Here cost is half squared distance, price the pairing,
α the panel tolerance multiplier and β the inverse pin rank.
Bounded below by adding β·pin to F.
Perturb F (resp. G) at the near-minimizer to price any
panel term from above (any term from below)
by the price difference from G and F.
-/

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands.Grid

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic

open NumberTheory.Langlands

namespace Decoration
variable {d : Decoration} {r : Word → ℝ} {density η : ℝ}
variable {F G : Score d.L} (h : d.Fits r density η)

private def rate (d : Decoration) := (rk d.pin)⁻¹

private def pot (η : ℝ) (F G : Score d.L) :=
  cost F G + (1 + η) * price F ⊤ - d.rate * price G d.pin

private lemma mem_prices {A : Type} {a : A → d.L} (hf : Gate a F)
    (le : ∀ p : Expr A, ∃ q : Term, d.form q = p.eval a) : price F ∈ prices d := by
  obtain ⟨s, w, h, -, eq⟩ := hf.expansion
  let P (y x : d.L) := rk (y ⊓ x)
  have : price F = ∑ y ∈ s, w y • P y := by
    ext x
    rw [Finset.sum_apply]
    exact eq x
  rw [this]
  refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span ?_)

  obtain ⟨p, rfl⟩ := h y hy
  obtain ⟨q, hq⟩ := le p
  exact ⟨q, congrArg P hq⟩

include h

private lemma rate_nonneg : 0 ≤ d.rate := inv_nonneg.mpr h.positive.le

private lemma lower (hf : Gate d.panel F) (hg : Gate d.label G) :
    -(d.rate ^ 2 / 2 * rk d.pin) ≤ pot η F G := by
  have pin : d.rate * price F d.pin ≤ (1 + η) * price F ⊤ := by
    obtain ⟨s, w, orig, hw, eq⟩ := hf.expansion
    unfold price
    rw [eq, eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨p, rfl⟩ := orig y hy
    rw [mul_left_comm d.rate, mul_left_comm (1 + η), inf_top_eq, inf_comm, rate]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ h.positive).mpr (h.pin_panel p)) (hw _)
  have ineq := (cost_nonneg ..).trans (cost_push hf.l2 hg.l2 (rate_nonneg h) d.pin)
  unfold pot
  linarith only [pin, ineq]

private lemma minimize (hp : 0 < η) :
    ∃ F G, Gate d.panel F ∧ Gate d.label G ∧
      ∀ H I, Gate d.panel H → Gate d.label I → pot η F G ≤ pot η H I + η ^ 2 / 2 := by
  let s := {x | ∃ F G, Gate d.panel F ∧ Gate d.label G ∧ pot η F G = x}
  have ne : s.Nonempty := ⟨_, _, _, Gate.zero, Gate.zero, rfl⟩
  have bd : BddBelow s :=
    ⟨_, by rintro _ ⟨F, G, hf, hg, rfl⟩; exact lower h hf hg⟩
  have ht : sInf s < sInf s + η ^ 2 / 2 := lt_add_of_pos_right _ (by positivity)
  obtain ⟨_, ⟨F, G, hf, hg, rfl⟩, hi⟩ := exists_lt_of_csInf_lt ne ht
  exact ⟨F, G, hf, hg, fun H I hH hI => hi.le.trans
    (add_le_add_left (csInf_le bd ⟨H, I, hH, hI, rfl⟩) _)⟩

end Decoration

open Decoration

public theorem guard_proved : Guard := by
  intro r density η d h hp _
  obtain ⟨F, G, hf, hg, opt⟩ := minimize h hp
  have expand (p : Expr ℕ) : ∃ q : Term, d.form q = p.eval d.panel :=
    ⟨p.paint Sum.inr, by unfold form; rw [Expr.eval_paint]; rfl⟩
  have priced : price G - price F ∈ prices d := (prices d).sub_mem
    (mem_prices hg fun p => ⟨p, rfl⟩) (mem_prices hf expand)
  have bound (x : d.L) : η ^ 2 / 2 * rk x ≤ η ^ 2 / 2 :=
    mul_le_of_le_one_right (by positivity) ((rk_mono le_top).trans h.top.le)
  refine ⟨_, priced, fun p => ?_, fun j => ?_⟩
  · let x := d.form p
    have near := opt F (push G η x) hf (hg.apply hp.le p)
    have bill := mul_le_mul_of_nonneg_left (price_push hg.l2 hp.le x d.pin) (rate_nonneg h)
    unfold pot at near
    rw [cost_comm F, cost_comm F] at near
    rw [inf_comm, div_eq_inv_mul]
    change d.rate * rk (x ⊓ d.pin) - η ≤ price G x - price F x
    apply le_of_mul_le_mul_left _ hp
    linarith only [near, bill, cost_push hg.l2 hf.l2 hp.le x, bound x]
  · let x := d.panel j
    have near := opt (push F η x) G (hf.apply hp.le (.var j)) hg
    unfold pot at near
    rw [price_push_top hf.l2 hp.le] at near
    change price G x - price F x ≤ (1 + η) * rk x + η
    apply le_of_mul_le_mul_left _ hp
    linarith only [near, cost_push hf.l2 hg.l2 hp.le x, bound x]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic

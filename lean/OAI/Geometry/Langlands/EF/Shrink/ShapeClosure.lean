module

public import OAI.Geometry.Langlands.EF.Shrink.ShapeAPI
public import OAI.Geometry.Langlands.EF.Expanders
import OAI.Geometry.Langlands.EF.Shrink.Shape.Four
import OAI.Geometry.Langlands.EF.Shrink.Shape.Reset.Hub
import OAI.Geometry.Langlands.EF.Shrink.Shape.Repack

/-!
# World feasibility of the three moves
-/

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

open scoped BigOperators

variable {W : World}

namespace Shape.Four

open NumberTheory.Langlands
open Node

/-- Use the CAT(0) comparison midpoint between A and B. -/
private theorem quad_world (f : Node → Node → ℝ) (h : W.Has f) :
    Quad (fun x y => f x y ^ 2) := by
  obtain ⟨X, _, _, _, u, eu⟩ := W.realize h
  obtain ⟨p,hp⟩ := CAT0.comparison (u A) (u B) (1/2) (by norm_num) (by norm_num)
  have ht : dist (u C) (u D) ^ 2 ≤ (dist p (u C) + dist p (u D)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (by rw [dist_comm p (u C)]; exact dist_triangle ..) _
  unfold Quad
  simp only [eu]
  linarith only [ht, hp (u C), hp (u D),
    sq_nonneg (dist p (u D) - 40 * dist p (u C)),
    sq_nonneg (dist p (u C)), sq_nonneg (dist (u A) (u B))]

end Shape.Four

namespace Shape.Reset

private theorem cycle (d : ℕ) (f : Fin d → Bool)
    (h : ∀ i, f i = f (finRotate d i)) (i j : Fin d) : f i = f j := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have all (x : Fin (d+1)) : f 0 = f x := by
      induction x using Fin.induction with
      | zero => rfl
      | succ n ih =>
        rw [ih, h n.castSucc, show finRotate _ n.castSucc = n.succ from finRotate_of_lt n.isLt]
    exact (all i).symm.trans (all j)

/-- Use an expander comparison for the hubs. -/
private theorem estimate {d q : ℕ} [NeZero d] [NeZero q] (γ : ℝ) (hγ : 1 ≤ γ)
    (π : Fin q → Equiv.Perm (Fin d))
    (hexp : ∀ f, W.Has f →
      (𝔼 x, 𝔼 y, f x y ^ 2) ≤ γ * 𝔼 a, 𝔼 x, f x (π a x) ^ 2)
    (f : Node d → Node d → ℝ) (hf : W.Has f) :
    (∑ i, ∑ j, f (hub i) (hub j) ^ 2) ≤
      γ * d * ∑ a, ∑ i, f (hub i) (hub (π a i)) ^ 2 := by
  have hx := hexp _ (W.pull hf hub)
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← Finset.sum_div] at hx
  have hd : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  apply (div_le_div_iff_of_pos_right hd).mp
  apply (div_le_div_iff_of_pos_right hd).mp
  refine hx.trans ?_
  rw [mul_comm γ (d : ℝ), mul_assoc, mul_div_cancel_left₀ _ hd.ne', mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hγ)
  apply div_le_self _ (by exact_mod_cast (NeZero.pos q : 1 ≤ q))
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) hd.le

private theorem reset (e : Expanders W) :
    ∃ N ≥ (4 : ℕ), ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ S : Shape (2 ^ n) n (2 ^ N) 3,
        S.Spectral (fun _ => W.Has) (C * 2 ^ n) ∧
        ∀ G, Fintype.card (S.New G) = Fintype.card G.Old := by
  obtain ⟨q,γ,hγ,h⟩ := e
  refine ⟨q + 4, by omega, 2*γ, by linarith, fun n _ => ?_⟩
  obtain ⟨π,hπ,he⟩ := h n (finRotate _)
  let net : Net (2 ^ n) (2 ^ q) := {
    π := π
    link := fun f hf => cycle _ f (by rw [← hπ]; exact hf 0) }
  let code : Fin (2 ^ n) ≃ Copies n := Fintype.equivOfCardEq (by rw [card_copies, Fintype.card_fin])
  have le : (2 : ℕ)^q + 1 ≤ 2^(q+4) := by
    rw [pow_add]
    have : 0 < (2 : ℕ)^q := by positivity
    omega
  rw [show (2:ℝ)^n = ↑((2:ℕ)^n) by simp]
  exact exists_shape net code le _ γ hγ (estimate γ hγ π he)

end Shape.Reset

/-- All three local shape families, given world expanders. -/
public theorem shapeAPI (h : Expanders W) : ShapeAPI (fun _ => W.Has) where
  four := Shape.Four.four _ (fun _ hf => World.Has.comm hf) Shape.Four.quad_world
  reset := Shape.Reset.reset h
  repack := Shape.Repack.exists_repack

end OAI.Geometry.Langlands.EF.Shrink

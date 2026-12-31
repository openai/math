module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.AgentUpper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Player.Rules
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.DeskBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Player.Price

/-!
# Desk movement bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

open Player

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H} {L : Label I}

variable [TableLaw w]

lemma agent_cap (x) (p : Info L) : (agent w x p).Cap 0 := by
  intro z h
  have a := (Sim.absorb_agent x le_top).bid (h.blind x)
  exact le_of_not_gt fun e => lt_irrefl _ (agent_click_neg (a one_pos e))

namespace Desk

variable (D E : Desk (H × ℝ) L)

section
omit [Zero H]

/-- Geometry coefficient: cost of moving all the desks to x, per unit of label size. -/
abbrev toll (g : Gap H) (x : H × ℝ) : ℝ :=
  D.shape.fold 0 (· + ·) fun j => g.dist (D.site j) x

lemma toll_one (g : Gap H) (x) : (one : Desk _ L).toll g x = 0 := rfl

lemma toll_leaf (y) (p : Info L) (g : Gap H) (x) :
    (leaf y p).toll g x = g.dist y x := rfl

lemma toll_pair (g : Gap H) (x) :
    (D.pair E).toll g x = D.toll g x + E.toll g x := rfl

lemma toll_nonneg (g : Gap H) (x) : 0 ≤ D.toll g x := by
  induction D using Desk.induction with
  | one => exact le_rfl
  | leaf => exact sqrt_nonneg _
  | pair _ _ a b => exact add_nonneg a b

end

lemma collapse {D : Desk (H × ℝ) L} {r} (s : Small w.t L r) (x) {P : Player w L} {z}
    (a : (P * D.play w).Attain z) :
    (P * agent w x ⊥).Attain (z-r*D.toll w.g x) := by
  induction D using Desk.induction generalizing P z with
  | one =>
    rw [toll_one,mul_zero,sub_zero]
    exact ((agent_one w x ⊥).left _).attain a
  | leaf y p =>
    exact ((agent_mono w x bot_le).left _).attain
      ((Attain.direct (x := y) (p := p) a).move x (p.small s)).attain
  | pair D E h k =>
    rw [play_pair] at a
    have a := k ((Sim.rassoc ..).attain a)
    have a := h ((Sim.right_comm ..).attain a)
    rw [toll_pair, mul_add, add_comm (r*_ : ℝ), ← sub_sub]
    exact ((Sim.assoc ..).trans ((Sim.absorb_agent x le_rfl).left _)).attain a

lemma cap {r} (s : Small w.t L r) (x) :
    (D.play w).Cap (r*D.toll w.g x) := by
  intro z h
  have a := ((Sim.pad _).trans (Sim.comm ..)).attain h
  have b := ((Sim.comm ..).trans (Sim.unit _)).attain (collapse s x a)
  exact sub_nonpos.mp (agent_cap x ⊥ _ b)

end Desk

/-! ## Lower bound -/

omit [TableLaw w] in
private lemma uniform_matrix (X D : Type) [Finite X] [Nonempty X] [DecidableEq D] :
    (∑ᶠ _ : X, (Nat.card X : ℚ)⁻¹ • (1 : Matrix D D ℚ)) = 1 := by
  let := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_pos.mpr Nat.card_pos).ne', one_smul]

omit [TableLaw w] in
lemma attain_one (ne : ∀ i, Nonempty (L i)) : (1 : Player w L).Attain 0 := by
  classical
  have := ne
  let g : Gate .one L :=
    ⟨.one,fun i _ _ => (Nat.card ((Label.one ×ₗ L) i) : ℚ)⁻¹ • 1⟩
  let x : H × ℝ := (0,0)
  have e : (g.offer C x).total = fun _ => aid _ := by
    funext i
    change ∑ᶠ _ : (Label.one ×ₗ L) i,
      Box.one.matHom C .one ((Nat.card ((Label.one ×ₗ L) i) : ℚ)⁻¹ • 1) = _
    rw [← map_finsum, uniform_matrix]
    exact Box.one.mat_id C
    exact Set.toFinite _
  intro ε z he hz
  apply ((Sim.pad _).trans (Sim.comm ..)).click
  refine ⟨_,(small_one w.t).slack he,_,agent_permits (g := g) (Flow.valid_one _)
    (fun _ _ _ _ _ => rfl),rfl,?_⟩
  have v : (g.offer C x).src.Valid w.t w.k := Block.valid_one _
  have b : (g.offer C x).bill = 0 := mul_zero _
  rw [e, b, sub_zero, w.law.id v]
  exact mul_pos v.mass_pos ((neg_pos.mpr hz).trans_le (le_max_left ..))

omit [TableLaw w] in
lemma Desk.attain_zero (D : Desk (H × ℝ) L) (ne : ∀ i, Nonempty (L i)) :
    (D.play w).Attain 0 :=
  (D.pad w).attain (attain_one ne)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

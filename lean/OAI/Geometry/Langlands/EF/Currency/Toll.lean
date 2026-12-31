module

import OAI.NumberTheory.Langlands.Tensor.Move
import OAI.NumberTheory.Langlands.Tensor.Full

public import OAI.Geometry.Langlands.EF.Currency.Fee
public import OAI.Geometry.Langlands.EF.Cheap
public import OAI.Geometry.Langlands.EF.TemplateAPI
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
Daily price of a gate network. With free legs read at their site, paying
the Euclidean lengths of hidden wires suffices: the gates on half-wires
are a pure tensor; pay movements to meet, then contract.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open NumberTheory.Langlands.Tensor Template

variable {k : ℕ} {V E D A C : Type} [Finite V] [Finite E] [Finite A] [Finite C]
    {q : E → Bool → V} {p : D → Bool → V}
    {x : D → ℕ} {y : E → ℕ}

private def posts (a b : Strings y) : Pegs y := fun e t => cond t (b e) (a e)

theorem gate_cheap (g : Template.Gates p q x y)
    (site : V → Dot k) (read : (Axis k → A) → C → Pegs x)
    (h : ∀ v a a' c c', (∀ z, site v = some z → a z = a' z) →
      (site v = none → c = c') → Agree p v (read a c) (read a' c')) :
    CheapCtx
      (Template.length q y (fun u v => dist (coord (site u)) (coord (site v))))
      (fun a c => (g.value (read a c) : ℚ)) := by
  classical
  intro X P hp f L _ hf
  let R := (Axis k → A) × C
  let atV (v : V) := f (coord (site v))
  let endV (b : Bool) e := atV (q e b)
  let F b : Format X (Strings y) := .legs (endV b)
  let G : Format X R := .prod (.legs (fun z => f (axisVec z))) (.single (f 0))
  let context := (F true).prod G
  let orig := (F false).prod context
  have full : orig.IsFull :=
    (Format.isFull_legs _).prod ((Format.isFull_legs _).prod
      ((Format.isFull_legs _).prod (Format.isFull_single _)))
  let term (v : V) (t : Strings y × Strings y × R) : ℚ :=
    g.table v (read t.2.2.1 t.2.2.2) (posts t.1 t.2.1)
  have respects v {a b} (e : orig.eqAt (atV v) a b) : term v a = term v b := by
    simp only [orig, context, F, G, Format.prod_eqAt,
      Format.legs_eqAt, Format.single_eqAt] at e
    refine congrArg Int.cast (g.agree (h v _ _ _ _ ?_ ?_) ?_)
    · intro z hz
      exact e.2.2.1 z (by unfold atV; rw [hz]; rfl)
    · intro hz
      exact e.2.2.2 (by unfold atV; rw [hz]; rfl)
    · rintro i (_|_) hq
      · exact e.1 i (congrArg atV hq)
      · exact e.2.1 i (congrArg atV hq)
  let t a := ∏ᶠ v, term v a
  have sep : orig.Sep t := by
    intro s i j i' j' ei ej
    simp only [t, ← FS.prod_mul]
    refine finprod_congr fun v => ?_
    by_cases hs : atV v = s
    · subst s
      rw [respects v ei.1, respects v ej.1]
    · rw [respects v (ei.2 _ hs), respects v (ej.2 _ hs), mul_comm]
  have zero : P.eval orig t ≤ 0 := by
    rw [hp.sep full sep]
    by_cases hz : t = 0
    · simp [hz]
    · exact (Tariff.vec_trivial hz).le
  have con : Function.uncurry (fun a c => (g.value (read a c) : ℚ)) = contract t := by
    have same (z : Strings y) : posts z z = paired z :=
      funext fun _ => funext (by rintro (_|_) <;> rfl)
    funext r
    simp only [Function.uncurry, Template.Gates.value, t, term, same,
      FS.intCast_sum, FS.intCast_prod, contract]
  rw [con]
  refine (hp.contract Tariff.side_trivial (F true) G t).trans ?_
  let := Fintype.ofFinite E
  have move := Price.CostLE.pi (fun e => hp.move_cost (endV false e) (endV true e)
    (Fin (y e) → Bool)) context t
  rw [piM_one, act_one, ← WithBot.coe_sum] at move
  refine (move.trans (add_le_add_left zero _)).trans ?_
  rw [zero_add, WithBot.coe_le_coe, Template.length, finsum_eq_sum_of_fintype,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  have card : Nat.card (Fin (y e) → Bool) = 2 ^ (y e) := by
    rw [Nat.card_fun]
    simp [Nat.card_eq_fintype_card]
  rw [card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact (mul_le_mul_of_nonneg_right (hf (coord (site (q e false))) (coord (site (q e true))))
      (by positivity)).trans (le_of_eq (by ring))

end OAI.Geometry.Langlands.EF.Currency

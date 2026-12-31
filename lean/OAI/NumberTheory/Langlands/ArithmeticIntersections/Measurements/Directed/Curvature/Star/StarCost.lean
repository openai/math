module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Geometry
import OAI.NumberTheory.Langlands.Tensor.Box
import OAI.NumberTheory.Langlands.Tensor.Diag
import OAI.NumberTheory.Langlands.Tensor.Push

/-!
# An upper bound on star cost from two intermediate sites

Ternary xor has rank two, so can be paid from the triple width. Fan out the center
bit into two such triples at the intermediate sites. (No distinct-site hypothesis.)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Tensor

namespace Star

variable {X : Type} {p : Price X ℚ} [DecidableEq X]

private def pad : Bool × Bool ↪ Bool × Bool × Bool :=
  ⟨fun a => (a.1, a.2, a.1 ^^ a.2), fun _ _ h =>
    congrArg (fun a => (a.1, a.2.1)) h⟩

private def leaf (m x y : X) : Format X (Bool × Bool) :=
  ((Format.single m).prod ((Format.single x).prod (Format.single y))).pull pad

set_option backward.isDefEq.respectTransparency.types false in
private theorem leaf_le (hp : p.Law .trivial) (m x y : X) :
    p.eval (leaf m x y) (fun _ => 1) ≤ ↑(p.width .trivial {x, y, m} * Real.log 2) := by
  let s : Finset X := {x, y, m}
  let F (x : X) : Format X Bool := .single x
  let χ (i j : Bool) : ℚ := bif i && j then -1 else 1
  let half i j := χ i j / 2
  let A := (F m).prod ((F x).prod (F y))
  let t i (a : Bool × Bool × Bool) := half i a.1 * (χ i a.2.1 * χ i a.2.2)
  have ht a : ∑ᶠ i, t i a = if a.2.2 = (a.1 ^^ a.2.1) then 1 else 0 := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
    rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> norm_num [t, half, χ]
  have free i : p.eval A (t i) = 0 := by
    have nc : χ i ≠ 0 := by
      intro h
      simpa [χ] using congrFun h false
    have nh : half i ≠ 0 := by
      intro h
      simpa [half, χ] using congrFun h false
    have h := hp.prod (F m) ((F x).prod (F y)) (half i) (fun a => χ i a.1 * χ i a.2)
    rw [hp.prod (F x) (F y) (χ i) (χ i), hp.single, hp.single, hp.single,
      Tariff.vec_trivial nc, Tariff.vec_trivial nh, add_zero, add_zero] at h
    exact h
  have hon : A.On s := by
    intro z hz a b
    simp [s] at hz
    simp [A, F, hz]
  calc
    _ = p.eval A (fun a => ∑ᶠ i, t i a) := by
      refine p.eval_pad pad (fun _ _ _ => .rfl) (fun a => ?_) (fun b hb => ?_)
      · simp [ht, pad]
      · rw [ht, ite_eq_right]
        intro h
        exact hb ⟨(b.1,b.2.1), Prod.ext rfl (Prod.ext rfl h.symm)⟩
    _ ≤ _ := by
      apply (hp.sum_le s (Finset.insert_nonempty ..) hon t).trans
      simp_rw [free, show (Tariff.trivial (K := ℚ)).side = 0 from rfl, mul_zero, add_zero]
      rw [soft_const (hp.width_nonneg s), zero_add, Nat.card_eq_fintype_card,
        Fintype.card_bool, Nat.cast_ofNat]

private def tie : (Option Bool → Bool) ↪ Bool × (Bool × Bool) × (Bool × Bool) :=
  ⟨fun a => (a none, (a none, a (some false)), (a none, a (some true))), by
    intro a b h
    simp at h
    ext (_|(_|_)) <;> tauto⟩

set_option backward.isDefEq.respectTransparency.types false in
public theorem cost_le (hp : p.Law .trivial) (x y : Option Bool → X) (m : Bool → X) :
    cost p starGate x y ≤
      (p.width .trivial {x none, y none, m false, m true} +
        (p.width .trivial {x (some false), y (some false), m false} +
          p.width .trivial {x (some true), y (some true), m true})) * Real.log 2 := by
  let s : Finset X := {x none, y none, m false, m true}
  let C : Format X Bool := .diag s (Finset.insert_nonempty ..)
  let L i := leaf (m i) (x (some i)) (y (some i))
  let D := (L false).prod (L true)
  let A := C.prod D
  have hbox : A.IsBox (Set.range tie) := by
    rintro ⟨a, ⟨b,b'⟩, c, c'⟩ h
    obtain ⟨_, ⟨u,rfl⟩,h1⟩ := h (m false)
    obtain ⟨_, ⟨v,rfl⟩,h2⟩ := h (m true)
    simp [A, C, L, D, leaf, pad, s, tie] at h1 h2
    obtain rfl : b = a := h1.2.1.1.trans h1.1.symm
    obtain rfl : c = b := h2.2.2.1.trans h2.1.symm
    exact ⟨fun i => i.elim c (fun d => bif d then c' else b'), rfl⟩
  have reads : (A.pull tie).Reads (format starGate x y) id := by
    intro z a b
    simp [A, C, L, D, leaf, pad, s, tie, format, starGate, or_imp]
    intro _ _ _ _ _ _ _ _ _ _
    constructor <;> rintro (_|(_|_)) <;> assumption
  let B := format starGate x y
  have hne : p.eval B (fun _ => 1) ≠ ⊥ := by
    rw [Ne, hp.bot_iff]
    intro h
    simpa using congrFun h (fun _ => false)
  rw [cost, WithBot.unbotD_le_iff (fun h => (hne h).elim)]
  calc
    _ ≤ p.eval (A.pull tie) (fun _ => 1) := hp.reads rfl reads _
    _ ≤ p.eval A (fun _ => 1) := hp.box_pull tie hbox (fun _ => 1)
    _ ≤ _ := by
      have h := hp.prod C D (fun _ => 1) (fun _ => 1)
      have k := hp.prod (L false) (L true) (fun _ => 1) (fun _ => 1)
      simp only [one_mul] at h k
      unfold A
      rw [h, k, hp.diag_bit, show (Tariff.trivial (K := ℚ)).side = 0 from rfl, add_zero,
        add_mul, add_mul, WithBot.coe_add, WithBot.coe_add]
      exact add_le_add le_rfl (add_le_add (leaf_le hp ..) (leaf_le hp ..))

end Star
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Bill
import OAI.Geometry.Langlands.EF.CheapRules

/-!
# Tile expansion price bound
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

private lemma cheap_const {k : ℕ} {A C : Type} [Finite A] [Finite C] (r : ℚ) :
    CheapCtx 0 (fun _ : Axis k → A => fun _ : C => r) := by
  have h : CheapCtx 0 (fun _ : Axis k → Unit => fun _ : C => r) := by
    rw [show (0 : ℝ) = 2*k*(0:ℕ) by simp]
    exact CheapCtx.star (by simp)
  exact h.pull (fun _ _ => ()) id

lemma cheap_piece (σ τ z j) :
    CheapCtx (c.bill σ τ z j) (bulk (c.piece σ τ z j)) := by
  unfold piece
  by_cases h : c.live τ z = true
  · rw [c.bill_live σ τ z j h]
    simp only [ite_eq_left h]
    exact c.stage.cheap (c.valid z.1) _ (c.same_bin σ τ z h) j
  · simp only [ite_eq_right h]
    unfold bulk
    by_cases e : j = 0
    · rw [e, c.bill_idle σ τ z h]
      exact cheap_const _
    · simp only [e, iv_false, Int.cast_zero]
      exact CheapCtx.zero

lemma cheap_term (σ τ J) :
    CheapCtx (c.allowance (c.label τ J))
      (fun a t => (c.term σ τ J (a,t) : ℚ)) := by
  let := Fintype.ofFinite c.Key
  refine CheapCtx.mono ?_ (c.bill_sum σ τ J)
  rw [finsum_eq_sum_of_fintype]
  simp only [term, Int.cast_prod, finprod_eq_prod_of_fintype]
  have h := CheapCtx.prod (fun z => c.cheap_piece σ τ z (J z))
  exact h.pull
    (fun _ x z i b => c.slice x b (c.tip σ b (c.getArc σ τ z i)))
    (fun t z i b => c.payload t b (c.tip σ b (c.getArc σ τ z i)))

private lemma cheap_test {k : ℕ} {A C : Type} [Finite A] [Finite C]
    {r} {t : (Axis k → A) → C → ℚ} (h : CheapCtx r t) (f : C → ℚ) :
    CheapCtx r (fun a x => f x * t a x) := by
  classical
  let := Fintype.ofFinite C
  simpa [finsum_eq_sum_of_fintype] using h.center (fun x y => if x = y then f x else 0)

private def atom (i : c.Lbl) (s : c.Perm × c.Tokens × c.Jobs)
    (a : Axis c.k → c.Catalyst) (t : c.Tags) : ℚ :=
  (iv (c.targets t = s.1) : ℚ) *
  ((iv (c.label s.2.1 s.2.2 = i) : ℚ) * c.term s.1 s.2.1 s.2.2 (a,t))

private lemma cheap_atom (i s) : CheapCtx (c.allowance i) (c.atom i s) := by
  unfold atom
  refine cheap_test ?_ (fun t => (iv (c.targets t = s.1) : ℚ))
  by_cases h : c.label s.2.1 s.2.2 = i
  · subst i
    exact (c.cheap_term s.1 s.2.1 s.2.2).smul _
  · simp only [h, iv_false, Int.cast_zero, zero_mul]
    exact CheapCtx.zero

lemma atom_card :
    Nat.card (c.Perm × c.Tokens × c.Jobs) ≤ 2 ^ c.bitsCost := by
  let f : c.Perm × c.Tokens × c.Jobs → (c.Addr → c.Addr) × c.Tokens × c.Jobs :=
    fun s => (s.1,s.2)
  have hinj : Function.Injective f := fun _ _ h =>
    Prod.ext (Equiv.ext fun x => congrFun (congrArg Prod.fst h) x) (by have := congrArg Prod.snd h; exact this)
  refine (Nat.card_le_card_of_injective f hinj).trans ?_
  rw [Bits.card]
  exact Nat.pow_le_pow_right (by decide) (by tile_grade)

lemma cheap (i) :
    CheapCtx ((c.tile c.V).cost c.u c.P i) (fun a t => (c.leaf i (a,t) : ℚ)) := by
  have e (a t) : (c.leaf i (a,t) : ℚ) = ∑ᶠ s, c.atom i s a t := by
    simp only [leaf, batch, FS.intCast_sum, Int.cast_mul, FS.sum_prod_type,
      atom, mul_finsum]
  let := Fintype.ofFinite (c.Perm × c.Tokens × c.Jobs)
  simp only [e]
  rw [←sub_add_cancel ((c.tile c.V).cost c.u c.P i) (2 * c.k * (c.bitsCost : ℝ))]
  simp only [finsum_eq_sum_of_fintype]
  exact CheapCtx.sum (c.cheap_atom i) (by simpa [Nat.card_eq_fintype_card] using c.atom_card)

end OAI.Geometry.Langlands.EF.Tile.Setup

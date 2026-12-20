module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Tree

/-! Private records in scratch storage. A tape read gives a uniform private path by projection. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

/-- Scratch bit index. -/
@[oom_inline] abbrev SiteBit (c : Scale) := c.Inner × Fin c.q

/-- Scratch depth in page. -/
def depth {c : Scale} (a : c.Inner) := a.2.val

/-- All scratch bits (count). -/
@[oom_hint] def volume (c : Scale) := Nat.card (SiteBit c)

/-- Private guesses drawn from distinct scratch bits. -/
structure Tape (c : Scale) (X : Type) where
  I : Type
  [finite : Finite I]
  loc : I ↪ SiteBit c
  project : (I → Bool) ≃ X

attribute [instance] Tape.finite

variable {c : Scale} {X Y : Type}

namespace Tape

variable (t : Tape c X)

/-- Read guesses. -/
def get (u : c.Scratch) : X := t.project fun i => u (t.loc i).1 (t.loc i).2

/-- Number of bits drawn. -/
def fee : ℕ := Nat.card t.I

lemma card : Nat.card X = 2 ^ t.fee := by
  rw [← Nat.card_congr t.project, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]
  rfl

/-- Reads strictly before depth. -/
def Before (d : ℕ) : Prop := ∀ i, depth (t.loc i).1 < d

/-- Reads at or after depth. -/
def After (d : ℕ) : Prop := ∀ i, d ≤ depth (t.loc i).1

lemma fee_le {d} (h : t.Before d) : t.fee ≤ c.pageCount * d * c.q := by
  let f (i : t.I) : (c.Page × Fin d) × Fin c.q :=
    (((t.loc i).1.1, ⟨_, h i⟩), (t.loc i).2)
  have inj : Function.Injective f := by
    intro i j e
    simp only [f, depth, Prod.mk.injEq, Fin.mk.injEq] at e
    exact t.loc.injective (Prod.ext (Prod.ext e.1.1 (Fin.ext e.1.2)) e.2)
  simpa only [Nat.card_prod, Scale.Page, Nat.card_fin, fee] using
    Nat.card_le_card_of_injective f inj

set_option backward.isDefEq.respectTransparency false in
lemma fiber_eq (x y : X) : #{u | t.get u = x} = #{u | t.get u = y} := by
  let perm := Function.extend t.loc
    (fun i => Equiv.swap (t.project.symm x i) (t.project.symm y i))
    (fun _ => Equiv.refl _)
  let e : c.Scratch ≃ c.Scratch := Equiv.piCongrRight fun a =>
    Equiv.piCongrRight fun b => perm (a, b)
  apply card_equiv e
  intro u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, get, ← Equiv.eq_symm_apply, funext_iff]
  refine forall_congr' fun i => ?_
  change _ ↔ perm (t.loc i) (u _ _) = _
  rw [show perm (t.loc i) = Equiv.swap (t.project.symm x i) (t.project.symm y i) from
      t.loc.injective.extend_apply _ _ _]
  constructor
  · intro h
    rw [h, Equiv.swap_apply_left]
  · intro h
    exact (Equiv.swap _ _).injective (h.trans (Equiv.swap_apply_left _ _).symm)

/-- Number of scratch settings per outcome. -/
lemma fiber [Finite X] (x : X) :
    (#{u | t.get u = x} : ℚ) = 2 ^ ((volume c : ℤ) - t.fee) := by
  let := Fintype.ofFinite X
  have n : Fintype.card (c.Scratch) = 2 ^ volume c := by
    simp [Scale.Scratch, Bits, volume, SiteBit, Nat.card_eq_fintype_card, ← pow_mul']
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
  rw [eq_div_iff (by positivity), mul_comm]
  norm_cast
  rw [← t.card, Nat.card_eq_fintype_card, ← n]
  rw [← smul_eq_mul, ← card_univ, ← sum_const]
  rw [sum_congr rfl (fun y _ => t.fiber_eq x y)]
  exact (sum_card_fiberwise_eq_card_filter univ univ t.get).trans (by simp)

variable (s : Tape c Y) {d : ℕ} (ht : t.Before d) (hs : s.After d)

/-- Join tapes disjoint by depth. -/
def join (ht : t.Before d) (hs : s.After d) : Tape c (X × Y) where
  I := t.I ⊕ s.I
  loc := {
    toFun := Sum.elim t.loc s.loc
    inj' := by
      have h (i j) : t.loc i ≠ s.loc j := fun e => by
        have hi := ht i
        rw [e] at hi
        exact hi.not_ge (hs j)
      rintro (i | i) (j | j) e
      · exact congrArg _ (t.loc.injective e)
      · exact (h _ _ e).elim
      · exact (h _ _ e.symm).elim
      · exact congrArg _ (s.loc.injective e) }
  project := (Equiv.sumArrowEquivProdArrow ..).trans (t.project.prodCongr s.project)

lemma get_join (u) : (t.join s ht hs).get u = (t.get u, s.get u) := rfl

lemma before_join {d'} (le : d ≤ d') (last : s.Before d') : (t.join s ht hs).Before d' := by
  rintro (i | i)
  · exact (ht i).trans_le le
  · exact last i

lemma fee_join : (t.join s ht hs).fee = t.fee + s.fee := Nat.card_sum

end Tape

lemma Tape.uniform (t : Tape c X) [Finite X] (x : X) (v : ℚ) :
    (∑ u, if t.get u = x then v else 0) = 2 ^ ((volume c : ℤ) - t.fee) * v := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, t.fiber]

end OAI.NumberTheory.HeckeWeil.Flats.Press

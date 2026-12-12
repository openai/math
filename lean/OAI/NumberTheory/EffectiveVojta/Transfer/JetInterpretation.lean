module

public import OAI.NumberTheory.EffectiveVojta.Transfer.LogDerivatives
public import OAI.NumberTheory.EffectiveVojta.Transfer.TransferOfAuxiliaries
public import OAI.NumberTheory.EffectiveVojta.Transfer.TupleEncoding
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightSubfields

/-!
# Jets and avoidance interpreted externally

We can name the coordinates of external algebraic charts over the small field,
with their derivatives in finitely many directions, as ratios of polynomials
in our jet predicate. This gives the crucial bounded jet hypotheses of the
transferred estimate. Conversely in external finite dimensions and bounded depth,
the pairs used for avoidance give actual external polynomial evaluations.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat]
variable {I : Type} {d : ℕ} (e : I ≃ Fin d) {H : M.R} (h : Unlimited H)

section Naming

open IntermediateField

variable [Packing M .rat] [Packing M vec]

abbrev small : Subfield M.Q := M.smallField .rat h

variable (D : I → Derivation (small h) M.Q M.Q) (x : I → M.Q)

/-- Having a jet at `x` correct in value and all given directions. -/
def Named (B L : M.R) (v : M.Q) : Prop :=
  Jet d (bundle e x) (bundle e fun j => bundle e fun i => D j (x i))
    B L v (bundle e fun j => D j v)

variable {e h D x} [Rules M]

private theorem named_small {v : M.Q} (hv : v ∈ small h) (hz : Whole v) :
    Named e h D x 0 (M.height v) v := by
  apply Rules.const hz
  refine all_idx M e ?_
  intro j
  rw [bundle_apply]
  exact (D j).map_algebraMap ⟨v, hv⟩

variable [AuxiliaryLaws M]
variable (e h D x)

private def namedRing : Subring M.Q where
  carrier := {v | ∃ B L, Limited B ∧ Little H L ∧ Named e h D x B L v}
  zero_mem' := ⟨0, _, Limited.zero, show (0 : M.Q) ∈ small h from zero_mem _,
    named_small (zero_mem _) AuxiliaryLaws.zero⟩
  one_mem' := ⟨0, _, Limited.zero, show (1 : M.Q) ∈ small h from one_mem _,
    named_small (one_mem _) AuxiliaryLaws.one⟩
  neg_mem' := by
    rintro v ⟨B, L, hb, hl, hv⟩
    refine ⟨_, _, hb, hl, Rules.neg hv (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply]
  add_mem' := by
    rintro v w ⟨B, L, hb, hl, hv⟩ ⟨B', L', hb', hl', hw⟩
    refine ⟨_, _, hb.max hb', (Limited.one.little h).add (hl.max hl'),
      Rules.add hv hw (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply]
  mul_mem' := by
    rintro v w ⟨B, L, hb, hl, hv⟩ ⟨B', L', hb', hl', hw⟩
    refine ⟨_, _, hb.add hb', hl.add hl', Rules.mul hv hw (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply]

private theorem named_of_mem {v : M.Q} (hv : v ∈ adjoin (small h) (Set.range x)) :
    v ∈ Subfield.closure (namedRing e h D x : Set M.Q) := by
  induction hv using adjoin_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    refine Subfield.subset_closure ⟨1, 0, Limited.one, Little.zero h.nonneg, ?_⟩
    unfold Named
    nth_rw 1 [← bundle_apply e x i]
    refine Rules.coord (idx_lt M e i) (all_idx M e (fun j => ?_))
    simp [bundle_apply]
  | algebraMap a =>
    obtain ⟨r, hr, wr, hd, wn, -⟩ := AuxiliaryLaws.den (a : M.Q)
    have hr' : r ∈ small h := (show Little H _ from a.property).of_le (M.height_nonneg r) hd
    have hn : a.val * r ∈ small h := mul_mem a.property hr'
    rw [show algebraMap (small h) M.Q a = a.val * r / r by rw [mul_div_cancel_right₀ _ hr]; rfl]
    exact div_mem
      (Subfield.subset_closure ⟨_, _, Limited.zero, hn, named_small hn wn⟩)
      (Subfield.subset_closure ⟨_, _, Limited.zero, hr', named_small hr' wr⟩)
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  | inv _ _ h => exact inv_mem h

/-- Name all coordinates with common denominator, degree and size bounds. -/
theorem named {J : Type} [Fintype J] (y : J → M.Q)
    (hy : ∀ j, y j ∈ adjoin (small h) (Set.range x)) (hy0 : ∀ j, y j ≠ 0) :
    ∃ B L z, Limited B ∧ Little H L ∧ z ≠ 0 ∧ Named e h D x B L z ∧
      ∀ j, Named e h D x B L (z * y j) := by
  obtain ⟨z, hz, hz0, hn⟩ := exists_denominator _ y
    (fun j => named_of_mem e h D x (hy j)) hy0
  let f : Option J → M.Q := fun o => o.elim z (fun j => z * y j)
  have hf : ∀ o, f o ∈ namedRing e h D x := by
    rintro (_|j)
    · exact hz
    · exact hn j
  choose B L hb hl hf' using hf
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image _ B Finset.univ_nonempty
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image _ L Finset.univ_nonempty
  have hn' (o) : Named e h D x (B p) (L q) (f o) :=
    Rules.mono (hf' o) (hp _ (Finset.mem_univ o)) (hq _ (Finset.mem_univ o))
  exact ⟨_, _, _, hb p, hl q, hz0, hn' none, fun j => hn' (some j)⟩

end Naming

open MvPolynomial

theorem avoidance [Packing M .rat] [Rules M]
    (x : I → M.Q) (hi : AlgebraicIndependent (small h) x)
    {L} (hL : Little H L) (D : ℕ) (y : Vec M) :
    ∀ b, Pair d (bundle e x) y L ((D : M.N) + M.pow ((D : M.N) + 1) d) 0 b → b = 0 := by
  let y' : I → M.Q := fun i => y (idx M e i)
  have realize (n : ℕ) (a b : M.Q) (hp : Pair d (bundle e x) y L n a b) :
      ∃ p : MvPolynomial I (small h), aeval x p = a ∧ aeval y' p = b := by
    induction n generalizing a b with
    | zero =>
      rw [Nat.cast_zero] at hp
      obtain ⟨rfl, ha⟩ := Rules.pair_zero hp
      exact ⟨MvPolynomial.C ⟨a, hL.of_le (M.height_nonneg a) ha⟩, aeval_C _ _, aeval_C _ _⟩
    | succ n ih =>
      rw [Nat.cast_succ] at hp
      rcases Rules.pair_succ hp with h₁ | h₂ | h₃
      · exact ih _ _ h₁
      · obtain ⟨u, v, s, t, huv, hst, rfl, rfl⟩ := h₂
        obtain ⟨p, rfl, rfl⟩ := ih _ _ huv
        obtain ⟨q, rfl, rfl⟩ := ih _ _ hst
        exact ⟨p + q, map_add .., map_add ..⟩
      · obtain ⟨u, v, k, huv, hk, rfl, rfl⟩ := h₃
        obtain ⟨p, rfl, rfl⟩ := ih _ _ huv
        obtain ⟨i, rfl⟩ := exists_idx M e hk
        exact ⟨p * X i, by simp [bundle_apply], by simp [y']⟩
  intro b hb
  obtain ⟨p, hp, rfl⟩ := realize (D + (D + 1) ^ d) 0 b (by push_cast; exact hb)
  rw [algebraicIndependent_iff.mp hi p hp, map_zero]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational

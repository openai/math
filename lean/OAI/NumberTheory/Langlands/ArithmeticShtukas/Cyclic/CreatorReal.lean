module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Realizes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Creator
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Mosaic
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Insertion
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.RealBackward
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CreatorFixed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CreatorWeight

/-!
# Creator identification

At localization the flag correspondence for the lists gives precisely
the creator up to an overall sign. The same holds for its transpose,
with the same sign.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

variable {n : ℕ} {E : Type} [NeZero n] (d : Lists n E)

lemma list_mosaic_dim (hn : 2 ≤ n) :
    (d.mosaic hn).dim = d.N * (n-1) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 from by decide)
  rw [(d.mosaic hn).dim_twice, ← mul_assoc]
  simp only [Step.dim, d.rank_word, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, d.length_word, d.length_low, two_mul]

private lemma list_even (hn : 2 ≤ n) : Even (d.mosaic hn).dim := by
  rw [list_mosaic_dim, Lists.N, mul_assoc]
  simp only [Nat.even_mul]
  simp only [Nat.even_iff]
  omega

private lemma tint_even : Even (tint d.word) := by
  let f (a : Letter E) := tintStep (a.toStep n)
  rw [tint, ← List.sum_ofFn]
  have h :
      List.ofFn (tintStep ∘ d.word.get) =
        d.low.map f ++ d.high.map f := by
    rw [← List.map_ofFn, List.ofFn_get, Lists.word, List.map_map, List.map_append]
    rfl
  change Even (List.ofFn (tintStep ∘ d.word.get)).sum
  rw [h, List.sum_append, (d.low_perm_high.map f).sum_eq]
  exact ⟨_, rfl⟩

lemma list_selfScalar (hn : 2 ≤ n) : (d.mosaic hn).selfScalar = mass d := by
  obtain ⟨e, _⟩ := levels_choices d hn
  rw [Mosaic.selfScalar, (list_even d hn).neg_one_pow, one_mul,
    ← Nat.card_congr e, Nat.card_eq_fintype_card, mass]

open AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  [BM (Space k)] [Biv (Space k)] [CorrMatrix p k n E]

variable {d} {hn : 2 ≤ n} {α : Corr p k [] d.word}

private lemma realizes_creator (ha : (d.mosaic hn).IsInsertion α) :
    Realizes α (((-1 : ℚ) ^ lowParity d) • creator d ℚ) := by
  refine ⟨.of ha.degree ?_, fun j i => ?_⟩
  · rw [wordDim_nil, (d.mosaic hn).wordDim_eq]; omega
  obtain ⟨e, he⟩ := levels_choices d hn
  rw [basis_nil, div_one, Matrix.smul_apply, smul_eq_mul]
  by_cases h : j ∈ Set.range (d.mosaic hn).idxs
  · obtain ⟨l, rfl⟩ := h
    obtain ⟨c, rfl⟩ := e.surjective l
    rw [ha.loc, Mosaic.total_idxs, (list_even d hn).neg_one_pow, one_mul,
      sq, mul_div_cancel_right₀ _ ((d.mosaic hn).euler_ne (Fix.z_injective _) _),
      MatchesLevel.euler _ (he c), (he c).idxs, creator_color]
    simp
  · have z : creator d ℚ j i = 0 := by
      rw [creator_entry]
      refine Finset.sum_eq_zero fun c _ => ite_eq_right ?_
      rw [← (he c).idxs]
      exact fun hj => h ⟨_, hj.symm⟩
    rw [ha.loc_zero h, z]; simp

omit [NeZero n] in
private lemma lowParity_eq (d : Lists n E) :
    lowParity d = (n-1) * d.outbounds.flatten.countP Letter.down := by
  classical
  let f : Letter E → ℕ := fun a => if a.down then 0 else n-1
  have h (w : List (Letter E)) : (w.map f).sum =
      (n-1) * (w.map Letter.rev).countP Letter.down := by
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.countP_cons]
      cases h : a.down <;> simp [f, h, mul_add]
      rw [add_comm]
  have e : (d.outbounds.flatten.map Letter.rev).Perm d.outbounds.flatten := by
    rw [List.perm_iff_count]
    intro a
    have := List.count_map_of_injective d.outbounds.flatten Letter.rev Letter.rev_injective a.rev
    rwa [Letter.rev_rev, d.count_out, ← d.count_out a] at this
  have eq {X : Type} (w : List X) (g : X → ℕ) : ∑ i, g (w.get i) = (w.map g).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (g ∘ w.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [← e.countP_eq, ← h, List.map_flatten, List.sum_flatten, lowParity, Fintype.sum_sigma]
  change ∑ i, ∑ j, f ((d.outbounds.get i).get j) = _
  simp_rw [eq]
  rw [List.map_map]
  exact eq d.outbounds (List.sum ∘ List.map f)

lemma realizes_creator_signed (ha : (d.mosaic hn).IsInsertion α) :
    Realizes α (((-1 : ℚ) ^ ((n-1) * d.outbounds.flatten.countP Letter.down)) • creator d ℚ) :=
  lowParity_eq d ▸ realizes_creator ha

variable [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [PairProper p k n E] [CorrMatrixLaws p k n E]

theorem creator_identification (ha : (d.mosaic hn).IsInsertion α) :
    ∃ c : ℚ, c * c = 1 ∧
      Realizes α (c • creator d ℚ) ∧
      Realizes (Corr.transpose α) (c • (creator d ℚ)ᵀ) := by
  have r := realizes_creator ha
  refine ⟨_, by rw [← mul_pow]; simp, r, ?_⟩
  have hi : Intertwines
      (qmap (Fix.Frac n E ℚ) (((-1 : ℚ) ^ lowParity d) • creator d ℚ)) := by
    rw [map_smul, ← IsScalarTower.algebraMap_smul (Fix.Frac n E ℚ)]
    have hm : qmap (Fix.Frac n E ℚ) (creator d ℚ) = creator d _ := map_creator ..
    rw [hm]
    exact (intertwines_creator d).smul _
  have t := r.transpose hi
  rw [show tint ([] : Word n E) = 0 by simp [tint],
    zero_add, (tint_even d).neg_one_pow, one_smul] at t
  exact t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

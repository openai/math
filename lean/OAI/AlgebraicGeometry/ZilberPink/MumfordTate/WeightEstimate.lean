module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightBound
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Subcritical
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Flags

/-!
# The rung and cargo bridge
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid

lemma posts_inj : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (S : WeightSummand i) [Finite S.deck.E],
    Function.Injective ((S.posts.map zReal).map cxMap).mulVec := by
  eventually M =>
  intro i _ S _
  unfold WeightSummand.posts zReal cxMap
  lin_transfer
  exact post_injective S ℂ

lemma rung : ∀ᵂ M, ∀ {i : Ix}
    (S : WeightSummand i) [Finite i.E] [Finite S.deck.E] {F : iFlt ℂ i.E} {n},
    ☆(Antitone F) → Fits n (asFlt ℂ i.E F) →
    ∀ {w : i.E → ℤ} {wt : iVec ℤ i.E},
    (fun j => (w j : ★ℤ)) = asVec ℤ i.E wt →
    ☆(Rings S wt F) → WeightThreshold w S.posts (asFlt ℂ i.E F) := by
  eventually M =>
  intro i S _ _ F n anti fits w wt match_ ring
  have dp : FlagInterpolation.pull ((S.posts.map zReal).map cxMap) (asFlt ℂ i.E F) =
      asFlt ℂ S.deck.E ✧(deck S F) := by
    unfold WeightSummand.posts cxMap zReal
    lin_simp
    congr 1
    transfer
    unfold deck
    congr 1
  obtain ⟨σ,ne,h⟩ : ∃ σ : ★(S.s → i.α), ☆((S.incl.submatrix σ id).det ≠ 0) ∧
      ☆(2 * ht (deck S F) ≤ ∑ j, wt (σ j)) := by transfer [ring]; exact ring
  have pick : ∀ j : S.deck.E, ∃ a : i.E, ☆(a = σ j) := by transfer; exact fun _ => ⟨_,rfl⟩
  choose p a using pick
  refine ⟨p,?_,?_⟩
  · have eq : (S.posts.map zReal).submatrix p id =
        asMat ℝ S.deck.E S.deck.E ✧((S.incl.submatrix σ id).map (Int.castRingHom ℝ)) := by
      ext j k
      rw [submatrix_apply,id_eq]
      unfold WeightSummand.posts zReal
      lin_transfer [a j]
      rintro rfl; simp
    rw [eq]
    lin_transfer [ne]
    intro ne
    rw [← abs_eq_max_neg]
    rw [show ((S.incl.submatrix σ id).map (Int.castRingHom ℝ)).det = ↑(S.incl.submatrix σ id).det from
      ((Int.castRingHom ℝ).map_det _).symm]
    exact_mod_cast (show 1 ≤ |(S.incl.submatrix σ id).det| by have := abs_pos.mpr ne; omega)
  rw [dp]
  have eq : (fun j => (w (p j) : ★ℤ)) =
      asVec ℤ S.deck.E ✧(fun j => wt (σ j)) := by
    funext j
    rw [show (w (p j) : ★ℤ) = _ from congrFun match_ (p j)]
    lin_transfer [a j]
    rintro rfl; rfl
  apply (Int.cast_le (R:=★ℤ)).mp
  rw [Int.cast_mul, ‡(asFlt_ht ℂ) _ _ ?_ ?_, Int.cast_sum, eq]
  · lin_transfer [h]; exact id
  · transfer [anti]
    exact fun _ _ h _ hv => anti h hv
  · rw [←dp]
    exact good_of_fits (fits.preimage (‡posts_inj S))

lemma lone_small : ∀ᵂ M, ∀ [BandRules M] (i : Ix) (v : iVec ℤ i.E) {k},
    Subpower k ☆(‖v‖) → MaxEntry (Subpower k) ((lone _ v).map zReal) := by
  eventually M =>
  intro _ i v k h j b
  apply h.of_le
  rw [Availability.abv_self]
  unfold lone zReal
  lin_transfer
  rw [← abs_eq_max_neg]
  exact norm_le_pi_norm v j

lemma lone_low : ∀ᵂ M, ∀ [BandRules M] (i : Ix) (v : iVec ℤ i.E)
    {w : i.E → ℤ} {wt : iVec ℤ i.E},
    (fun j => (w j : ★ℤ)) = asVec ℤ i.E wt →
    ☆(BelowThreshold wt v) → ∀ j b, (lone _ v).map zReal j b ≠ 0 → w j ≤ 0 := by
  eventually M =>
  intro _ i v w wt g h j b ne
  apply (Int.cast_le (R:=★ℤ)).mp
  rw [show (w j : ★ℤ) = _ from congrFun g j]
  unfold lone zReal at ne
  lin_transfer [h,ne]
  intro h n; exact h _ (by contrapose! n; simp [sole,n])

lemma lone_leans : ∀ᵂ M, ∀ [BandRules M] (i : Ix) [Finite i.E]
    (F : iFlt ℂ i.E) (v : iVec ℤ i.E) (y : iVec ℂ i.E) {k},
    Huge k → ☆(y ∈ F 0) → Surf k ☆(dist (Int.cast ∘ v) y) →
    ApproxFlag k (asFlt ℂ i.E F) (sea (lone i v)) := by
  eventually M =>
  intro _ i _ F v y k hk mem small
  have : Giant k := ⟨hk⟩
  unfold sea lone zReal cxMap
  apply leans_of_near (y := asMat ℂ i.E Unit ✧(sole y))
  · lin_transfer [mem]
    simp only [Int.cast_zero]; exact id
  · intro j b
    apply small.mono
    rw [Availability.abv_cnorm]
    lin_transfer
    rw [dist_comm,dist_eq_norm]
    exact norm_le_pi_norm (y - Int.cast ∘ v) j
  · intro j
    rw [Availability.abv_cnorm]
    lin_transfer
    simp [sole]
    intro ne
    exact_mod_cast (show 1 ≤ |v j| by have := abs_pos.mpr ne; omega)

abbrev WeightSummand.row [M : World] [Arith M] {i : Ix} (S : WeightSummand i) :=
  (asMat ℤ S.deck.E i.E ✧S.coord).map zReal

lemma posts_back : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (S : WeightSummand i),
    S.row * S.posts.map zReal = 1 := by
  eventually M =>
  intro i _ S
  unfold WeightSummand.row WeightSummand.posts zReal
  lin_transfer
  exact read_post S ℝ

lemma cheap_of_small : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (S : WeightSummand i)
    [Finite S.deck.E] {A : ★ℕ} {k}, ☆(OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.SmallBasis S A) →
    Subpower k (A : ★ℝ) → Cheap k S.posts := by
  eventually M =>
  intro i _ S _ A k small cheap
  refine ⟨ComparisonGauge.unit.mpr ?_, S.row, ‡posts_back S, ComparisonGauge.unit.mpr ?_⟩
  · intro j b
    apply cheap.of_le
    rw [Availability.abv_self]
    unfold WeightSummand.posts zReal
    lin_transfer [small]
    intro h; rw [← abs_eq_max_neg]
    simpa using (Nat.cast_le (α:=ℝ)).mpr (h.incl j b)
  · intro j b
    apply cheap.of_le
    rw [Availability.abv_self]
    unfold WeightSummand.row zReal
    lin_transfer [small]
    intro h; rw [← abs_eq_max_neg]
    simpa using (Nat.cast_le (α:=ℝ)).mpr (h.coord j b)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate

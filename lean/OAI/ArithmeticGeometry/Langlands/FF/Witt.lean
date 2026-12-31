module

public import OAI.ArithmeticGeometry.Langlands.FF.B.Basic
public import OAI.NumberTheory.Langlands.Witt.Bounded.Gauss

/-!
# Embedding Witt vectors in annulus rings

The interface `[WittData]` provides representations of the annulus rings
as completions of rings of bounded Laurent-Witt vectors for Gauss norms.
This file provides the maps, the Gauss norm formulas and density; see
`B.WittMaps` for compatibility with the various other maps.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open Filter Topology

open NumberTheory.Langlands.Witt

section Base

variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I : Region}

variable (p R I) in
/-- The bounded subring. In plus regions restrict to Laurent expansions
over the unit ball. -/
def base : Subalgebra ℚ_[p] (Bounded p R) :=
  ⨅ _ : I.plus, (IsScalarTower.toAlgHom ℚ_[p] (Laurent p (unitBall R)) (Bounded p R)).range

lemma mem_base {x : Bounded p R} :
    x ∈ base p R I ↔ (I.plus → ∀ i, ‖x.digit i‖ ≤ 1) := by
  rw [base, Algebra.mem_iInf, ← Bounded.exists_of_iff]
  rfl

lemma of_mem_base (x : Laurent p (unitBall R)) : Bounded.of x ∈ base p R I :=
  mem_base.mpr (fun _ => (Bounded.exists_of_iff _).mp ⟨x, rfl⟩)

lemma teich_mem_base (x : R) (hx : I.plus → ‖x‖ ≤ 1) :
    Bounded.teich p x ∈ base p R I := mem_base.mpr (fun h i => by
  rw [Bounded.digit_teich]
  split
  · exact hx h
  · simp)

variable (p I) in
def base.teich (x : R) (hx : I.plus → ‖x‖ ≤ 1) : base p R I :=
  ⟨_, teich_mem_base x hx⟩

variable (p R I) in
def base.ofLaurent : Laurent p (unitBall R) →ₐ[ℚ_[p]] base p R I :=
  (IsScalarTower.toAlgHom ..).codRestrict _ of_mem_base

end Base

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I : Region}
open B

variable (p R I) in
structure WittMap where
  embed : base p R I →ₐ[ℚ_[p]] B p R I
  gauss_embed {s : ℝ} (hs : s ∈ I) (x) :
    gauss s (embed x) = x.val.gauss s
  embed_teich (x hx) : embed (base.teich p I x hx) = teich p I x

/-- Global data of maps from the appropriate Witt subrings. -/
class WittData [Theory] where
  atRegion (p : ℕ) [Fact p.Prime]
    (R : Type) [NormedCommRing R] [NormOneClass R] [NormPowClass R]
      [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
    (I : Region) : WittMap p R I

namespace B

variable [WittData]

variable (p R I) in
def embed : base p R I →ₐ[ℚ_[p]] B p R I :=
  (WittData.atRegion p R I).embed

lemma gauss_embed {s : ℝ} (hs : s ∈ I) (x : base p R I) :
    gauss s (embed p R I x) = x.val.gauss s :=
  (WittData.atRegion ..).gauss_embed hs x

@[simp] lemma embed_teich (x : R) (hx : I.plus → ‖x‖ ≤ 1) :
    embed p R I (base.teich p I x hx) = teich p I x :=
  (WittData.atRegion ..).embed_teich x hx

lemma embed_injective : Function.Injective (embed p R I) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext ?_
  obtain ⟨s, hs⟩ := I.nonempty
  by_contra h
  have := Bounded.gauss_pos (I.pos hs) x.val h
  rw [← gauss_embed hs, hx, gauss_zero] at this
  exact lt_irrefl _ this

lemma denseRange_embed : DenseRange (embed p R I) := by
  refine dense_teich.mono ?_
  change Submodule.span _ _ ≤ (embed p R I).range.toSubmodule
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, embed_teich x hx⟩

section

variable (p R I) in
/-- Map from Laurent-Witt vectors of the unit ball. -/
def ofLaurent : Laurent p (unitBall R) →ₐ[ℚ_[p]] B p R I :=
  (embed p R I).comp (base.ofLaurent ..)

lemma gauss_ofLaurent {s : ℝ} (hs : s ∈ I) (x : Laurent p (unitBall R)) :
    gauss s (ofLaurent p R I x) = (Bounded.of x).gauss s :=
  gauss_embed hs (base.ofLaurent p R I x)

lemma gauss_ofLaurent_le_iff {s : ℝ} (hs : s ∈ I) (x : Laurent p (unitBall R)) (c : ℝ) :
    gauss s (ofLaurent p R I x) ≤ c ↔ ∀ i : ℤ, (p : ℝ)^(-i) * ‖x.digit i‖ ^ s ≤ c := by
  rw [gauss_ofLaurent hs]
  trans ∀ i, (Bounded.of x).weight s i ≤ c
  · exact ⟨fun h i => (Bounded.weight_le_gauss (I.pos hs) _ i).trans h, Bounded.gauss_le⟩
  · simp only [Bounded.weight, Bounded.digit_of]; rfl

lemma ofLaurent_injective : Function.Injective (ofLaurent p R I) := by
  intro x y h
  have e : base.ofLaurent p R I x = base.ofLaurent p R I y := embed_injective h
  exact Bounded.of_injective (congrArg Subtype.val e)

@[simp] lemma ofLaurent_teich (x : unitBall R) :
    ofLaurent p R I (Laurent.teich p x) = teich p I x.val := by
  unfold ofLaurent
  rw [AlgHom.comp_apply, ← embed_teich x.val (fun _ => x.2)]
  exact congrArg _ (Subtype.ext (Bounded.of_teich x))

lemma denseRange_ofLaurent (h : I.plus) : DenseRange (ofLaurent p R I) := by
  refine denseRange_embed.mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := (Bounded.exists_of_iff _).mpr (mem_base.mp x.2 h)
  exact ⟨y, congrArg (embed p R I) (Subtype.ext hy : base.ofLaurent p R I y = x)⟩

end

section

variable (p R I) in
/-- Map from integral Witt vectors of the unit ball. -/
def ofWitt : WittVector p (unitBall R) →+* B p R I :=
  (ofLaurent p R I).toRingHom.comp Laurent.of

@[simp] lemma ofLaurent_of (x : WittVector p (unitBall R)) :
    ofLaurent p R I (Laurent.of x) = ofWitt p R I x := rfl

@[simp] lemma ofWitt_teichmuller (x : unitBall R) :
    ofWitt p R I (WittVector.teichmuller p x) = teich p I x.val :=
  ofLaurent_teich x

@[simp] lemma ofWitt_algebraMap (x : ℤ_[p]) :
    ofWitt p R I (algebraMap _ _ x) = algebraMap ℚ_[p] _ x := by
  rw [← ofLaurent_of, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply _
    ℚ_[p], AlgHom.commutes]
  rfl

lemma ofWitt_injective : Function.Injective (ofWitt p R I) :=
  ofLaurent_injective.comp Laurent.of_injective

lemma gauss_ofWitt_le_iff {s : ℝ} (hs : s ∈ I) (x : WittVector p (unitBall R)) (c : ℝ) :
    gauss s (ofWitt p R I x) ≤ c ↔
      ∀ n : ℕ, ((p : ℝ)⁻¹)^n * ‖x.digit n‖ ^ s ≤ c := by
  rw [← ofLaurent_of, gauss_ofLaurent_le_iff hs]
  refine ⟨fun h n => ?_, fun h i => ?_⟩
  · simpa only [Laurent.digit_of_nat, zpow_neg, zpow_natCast, inv_pow] using h n
  by_cases hi : i < 0
  · rw [Laurent.digit_of_neg x hi, norm_zero, Real.zero_rpow (I.pos hs).ne', mul_zero]
    refine le_trans ?_ (h 0)
    positivity
  rw [← Int.toNat_of_nonneg (not_lt.mp hi), zpow_neg, zpow_natCast, Laurent.digit_of_nat,
    ← inv_pow]
  exact h _

lemma gauss_ofWitt_le {s : ℝ} (hs : s ∈ I) (x : WittVector p (unitBall R)) :
    gauss s (ofWitt p R I x) ≤ 1 := by
  refine (gauss_ofWitt_le_iff hs _ _).mpr fun n => (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) ?_).trans (Real.rpow_le_one (norm_nonneg _) (x.digit n).2 (I.pos hs).le)
  exact pow_le_one₀ (inv_nonneg.mpr (p_pos p).le) (inv_le_one_of_one_le₀
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))

lemma norm_ofWitt_le [I.IsBounded] (x : WittVector p (unitBall R)) :
    ‖ofWitt p R I x‖ ≤ 1 :=
  (norm_le_iff ..).mpr fun _ hs => gauss_ofWitt_le hs _

end

section

variable (p R) in
/-- In regions without the plus condition, map from all bounded Laurent-Witt vectors. -/
def ofBounded (h : ¬ I.plus) : Bounded p R →ₐ[ℚ_[p]] B p R I :=
  (embed p R I).comp ((AlgHom.id ..).codRestrict _ fun _ => mem_base.mpr
    (fun hp => (h hp).elim))

lemma ofBounded_val (h : ¬ I.plus) (x : base p R I) :
    ofBounded p R h x.val = embed p R I x := rfl

variable {h : ¬ I.plus}

@[simp] lemma ofBounded_teich (x : R) :
    ofBounded p R h (Bounded.teich p x) = teich p I x :=
  embed_teich x (fun hp => (h hp).elim)

@[simp] lemma ofBounded_of (x : Laurent p (unitBall R)) :
    ofBounded p R h (Bounded.of x) = ofLaurent p R I x := rfl

lemma gauss_ofBounded {s : ℝ} (hs : s ∈ I) (x : Bounded p R) :
    gauss s (ofBounded p R h x) = x.gauss s :=
  gauss_embed hs ⟨x, mem_base.mpr fun hp => (h hp).elim⟩

lemma denseRange_ofBounded (h : ¬ I.plus) : DenseRange (ofBounded p R h) := by
  refine denseRange_embed.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.val, rfl⟩

lemma ofBounded_injective (h : ¬ I.plus) : Function.Injective (ofBounded p R h) := by
  intro x y he
  unfold ofBounded at he
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at he
  exact congrArg Subtype.val (embed_injective he)

end

lemma hasSum_embed (x : base p R I) :
    HasSum (fun i : ℤ => (p : ℚ_[p])^i • teich p I (x.val.digit i)) (embed p R I x) := by
  let f (i : ℤ) : base p R I := (p : ℚ_[p])^i •
    base.teich p I (x.val.digit i) (fun h => mem_base.mp x.2 h i)
  have : HasSum (fun i => embed p R I (f i)) (embed p R I x) := by
    refine (tendsto_iff _).mpr fun s hs => ?_
    have he (S : Finset ℤ) :
        gauss s ((∑ i ∈ S, embed p R I (f i)) - embed p R I x) =
          (x.val - ∑ i ∈ S, (f i).val).gauss s := by
      rw [← map_sum, ← gauss_neg, neg_sub, ← map_sub, gauss_embed hs]
      simp
    simp only [he]
    exact Bounded.tendsto_sum_digit (I.pos hs) x.val
  simpa only [f, map_smul, embed_teich] using this

lemma hasSum_ofBounded (h : ¬ I.plus) (x : Bounded p R) :
    HasSum (fun i : ℤ => (p : ℚ_[p])^i • teich p I (x.digit i)) (ofBounded p R h x) :=
  hasSum_embed ⟨x, mem_base.mpr fun hp => (h hp).elim⟩

lemma hasSum_ofLaurent (x : Laurent p (unitBall R)) :
    HasSum (fun i : ℤ => (p : ℚ_[p])^i • teich p I (x.digit i).val) (ofLaurent p R I x) := by
  have hv : (base.ofLaurent p R I x).val = Bounded.of x := rfl
  simpa only [hv, Bounded.digit_of, ofLaurent, AlgHom.comp_apply] using
    hasSum_embed (base.ofLaurent p R I x)

lemma hasSum_ofWitt (x : WittVector p (unitBall R)) :
    HasSum (fun n : ℕ => (p : ℚ_[p])^n • teich p I (x.digit n).val) (ofWitt p R I x) := by
  have h := (show Function.Injective (fun n : ℕ => (n : ℤ)) from Int.ofNat_injective)
  have := (h.hasSum_iff ?_).mpr (hasSum_ofLaurent (I := I) (Laurent.of x))
  · simpa only [Function.comp_def, Laurent.digit_of_nat, zpow_natCast, ofLaurent_of] using this
  · intro i hi
    have hi' : i < 0 := by
      by_contra! he
      exact hi ⟨i.toNat, Int.toNat_of_nonneg he⟩
    rw [Laurent.digit_of_neg x hi']
    simp

end B
end OAI.ArithmeticGeometry.Langlands.FF

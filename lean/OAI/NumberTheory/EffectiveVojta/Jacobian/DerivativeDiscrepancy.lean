module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.ShortRows
import OAI.NumberTheory.EffectiveVojta.Jacobian.BasePowers
import OAI.NumberTheory.EffectiveVojta.Jacobian.DerivativeIdealIdentity
import OAI.NumberTheory.EffectiveVojta.Jacobian.WittJets
import OAI.NumberTheory.ABC.Witt.JetBasic
import OAI.NumberTheory.ABC.Witt.WeightsSubst
import OAI.NumberTheory.Transcendence.PolyAction.Coords
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Pairing the elimination identity with short rows

For any finite set of labels, arbitrarily large primes admit an identity
relating a base polynomial of low degree to invariant derivatives of the seed.
Pairing its coefficients with a short row ensures nonvanishing at the target.
On jets at the chosen labels this pairing multiplies the base polynomial by
a row-dependent factor modulo `θ^L * d`. The derivative terms supply the
remaining discrepancy.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open Preparation OAI.NumberTheory.ABC.Witt MvPolynomial Filter
open OAI.NumberTheory.Transcendence.PolyAction

variable {A D κ H c B K : ℝ}

section
variable (S : SeedData A D κ H c)
variable {p : ℕ}

local notation "R" => WP (Vars' S) S.s (ZMod p)
local notation "Q" => lastWeight p S.s
local notation "X'" => basePower p S.s (ι := Vars' S)
local notation "baseArgs" => X' ∘ seed S ∘ S.project

/-! ## Pairing -/

/-- Pair a coefficient vector with the base powers in a row of variables. -/
private def pair (a : M S → ZMod p) (f : M S → Vars' S) : R :=
  ∑ j, C (a j) * X' (f j)

private lemma deg_pair (a : M S → ZMod p) (f : M S → Vars' S) (hB : 1 ≤ B) :
    Deg (wt p) (B * Q) (pair S a f) :=
  Deg.sum fun _ _ => ((deg_basePower _ _ _).mono
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hB)).C_mul _

private lemma short_pair (t : Target S B K) (a : M S → ZMod p) (i : M S) :
    Deg (scaledWt p (sizes H t.z)) ((t.T - 1 / B) * Q) (pair S a (v S i)) := by
  refine Deg.sum fun j _ => ((deg_basePower_of_weight _ _ _ _).mono ?_).C_mul _
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa [scaledWt, wt] using t.short i j

variable [Fact p.Prime]

open scoped Classical in
-- For a nonzero vector, some pairing is nonzero at the target.
private lemma choose_row (t : Target S B K) (h : ((mat S t.z).det : ZMod p) ≠ 0)
    (a : M S → ZMod p) (ha : a ≠ 0) :
    ∃ i, waeval (center p S.s t.z) (pair S a (v S i)) ≠ 0 := by
  rw [Int.cast_det] at h
  by_contra! hall
  refine ha (Matrix.eq_zero_of_mulVec_eq_zero h (funext fun i => ?_))
  rw [Matrix.mulVec, dotProduct_comm]
  simpa [pair, eval_basePower, dotProduct, mat] using hall i

-- The row equations of labels read off as jet congruences since the base powers have
-- constant jets.
private lemma jet_entry {L : ℕ} {z : Vars' S → ℤ} (hz : label S L z) (i j : M S) :
    Jet (center p S.s z) (Q / 2) (X' (v S i j))
      (X' (u S i) * (X' (seed S S.b) * evalVec _ baseArgs j) +
        X' none ^ L * X' (seed S S.d) * X' (w S i j)) := by
  have h := jet_basePower p S.s z
  refine (h _).trans (Jet.symm ?_)
  rw [hz.2 i j, atom, Pi.smul_apply, smul_eq_mul, evalVec_prod, evalVec_prod]
  push_cast
  refine ((h _).mul ((h _).mul ?_)).add ((((h _).pow _).mul (h _)).mul (h _))
  exact Jet.prod fun _ _ => (h _).pow _

-- Hence the pairing with a short row accesses the base polynomial having those
-- coefficients, up to the auxiliary factors and a multiple of the prescribed factor.
private lemma jet_pair {L : ℕ} {z : Vars' S → ℤ} (hz : label S L z)
    (a : M S → ZMod p) (i : M S) :
    Jet (center p S.s z) (Q / 2) (pair S a (v S i))
      (X' none ^ L * X' (seed S S.d) * pair S a (w S i) +
        X' (u S i) * X' (seed S S.b) * aeval baseArgs (fromCoeffs a)) := by
  unfold pair
  rw [aeval_fromCoeffs, algebraMap_eq, dotProduct, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Jet.sum fun j _ => ((jet_entry S hz i j).mul_left _).trans (Jet.of_eq ?_)
  rw [mul_add, add_comm]
  congr 1
  · exact mul_left_comm ..
  · rw [← mul_assoc (X' _)]
    exact mul_left_comm ..

/-! ## Bringing in the seed jet properties -/

private def inc : WP S.τ S.s (ZMod p) →ₐ[ZMod p] R :=
  rename (Prod.map (seed S ∘ S.project) id)

private lemma inc_aeval (g : MvPolynomial S.τ (ZMod p)) :
    inc S (aeval (basePower p S.s) g) = aeval baseArgs g := by
  rw [comp_aeval_apply]
  simp only [inc, basePower, map_pow, rename_X]
  rfl

variable (h : Setup A D κ H c B K) (t : Target S B K)
variable (F : Finset (Vars' S → ℤ)) (f : WP S.τ S.s (ZMod p))
    (hf : SeedPolynomial A S.project (sizes H S.z₀) S.b S.d
      (F.image fun z => z ∘ seed S) f)
include h hf

local notation "b'" => seed S S.b
local notation "d'" => seed S S.d

private lemma import_jet (α : S.τ × Fin S.s →₀ ℕ)
    (hα : Finsupp.weight (wt p) α ≤ Q / 4) :
    ∃ Y Z : R, Deg (wt p) (B * Q) Y ∧ Deg (wt p) (B * Q) Z ∧
      Deg (scaledWt p (sizes H t.z)) ((sizes H t.z d' - 1 / B) * Q) Y ∧
      ∀ z ∈ F,
        Jet (center p S.s z) (Q / 2) (X' b' * inc S (invDeriv p α f)) Y ∧
        Jet (center p S.s z) (Q / 2) Y (X' d' * Z) := by
  obtain ⟨Y, Z, dY, dZ, low, jet⟩ := hf.2.2 α hα
  have advance := mul_le_mul_of_nonneg_right h.AB (Nat.cast_nonneg Q)
  refine ⟨rename (Prod.map (seed S) id) Y, rename (Prod.map (seed S) id) Z,
    (dY.mono advance).rename (fun _ => le_rfl), (dZ.mono advance).rename (fun _ => le_rfl),
    ?_, ?_⟩
  · rw [← t.old] at low
    exact (low.mono (mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl (one_div_le_one_div_of_le h.Apos h.AB))
      (Nat.cast_nonneg _))).rename (fun _ => le_rfl)
  · intro z hz
    obtain ⟨j, k⟩ := jet _ (Finset.mem_image_of_mem _ hz)
    have j' := Charts.jet_rename (seed S) (z := center p S.s z) j
    have k' := Charts.jet_rename (seed S) (z := center p S.s z) k
    rw [map_mul, map_pow, rename_X, rename_rename] at j'
    rw [map_mul, map_pow, rename_X] at k'
    exact ⟨j', k'⟩

/-! ## Constructing the discrepancy -/

open scoped Classical in
private lemma discrepancy (hp : cut A < p)
    (det : ((mat S t.z).det : ZMod p) ≠ 0)
    (hF : ∀ z ∈ F, label S t.L z) :
    HasDiscrepancy p S.s B t.T H (.inl S.d) t.L t.z F := by
  -- Elimination
  obtain ⟨g, ng, dg, I, r, bounds, eqn⟩ := Elimination.identity A
    (le_trans (by norm_num) h.hA) S.τ S.cardτ S.s S.hs' p hp f hf.1
    (by rw [← lastWeight_cast]; exact hf.2.1)
  change aeval (basePower p S.s) g = _ at eqn
  rw [← lastWeight_cast] at bounds
  let a : M S → ZMod p := coeffVec _ g
  have ag : fromCoeffs a = g := fromCoeffs_coeffVec (Nat.le_floor dg)
  have na : a ≠ 0 := fun ha => ng (by rw [← ag, ha, map_zero])
  -- Pairing
  obtain ⟨i, hi⟩ := choose_row S t det a na
  let m (α : I) := X' (u S i) * inc S (r α)
  choose Y Z dY dZ low jet using fun α : I =>
    import_jet S h t F f hf α (bounds α α.property).1
  refine ⟨I, inferInstance, pair S a (v S i), pair S a (w S i), m, Y, Z,
    deg_pair S a _ h.oneB, deg_pair S a _ h.oneB, ?_, dY, dZ, short_pair S t a i,
    low, hi, ?_⟩
  · intro α
    have hr : Deg (wt p) (cut A * Q) (inc S (r α)) :=
      (bounds α α.property).2.rename fun _ => le_rfl
    refine ((deg_basePower _ _ _).mul hr).mono ?_
    rw [add_comm, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right h.cutB (Nat.cast_nonneg _)
  · intro z hz
    refine ⟨(jet_pair S (hF z hz) a i).trans ((Jet.refl _).add ?_),
      fun α => (jet α z hz).2⟩
    -- Use the elimination identity, then replace derivatives on jets.
    rw [ag, ← inc_aeval, eqn, ← Finset.sum_attach, map_sum, Finset.mul_sum]
    refine Jet.sum fun α _ => ?_
    rw [map_mul, mul_mul_mul_comm]
    exact (jet α z hz).1.mul_left _

end

/-- Augment the seed with short rows and a controlled jet discrepancy. -/
public theorem augment (h : Setup A D κ H c B K) (S : SeedData A D κ H c) :
    Nonempty (Augmented B K H) := by
  obtain ⟨t⟩ := target S h
  refine ⟨{
    s := S.s
    hs := S.hs
    hs' := S.hs'.trans h.AB
    ι := Vars S
    card := h.card_vars S
    label := label S t.L
    z₀ := t.z
    good := t.good
    small := t.small
    base := t.base
    d := .inl S.d
    L := t.L
    T := t.T
    hT := t.hT
    hT' := t.hT'
    value := t.value
    e := S.e
    e_ne := S.e_ne
    e_le := S.e_le.trans (Real.exp_monotone (mul_le_mul_of_nonneg_right h.AB h.Hpos.le))
    lift := lift S h t
    jets := ?_
  }⟩
  intro F hF
  have large : ∀ᶠ p : ℕ in atTop, cut A < p :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have good : ∀ x ∈ (F.image fun z => z ∘ seed S), S.label x := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact (hF z hz).1
  refine ((S.jets _ good).and_eventually (large.and (eventually_cast_ne t.det))).mono ?_
  rintro p ⟨⟨inst, f, hf⟩, hp, det⟩
  exact ⟨inst, discrepancy S h t F f hf hp det hF⟩

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

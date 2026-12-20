module

public import OAI.NumberTheory.BSD.C10.Match.Blocks
public import OAI.NumberTheory.BSD.C10.Match.Layout

/-!
# Layout numerical data

With `tiny` the mass of one pair and `q` the one-pair mean form,
the expected volume of each sector is the `weight`,
and expected sector mean form is `Ribbon.mu q`.
Second variations pulled back accordingly define a raw error term
(on subtracting the contraction).

This file proves the formulas for these quantities when the
ribbon pairings and sector weights fit a fixed `Schedule`.

Unlike the probabilities in the schedule, the weights used here are
never renormalized. The overall mass need not be one or even positive
(consider zero columns).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10
open QHerm
open scoped Quaternion Matrix

variable {L : ShaFiniteness.Stage} [L.Tensor] {D E : L.Obj}
    {I R P : Type} [Fintype I] [Fintype R] [Fintype P] [DecidableEq P]

def Ribbon.mu (d : Ribbon D E P I) (q : QHerm Bool) : QHerm I :=
  blocks d.order.symm (fun _ => q)

def Ribbon.hess (d : Ribbon D E P I) (p : Patch) : Biform I :=
  Biform.liftSub d.order (p.hess P)

namespace Layout
variable (d : Layout D E R P I)

/-- Weight (expected volume) of a sector. -/
def weight (tiny : ℝ) (r : R) : ℝ :=
  tiny ^ Fintype.card P * (d.piece r).vol

def mass (tiny : ℝ) : ℝ :=
  ∑ r, d.weight tiny r

/-- Expected total form before centering. -/
def form (tiny : ℝ) (q : QHerm Bool) : QHerm I :=
  ∑ r, d.weight tiny r • (d.ribbon r).mu q

def hess (tiny : ℝ) (p : Patch) : Biform I :=
  ∑ r, d.weight tiny r • (d.ribbon r).hess p

def raw (tiny : ℝ) (p : Patch) (a : ℝ) (G : QHerm I) : Biform I :=
  d.hess tiny p - d.mass tiny • contract a G

/-- A Form giving the correct expected total on multiplying by mass;
for zero mass we allow any form in the indicated range. -/
structure Center [DecidableEq I] (tiny : ℝ) (q : QHerm Bool) (a : ℝ) (G : QHerm I) : Prop where
  eq : d.form tiny q = d.mass tiny • G
  nonneg : 0 ≤ G
  le : G ≤ a • 1

/-- Matching the letter of a schedule, total one. -/
structure LetterFit (d : Layout D E R P (P × Bool)) (tiny : ℝ) (S : Schedule P R) : Prop where
  order : ∀ r, (d.ribbon r).order = S.reordering r
  weight : ∀ r, d.weight tiny r = S.wt.weight r

variable {idx : Type} [Fintype idx] [DecidableEq idx]

/-- Matching a word from a schedule, with scalar multiplicity. -/
structure WordFit (d : Layout D E (idx → R) (idx × P) I)
    (tiny : ℝ) (S : Schedule P R) (e : I ≃ idx × P × Bool) (d₀ : ℝ) : Prop where
  order : ∀ α, (d.ribbon α).order = S.matched e α
  weight : ∀ α, d.weight tiny α = d₀ * (S.law idx).weight α

private lemma sum_weights {R : Type} [Fintype R] (w : StrongArtin.Marked.Law R) :
    ∑ r, w.weight r = 1 := by
  have h := w.avg_const (1 : ℝ)
  rw [w.avg_univ] at h
  simpa using h

variable {tiny a : ℝ} {q : QHerm Bool} {S : Schedule P R}

namespace LetterFit
variable {d : Layout D E R P (P × Bool)} (h : d.LetterFit tiny S)
include h

omit [DecidableEq P] in
lemma mass : d.mass tiny = 1 := by
  simp_rw [Layout.mass, h.weight]
  exact sum_weights _

omit [Fintype R] in
lemma mu (q : QHerm Bool) (r : R) : (d.ribbon r).mu q = S.mu q r := by
  rw [Ribbon.mu, h.order]
  rfl

lemma form (q : QHerm Bool) : d.form tiny q = S.center q := by
  simp_rw [Layout.form, h.weight, h.mu]
  exact (S.wt.avg_univ _).symm

lemma center (hq : 0 ≤ q) (hle : q ≤ a • 1) :
    d.Center tiny q a (S.center q) :=
  ⟨by rw [h.form, h.mass, one_smul], S.center_nonneg hq, S.center_le hle⟩

end LetterFit

namespace WordFit
variable {d : Layout D E (idx → R) (idx × P) I}
    {e : I ≃ idx × P × Bool} {d₀ : ℝ} (h : d.WordFit tiny S e d₀)
include h

omit [Fintype I] [DecidableEq P] in
lemma mass : d.mass tiny = d₀ := by
  simp_rw [Layout.mass, h.weight, ← Finset.mul_sum]
  rw [sum_weights, mul_one]

omit [Fintype R] [Fintype I] in
lemma mu (q : QHerm Bool) (α : idx → R) :
    (d.ribbon α).mu q = S.wordMu q e α := by
  rw [Ribbon.mu, h.order, S.wordMu_matched]

omit [Fintype I] in
lemma form (q : QHerm Bool) : d.form tiny q = d₀ • S.wordCenter q e := by
  simp_rw [Layout.form, h.weight, h.mu, mul_smul, ← Finset.smul_sum]
  rw [← S.avg_wordMu, StrongArtin.Marked.Law.avg_univ]

lemma center [DecidableEq I] (hq : 0 ≤ q) (hle : q ≤ a • 1) :
    d.Center tiny q a (S.wordCenter q e) :=
  ⟨by rw [h.form, h.mass], S.wordCenter_nonneg e hq, S.wordCenter_le e hle⟩

lemma raw (p : Patch) (a : ℝ) :
    d.raw tiny p a (S.wordCenter p.q e) = d₀ • p.raw a S e := by
  simp_rw [Layout.raw, Layout.hess, Patch.raw, h.mass, h.weight, Ribbon.hess, h.order,
    mul_smul, ← Finset.smul_sum]
  rw [StrongArtin.Marked.Law.avg_univ]
  exact (smul_sub d₀ _ (contract a (S.wordCenter p.q e))).symm

end WordFit
end Layout
end OAI.NumberTheory.BSD.C10

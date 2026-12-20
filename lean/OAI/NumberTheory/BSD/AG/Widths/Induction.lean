module

public import OAI.NumberTheory.BSD.AG.Widths.Basic
import OAI.NumberTheory.BSD.AG.FMat.PDLift
import OAI.NumberTheory.BSD.AG.Widths.Square
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Small-step induction across positive semidefinite intervals

Used e.g. for pencils of markers: widths can be joined by a chain
of steps by squares; these steps may have to be sufficiently small
(e.g. to stay in an open tail one step *before* each step).
-/

noncomputable section
set_option autoImplicit false
open scoped ComplexOrder
open Filter Topology

namespace OAI.NumberTheory.BSD.GoodWidthIn

variable {J : Scope} {A B D : Width} {p : Width → Prop}

/-- A propagation step by A, within the interval [0,D]. -/
private def Propagate (J : Scope) (p : Width → Prop) (D A : Width) : Prop :=
  ∀ X, GoodWidthIn J X → 0 ≤ X → X + A ≤ D → p X → p (X + A)

private lemma prop_zero : Propagate J p D 0 := by
  intro X _ _ _ hx
  simpa using hx

private lemma prop_add (ha : GoodWidthIn J A) (na : 0 ≤ A) (pa : Propagate J p D A)
    (nb : 0 ≤ B) (pb : Propagate J p D B) : Propagate J p D (A+B) := by
  intro X gx nx l hx
  rw [← add_assoc] at l ⊢
  exact pb _ (gx.add ha) (add_nonneg nx na) l
    (pa X gx nx (le_trans (le_add_of_nonneg_right nb) l) hx)

private lemma prop_nsmul (ha : GoodWidthIn J A) (na : 0 ≤ A) (pa : Propagate J p D A)
    (n : ℕ) : Propagate J p D (n • A) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact prop_zero
  | succ n ih =>
    rw [succ_nsmul, add_comm]
    exact prop_add ha na pa (nsmul_nonneg na _) ih

private lemma prop_of_small (ha : GoodWidthIn J A) (na : 0 ≤ A) (hJ : AllDiv J)
    (step : ∀ᶠ t : ℚ in 𝓝[>] 0, Propagate J p D (t • A)) :
    Propagate J p D A := by
  have tl : Tendsto (fun n : ℕ => (n : ℚ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hp⟩ := ((eventually_gt_atTop (0 : ℕ)).and (tl.eventually step)).exists
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have nn : 0 ≤ (n : ℚ)⁻¹ • A := by
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact smul_nonneg (by positivity) na
  have := prop_nsmul (ha.qsmul hJ _) nn hp n
  rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hn'.ne'] at this

open FMat

/-- Propagate a predicate from zero to any PSD width, in sufficiently
small square steps. The step rule only has to work within the interval.
The required smallness may depend on the direction of the step but is
uniform in the starting point of the step. -/
public theorem induct_nonneg_local (gd : GoodWidthIn J D) (nn : 0 ≤ D) (hJ : AllDiv J)
    (base : p 0)
    (step : ∀ c x, GoodRowIn J c x →
      ∀ᶠ t : ℚ in 𝓝[>] 0, ∀ X, GoodWidthIn J X → 0 ≤ X → X + t • outer x ≤ D →
        p X → p (X + t • outer x)) :
    p D := by
  suffices h : Propagate J p D D by
    simpa using h 0 .zero le_rfl (zero_add D).le base
  apply gd.psd_induction nn (P := Propagate J p D)
  · exact prop_zero
  · intro A B ha na pa _ nb pb
    exact prop_add ha na pa nb pb
  · intro i hi ho
    simp [hJ hi] at ho
  · intro c x gx
    exact prop_of_small gx.outer (outer_nonneg _) hJ (step c x gx)

public lemma pd_perturb (g : GoodWidthIn J A) (hb : B.PD J) :
    ∀ᶠ t : ℚ in 𝓝 0, (B + t • A).PD J := by
  have hc : Continuous (fun t : ℚ => (t : ℝ)) := by fun_prop
  have ht : Tendsto (fun t : ℚ => (t : ℝ)) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
  simpa only [Rat.cast_smul_eq_qsmul] using ht.eventually (hb.perturb g.2 g.1.herm)

public lemma upper_sandwich (g : GoodWidthIn J A) :
    ∀ᶠ n : ℕ in atTop, (n • projW J - A).PD J := by
  simpa only [Nat.cast_smul_eq_nsmul, add_comm (-A), ← sub_eq_add_neg] using
    tendsto_natCast_atTop_atTop.eventually
      (PD.proj.eventually_add_big g.neg.2 g.neg.1.herm)

/-- Variant: in each step we may assume that a fixed PD reserve
remains PD after subtracting the step. -/
public theorem induct_nonneg (gd : GoodWidthIn J D) (nn : 0 ≤ D) (hb : B.PD J)
    (hJ : AllDiv J) (base : p 0)
    (step : ∀ X, GoodWidthIn J X → 0 ≤ X → ∀ c x, GoodRowIn J c x → ∀ a : ℚ,
      0 < a → (B - a • outer x).PD J → X + a • outer x ≤ D →
        p X → p (X + a • outer x)) :
    p D := by
  apply gd.induct_nonneg_local nn hJ base
  intro c x gx
  filter_upwards [self_mem_nhdsWithin,
    (gx.outer.neg.pd_perturb hb).filter_mono nhdsWithin_le_nhds]
    with t ht hp X g n
  exact step X g n c x gx t ht (by simpa only [sub_eq_add_neg, smul_neg] using hp)

end OAI.NumberTheory.BSD.GoodWidthIn

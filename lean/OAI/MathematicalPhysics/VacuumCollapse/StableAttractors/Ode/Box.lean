module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoxDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

-- internal

/-!
# Moving-box propagator lemmas

`BoxProp.of_mass`: combine a cheap **unweighted** Gronwall with a
weighted *integral* estimate (no weighted exponential). This works
when state widths toward the endpoint can grow but not shrink.

The proof uses loop erasure among components, or equivalently
last-exit Duhamel and induction on a principal minor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

public noncomputable section

set_option autoImplicit false

open Function Set MeasureTheory

variable {G : Gauge} {s t : ℋ ℝ} {b : ℋ (ℝ → ℝ)}

open Gauge

/-- Simple ordinary constant-width propagation, assuming a differential
inequality on the solution under consideration only. -/
theorem growth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (ℝ → E)} (f' : ℋ (ℝ → E)) (dt : ordinary.Dom (t - s) 1)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      Ev (HasDerivAt f (f' r) r) ∧ ordinary.Dom (f' r) ‖f r‖) :
    ordinary.Dom (f t) ‖f s‖ := /-impl-/ by
  have hd : Ev (∀ r ∈ uIcc s t, HasDerivAt f (f' r) r) :=
    Ev.forall_imp.mpr fun r hr => (h r hr).1
  obtain ⟨C, pos, hb⟩ := Dom.uniform_ordinary (x := f') (a := fun r => ‖f r‖)
    (fun r hr => (h r hr).2)
  obtain ⟨D, hD⟩ := dt
  refine ⟨Real.exp (C * D), ?_⟩
  evt [hd, hb, hD]
  have h := Ode.gronwall_const f (K := C)
    (fun r hr => ⟨_, hd r hr, by simpa using hb r hr⟩)
  rw [abs_norm]
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ pos.le)) (norm_nonneg _))
  simpa using hD

namespace Mass

theorem const {B : ℋ ℝ} (h : G.Dom ((t - s) * B) 1) :
    Mass G (fun _ => B) s t := /-impl-/ by
  refine ⟨Ev.all intervalIntegrable_const, h.abs_left.congr ?_⟩
  evt []
  simp [abs_mul]

theorem one (h : G.Dom (t - s) 1) :
    Mass G (fun _ => 1) s t := /-impl-/ by
  apply Mass.const
  simpa

theorem mono (h : Mass G b s t) {u r : ℋ ℝ}
    (hu : Ev (u ∈ uIcc s t)) (hr : Ev (r ∈ uIcc s t)) :
    Mass G b u r := /-impl-/ by
  refine ⟨?_, h.2.mono_left ?_⟩
  · evt [h.1, hu, hr] with h hu hr
    exact h.mono_set (uIcc_subset_uIcc hu hr)
  evt [h.1, hu, hr] with h hu hr
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => abs_nonneg _)),
    Real.norm_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  exact absInterval_mono h.norm (fun _ _ => norm_nonneg _) hu hr

theorem gauge (G' : Gauge) (h : Mass ordinary b s t) : Mass G' b s t := /-impl-/ by
  exact ⟨h.1, h.2.of_ordinary⟩

/-- Use L¹ mass as integration weight for estimates. -/
theorem dom_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Mass G b s t) {f : ℋ (ℝ → E)} {σ : ℋ ℝ}
    (hb : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → G.Dom (f r) (b r * σ)) :
    G.Dom (∫ r in s..t, f r) σ := /-impl-/ by
  obtain ⟨c, hc, he⟩ := Dom.uniform (p := (· ∈ uIcc s t)) (x := f) (a := fun r => b r * σ) hb
  apply ((hc.mul_real h.2).congr_right (Ev.all (one_mul 1))).apply
  evt [he, h.1] with he hi
  rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
  refine norm_integral_le_absInterval ((hi.norm.mul_const _).const_mul _) ?_
  intro r hr
  rw [← abs_mul]
  exact he.2 r hr

/-- Gronwall factor under an ordinary bounded-mass majorant. -/
theorem gronwall {f : ℋ (ℝ → ℝ)} (hb : Mass ordinary b s t)
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ordinary.Dom (f r) (b r)) :
    ordinary.Dom (Real.exp (∫ r in uIcc s t, f r)) 1 := /-impl-/ by
  have h : ordinary.Dom (∫ r in uIcc s t, f r) 1 := by
    refine (hb.dom_integral (σ := 1) (f := f) (by simpa)).mono_left ?_
    evt []
    rw [intervalIntegral.norm_integral_eq_norm_integral_uIoc, uIcc, uIoc,
      integral_Icc_eq_integral_Ioc]
  obtain ⟨a, ha⟩ := h.exists_cv
  exact Cv.dom ha.rexp

theorem exp (h : Mass ordinary b s t) :
    G.Dom (Real.exp (∫ r in uIcc s t, b r)) 1 := /-impl-/
  (h.gronwall (fun _ _ => Dom.refl)).of_ordinary

end Mass

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : ℋ (ℝ → E →L[ℝ] E)}

/-- Isotropic Gronwall. -/
theorem dom_prop [CompleteSpace E]
    (hA : Ev (Coeff A s t)) (hg : G.Dom (Real.exp (∫ r in uIcc s t, ‖A r‖)) 1)
    {u r : ℋ ℝ} (hu : Ev (u ∈ uIcc s t)) (hr : Ev (r ∈ uIcc s t)) :
    G.Dom (prop A u r) 1 := /-impl-/ by
  refine hg.mono_left ?_
  evt [hA, hu, hr]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (hA.mono hu hr).norm_le_exp.trans (Real.exp_le_exp.mpr
    (absInterval_mono hA.cont.norm.intervalIntegrable (fun _ _ => norm_nonneg _) hu hr))

/-- Ordinary bound for propagators with bounded-mass coefficient. -/
theorem Mass.dom_prop [CompleteSpace E] {w : ℋ (ℝ → ℝ)}
    (hw : Mass ordinary w s t) (ha : Ev (Coeff A s t))
    (hb : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → ordinary.Dom (A u) (w u))
    {u r : ℋ ℝ} (hu : Ev (u ∈ uIcc s t)) (hr : Ev (r ∈ uIcc s t)) :
    ordinary.Dom (prop A u r) 1 := /-impl-/
  Ode.dom_prop ha (hw.gronwall (fun _ hx => (hb _ hx).norm)) hu hr

theorem Mass.propSmall [CompleteSpace E] (h : Mass ordinary b s t)
    (ha : Ev (Coeff A s t))
    (hb : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → ordinary.Dom (A u) (b u)) :
    PropSmall G A s t := /-impl-/
  fun _ hr _ hu => (h.dom_prop ha hb (mem_of_prefix hr hu) hr).of_ordinary

/-! ## Forced systems -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Homogeneous propagation estimate for measured components π: a state
respecting the bounds at any intermediate time will evolve to one respecting
the bounds at the endpoint (also in boxes rescaled by any common factor σ). -/
@[expose] def CarriesTo (G : Gauge) (A : ℋ (ℝ → E →L[ℝ] E)) (s t : ℋ ℝ)
    (π : J → E →L[ℝ] F) (w : ℋ (ℝ → J → ℝ)) : Prop :=
  ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → ∀ (σ : ℋ ℝ) (z : ℋ E),
    (∀ j, G.Dom (π j z) (w u j * σ)) →
    ∀ j, G.Dom (π j (prop A u t z)) (w t j * σ)

/-- Duhamel: propagate the bounds given a source estimate with L¹ rate. -/
theorem CarriesTo.dom_sol [CompleteSpace E] [CompleteSpace F]
    {π : J → E →L[ℝ] F} {w : ℋ (ℝ → J → ℝ)}
    (h : CarriesTo G A s t π w) (hA : Ev (Coeff A s t)) (hb : Mass G b s t)
    {y f : ℋ (ℝ → E)} {σ : ℋ ℝ}
    (hy : Ev (IntervalIntegrable f volume s t ∧ ∀ r ∈ uIcc s t,
      HasDerivWithinAt y (A r (y r) + f r) (uIcc s t) r))
    (hs : ∀ j, G.Dom (π j (y s)) (w s j * σ))
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ j, G.Dom (π j (f r)) (b r * w r j * σ)) (i) :
    G.Dom (π i (y t)) (w t i * σ) := /-impl-/ by
  refine ((h s (Ev.all left_mem_uIcc) σ _ hs i).add (hb.dom_integral
    (f := fun r => π i (prop A r t (f r))) ?_)).congr ?_
  · intro r hr
    refine (h r hr (b r * σ) (f r) (fun j => (hf r hr j).congr_right ?_) i).congr_right ?_
    all_goals evt []; ac_rfl
  evt [hy, hA]
  rw [hA.duhamel hy.1 hy.2, map_add, (π i).intervalIntegral_comp_comm
    (integrable_clm hy.1 hA.continuousOn_prop_left)]

end

/-! ## Boxes -/

theorem axes_complete {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Axes P ι] [Fintype ι] : CompleteSpace P := /-impl-/
  ((Axes.repr P).isUniformEmbedding.completeSpace_congr (Axes.repr P).surjective).2 inferInstance

variable [Axes E J] {w : ℋ (ℝ → J → ℝ)}

theorem BoxProp.mono (h : BoxProp G A w s t) {u r : ℋ ℝ}
    (hr : Ev (r ∈ uIcc s t)) (hu : Ev (u ∈ uIcc s r)) :
    BoxProp G A w u r := /-impl-/ by
  intro a ha b hb
  exact h a (mem_of_subinterval (mem_of_prefix hr hu) hr ha)
    b (mem_of_subinterval (mem_between_left hu ha) (.all right_mem_uIcc) hb)

theorem BoxProp.iso {σ : ℋ (ℝ → ℝ)}
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) →
      G.Dom (σ u • prop A u r) (σ r)) :
    BoxProp G A (fun r _ => σ r) s t := /-impl-/ by
  intro r hr u hu i j
  simpa [mul_comm] using ((h r hr u hu).eval (Dom.const (axis E j))).clm (Axes.coord i)

theorem PropSmall.box {σ : ℋ ℝ} (hp : PropSmall G A s t) :
    BoxProp G A (fun _ _ => σ) s t := /-impl-/
  .iso (σ := fun _ => σ) (fun r hr u hu =>
    ((Dom.refl (a := σ)).smul (hp r hr u hu)).congr_right (.all (mul_one _)))

namespace BoxProp

variable [Fintype J] {σ : ℋ ℝ}

theorem dom_apply (h : BoxProp G A w s t) {x : ℋ E}
    (hx : ∀ j, G.Dom (Axes.coord j x) (w s j * σ)) (i) :
    G.Dom (Axes.coord i (prop A s t x)) (w t i * σ) := /-impl-/ by
  have hj (j : J) : G.Dom (Axes.coord i (prop A s t (axis E j)) * Axes.coord j x) (w t i * σ) :=
    ((hx j).mul_left _).trans (((h t (Ev.all right_mem_uIcc) s (Ev.all left_mem_uIcc)
      i j).mul_right σ).congr (Ev.all (mul_assoc ..)))
  refine (Dom.sum Finset.univ (f := fun j => Axes.coord i (prop A s t (axis E j)) * Axes.coord j x)
    (fun j _ => hj j)).congr ?_
  evt []
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
    congrArg (fun y => Axes.coord i (prop A s t y)) (Axes.expansion x)

theorem carriesTo (h : BoxProp G A w s t) :
    CarriesTo G A s t Axes.coord w := /-impl-/
  fun _ hu _ _ hz => (h.mono (Ev.all right_mem_uIcc) hu).dom_apply hz

/-- Duhamel estimate in boxes. -/
theorem dom_sol (h : BoxProp G A w s t) (hA : Ev (Coeff A s t)) (hb : Mass G b s t)
    {y f : ℋ (ℝ → E)}
    (hy : Ev (∀ r ∈ uIcc s t,
      HasDerivWithinAt y (A r (y r) + f r) (uIcc s t) r))
    (hs : ∀ j, G.Dom (Axes.coord j (y s)) (w s j * σ))
    (hi : Ev (IntervalIntegrable f volume s t))
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ∀ j, G.Dom (Axes.coord j (f r)) (b r * w r j * σ)) (i) :
    G.Dom (Axes.coord i (y t)) (w t i * σ) := /-impl-/ by
  have : CompleteSpace E := axes_complete
  exact h.carriesTo.dom_sol hA hb (hi.and hy) hs hf i

/-! ## Column deletion -/

-- begin internal

/-- Matrix field satisfying the estimates of `of_mass`, with column support in S. -/
private structure Columns (G : Gauge) (w : ℋ (ℝ → J → ℝ)) (b : ℋ (ℝ → ℝ)) (s t : ℋ ℝ)
    (A : ℋ (ℝ → E →L[ℝ] E)) (S : Finset J) : Prop where
  coeff : Ev (Coeff A s t)
  cheap : G.Dom (Real.exp (∫ r in uIcc s t, ‖A r‖)) 1
  bound : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
    ∀ i j, G.Dom (Axes.coord i (A r (axis E j)) * w r j) (b r * w r i)
  supp : ∀ j, j ∉ S → Ev (∀ r, A r (axis E j) = 0)

omit [Fintype J] in
private theorem Columns.erase [DecidableEq J] {S : Finset J}
    (h : Columns G w b s t A S) (j : J) :
    ∃ B, Columns G w b s t B (S.erase j) ∧
      Ev (∀ r y, B r y + Axes.coord j y • A r (axis E j) = A r y) := by
  let P := ContinuousLinearMap.id ℝ E - (Axes.coord j).smulRight (axis E j)
  let B : ℋ (ℝ → E →L[ℝ] E) := fun x => (A x).comp P
  have hB : Ev (Coeff B s t) := by
    evt [h.coeff] with hA
    exact fun _ hx => (hA _ hx).clm_comp contDiffAt_const
  have kill : Ev (∀ x, B x (axis E j) = 0) := by
    have he : P (axis E j) = 0 := by simp [P]
    evt []
    intro x
    simp only [B, ContinuousLinearMap.comp_apply, he, ContinuousLinearMap.map_zero]
  have keep {l} (e : j ≠ l) : P (axis E l) = axis E l := by simp [P, e]
  refine ⟨B, ⟨hB, ?_, ?_, ?_⟩, ?_⟩
  · -- The projection costs a standard constant, so Gronwall stays cheap.
    obtain ⟨n, hn⟩ := exists_nat_gt ‖P‖
    refine ((h.cheap.pow n).congr_right (Ev.all (one_pow n))).mono_left ?_
    evt [h.coeff, hB] with hA hB
    rw [← Real.exp_nat_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp,
        mul_comm, ← integral_mul_const]
    exact integral_mono hB.cont.norm.integrableOn_Icc
      (hA.cont.norm.integrableOn_Icc.mul_const _) (fun x =>
        ((A x).opNorm_comp_le P).trans (mul_le_mul_of_nonneg_left hn.le (norm_nonneg _)))
  · intro x hx k l
    by_cases e : j = l
    · refine Dom.zero.congr ?_
      subst l; evt [kill]; rw [kill, ContinuousLinearMap.map_zero, zero_mul]
    simpa only [B, ContinuousLinearMap.comp_apply, keep e] using h.bound x hx k l
  · intro l hl
    by_cases e : j = l
    · subst l; exact kill
    have hl : l ∉ S := fun h => hl (Finset.mem_erase.mpr ⟨Ne.symm e, h⟩)
    simpa only [B, ContinuousLinearMap.comp_apply, keep e] using h.supp l hl
  · evt []
    simp [B, P]

-- end internal

/-- Box-propagator bound from a weighted mass bound and a cheap unweighted
Gronwall cost. Requires nonshrinking widths (modulo allowed losses). -/
theorem of_mass
    (hA : Ev (Coeff A s t)) (hg : G.Dom (Real.exp (∫ r in uIcc s t, ‖A r‖)) 1)
    (hw : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) →
      ∀ i, G.Dom (w u i) (w r i))
    (hb : Mass G b s t)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      ∀ i j, G.Dom (Axes.coord i (A r (axis E j)) * w r j) (b r * w r i)) :
    BoxProp G A w s t := /-impl-/ by
  classical
  have : CompleteSpace E := axes_complete
  -- Induct on the set of possibly nonzero columns. For a given initial
  -- column j, isotropic Gronwall already controls coordinate j. Use this
  -- as a source and evolve with the j-th column deleted.
  have HA : Columns G w b s t A Finset.univ :=
    ⟨hA, hg, h, fun j hj => (hj (Finset.mem_univ j)).elim⟩
  clear hA hg h
  generalize (Finset.univ : Finset J) = S at HA
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    intro r hr u hu i j
    have hu' := mem_of_prefix hr hu
    have hAur : Ev (Coeff A u r) := by
      evt [HA.coeff, hu', hr] with hA hu' hr
      exact hA.mono hu' hr
    have seed (l : J) : G.Dom (Axes.coord l (axis E j) * w u j) (w u l) := by
      by_cases e : l = j
      · subst l
        simpa using (Dom.refl (G := G) (a := w u j))
      simpa [e] using (Dom.zero (G := G) (E := ℝ) (a := w u l))
    by_cases hj : j ∉ S
    · -- Absent column: constant solution.
      refine ((seed i).trans (hw r hr u hu i)).congr ?_
      evt [HA.supp _ hj, hAur] with hj hAur
      have he := hAur.eq_prop_apply (f := fun _ => axis E j)
        (fun x _ => by simpa [hj] using hasDerivWithinAt_const x (uIcc u r) (axis E j))
      rw [← he]
    -- Delete the column; use induction and the box Duhamel bound.
    obtain ⟨B, hB, split⟩ := HA.erase j
    have hp : BoxProp G B w s t := ih _ (Finset.erase_ssubset (not_not.mp hj)) hB
    let z : ℋ E := w u j • axis E j
    let y : ℋ (ℝ → E) := fun x => prop A u x z
    let f : ℋ (ℝ → E) := fun x => Axes.coord j (y x) • A x (axis E j)
    suffices G.Dom (Axes.coord i (y r)) (w r i * 1) by simpa [y, z, mul_comm]
    refine (hp.mono hr hu).dom_sol ?_ (hb.mono hu' hr) (f := f) (y := y) ?_ ?_ ?_ ?_ i
    · evt [hB.coeff, hu', hr] with hB hu' hr; exact hB.mono hu' hr
    · evt [split, hAur]
      intro x hx
      rw [show B x (y x) + f x = _ from split x (y x)]
      exact ((hAur.mono left_mem_uIcc hx).hasDerivAt_apply z).hasDerivWithinAt
    · intro k
      simpa [y, z, mul_comm] using seed k
    · evt [hAur]
      exact (((Axes.coord j).continuous.comp_continuousOn
        (hAur.continuousOn_prop.clm_apply continuousOn_const)).smul
        (hAur.cont.clm_apply continuousOn_const)).intervalIntegrable
    · intro x hx k
      -- This is where cheap Gronwall and non-shrinking boxes enter.
      have hx' := mem_of_subinterval hu' hr hx
      have hux := mem_between_left hu hx
      have hz : G.Dom z (w x j) := by simpa using (hw x hx' u hux j).smul (Dom.const (axis E j))
      have hj : G.Dom (Axes.coord j (y x)) (w x j) := by
        simpa using ((dom_prop HA.coeff HA.cheap hu' hx').eval hz).clm (Axes.coord j)
      simpa [f, mul_comm] using (hj.mul_left _).trans (HA.bound x hx' k j)

end BoxProp

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.SecondKernelRehearsal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Track.Tracks

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

-- internal

/-!
# Passages through the source

Criterion to apply terminal estimates. Shared by WKB uses in [V] I2,
M3. `Deck.crossing` in Track allows one to choose a launch a little
earlier than the axis event. Here `through` verifies
`Rehearsal` for any sufficiently nice WKB passage across the axis:
the key is time-nonstationarity in the axial tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

noncomputable section

open scoped Source.Config

open Track Wedge Aug Filter Topology Set

variable {c : Source.Config} [c.Ready] {D : Drum}

public lemma under_cont (D : Drum) : Continuous (Function.uncurry (under D)) := /-impl-/ by
  unfold Function.uncurry under
  fun_prop

public lemma under_zero (D : Drum) (t : ℝ) : under D 0 t = D.axis t := /-impl-/ by
  simp [under, Drum.axis]

/-! ## Rehearsing a solution -/

section

-- begin internal

variable {p : ℋ (Play c)} {K : Scale} {R : Ride} {U : Set Finger} {I : Set ℝ}
    {line : ℝ → Finger} {a b s : ℝ} {r : Burst} {f u : ℋ Field} {calm : ℋ (Set Base)}

/- For the collars, argue with limiting times: any such time for
nonzero u must
* lie to the right (weakly) of launch time, so cannot equal a;
* have the ray still inside the wedge, so cannot equal b. -/

omit [c.Ready] in
lemma endpoints (hd : D.Sound) (hs : s ∈ Ioo a b) (hi : Icc a b ⊆ I)
    (hb : (line b).1 ∉ D.wedge)
    (hl : Track.Follows R U I s line)
    (hw : R.Sends K (Track.area D I true) calm (eqn p) r false (level c true) u) :
    ∃ ε > 0, Ev (∀ x ∈ interior D.wedge, x 0 ∈ Icc a b →
      (x 0 ≤ a + ε ∨ b - ε ≤ x 0) → u x = 0) := by
  let ends : ℋ (ℝ → Prop) := fun ε => ∀ x ∈ interior D.wedge, x 0 ∈ Icc a b →
    (x 0 ≤ a + ε ∨ b - ε ≤ x 0) → u x = 0
  apply Spillover.right (p := ends)
  intro ε hε _
  apply Ev.forall_iff.mpr
  intro x
  simp only [Ev.imp_iff]
  intro hD ht hend
  by_contra h

  have he : Ev (∃ t, (t, x) ∈ R.live ∧ t ≤ x 0) := by
    evt [hw.support, hD, ht, Ev.not_iff.mpr h] with hw hD ht h
    exact hw x ⟨hi ht, fun _ => hD⟩ (subset_tsupport _ h)
  obtain ⟨t, h⟩ := Ev.exists_iff.mp he
  obtain ⟨hm, hle⟩ := Ev.and_iff.mp h
  obtain ⟨hts, hw⟩ := hl.live (t, x) hm
  obtain ⟨t', hm', he⟩ := exists_cv_mem isCompact_Icc ht
  rcases Ev.or_iff.mp hend with h | h
  · have hu := le_of_tendsto_of_tendsto hts he hle
    have he' := le_of_tendsto_of_tendsto he (cv_const.add hε) h
    rw [add_zero] at he'
    exact hs.1.not_ge (hu.trans he')
  · have he' := le_of_tendsto_of_tendsto (cv_const.sub hε) he h
    rw [sub_zero] at he'
    obtain rfl := he'.antisymm hm'.2
    have hx : Cv x (line b).1 := (hw _ (hi hm') he).post continuousAt_fst
    exact hb (hx.mem_closed hd.isClosed_wedge (by evt [hD]; exact interior_subset hD))

lemma under_drift {δ t : ℋ ℝ} : K.g.Drift ⊤ (under D δ) t 1 1 :=
  (Gauge.Drift.id.prodMk (Gauge.Drift.const (D.o + X.cons (-δ) 0))).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

lemma dot_under (δ t) (ξ : X 4) : ξ ⬝ᵥ deriv (under D δ) t = ξ 0 := by
  rw [← fderiv_apply_one_eq_deriv]
  unfold under
  rw [X.fderiv_cons differentiableAt_fun_id (differentiableAt_const _)]
  conv_lhs => lhs; rw [← X.cons_tail ξ]
  rw [X.dot_cons]
  simp

lemma under_below (δ t) (hδ : 0 < δ) :
    D.v (under D δ t) < D.lo (D.θ (under D δ t)) := by
  show D.v (D.pt t (-δ) 0) < D.lo (D.θ (D.pt t (-δ) 0))
  simpa

variable {δ : ℋ ℝ} {z : ℋ (ℝ → ℂ)}

lemma under_cv (hn : Cv δ 0) {t : ℋ ℝ} (ht : Cv t s) : Cv (under D δ t) (D.axis s) := by
  rw [← under_zero]
  exact Cv.post (hn.prodMk_nhds ht) (under_cont D).continuousAt

-- end internal

public lemma under_inside (hd : D.Sound) {δ : ℋ ℝ}
    (hp : Ev (0 < δ)) (hn : Cv δ 0) (a b : ℝ) :
    Ev (∀ t ∈ Icc a b, under D δ t ∈ interior D.wedge) := /-impl-/ by
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun hm => ?_
  obtain ⟨t', _, hc⟩ := exists_cv_mem isCompact_Icc hm
  have hfull := hd.cove_full (hd.axis_cove t')
  have hu' := (under_cv hn hc).ev (isOpen_interior.eventually_mem hfull)
  evt [hu', hp]
  exact hd.mem_interior_wedge hu' (fun _ => (under_below _ _ hp).trans_le (hd.lo_le_hi _))

-- begin internal
/- Axial tests: under lies below the tail (and is thus in the calm
region when needed), away from the launch, and moves in the
nonstationary direction. -/

lemma under_slide (hd : D.Sound) (hs : s ∈ Ioo a b) (hi : Icc a b ⊆ I)
    (hs' : (line s).1 ∈ D.punct) (hu : ∃ d > 0, ∀ x ∈ U, d ≤ |x.2 0|)
    (hl : Track.Follows R U I s line)
    (hdamp : R.Damp D)
    (hc : Ev (∀ y ∈ R.live, D.v y.2 < D.lo (D.θ y.2) → y ∈ calm))
    (hp : Ev (0 < δ)) (hn : Cv δ 0) (hz : Ev (tsupport z ⊆ Ioo a b))
    (hw : ∀ t : ℋ ℝ, K.g.Sym ⊤ z t 1 1) :
    R.Slide K (Track.area D I true) calm (under D δ) 0 z where
  span := by
    refine ⟨max (-a) b, ?_⟩
    evt [hz]
    exact hz.trans (Ioo_subset_Icc_self.trans (Icc_subset_Icc
      (neg_le.mp (le_max_left ..)) (le_max_right ..)))
  area := by
    evt [hz, under_inside hd hp hn a b] with hz hu
    intro t ht
    have hm := Ioo_subset_Icc_self (hz ht)
    exact ⟨hi hm, fun _ => hu _ hm⟩
  curve _ _ := under_drift
  bias_continuous := by
    simp only [continuous_iff_continuousAt]
    refine Ev.forall_iff.mpr fun t => ?_
    evt [(hw t).uc 1 le_top] with ht
    exact ht.continuousAt
  weight := ⟨0, fun t _ _ => by simpa using hw t⟩
  diag := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun _ => Ev.not_iff.mpr fun ht => ?_
    obtain ⟨hc, h⟩ := hl.live _ ht
    have hline := h s (hi (Ioo_subset_Icc_self hs)) hc
    have hcv : Cv (under D δ t) (line s).1 := hline.post continuousAt_fst
    have e := tendsto_nhds_unique hcv (under_cv hn hc)
    exact hs' (by rw [e, Drum.axis, X.tail_cons])
  clear := by
    evt [hc, hp]
    exact fun _ _ _ h => hc _ h (under_below _ _ hp)
  gap t r h := by
    obtain ⟨d, hd, hu⟩ := hu
    refine (K.const_mag hd.ne').lo.mono_left ?_
    evt [hl.core, h] with hl h
    rw [dot_under, sub_zero, Real.norm_eq_abs, abs_of_pos hd, Real.norm_eq_abs]
    exact hu _ (hl _ h.2.1)
  cost t r h := by
    exfalso
    apply Ev.const_iff.mp
    evt [hdamp.tail, h, hp] with hd h hp
    exact (under_below _ _ hp).not_ge (hd _ h.2.2).1.2.1

-- end internal

end

/-- Rehearsal for a WKB passage, given the following geometry:

* the launch time lies strictly between the chosen endpoints;
* the launch is off-axis, and the line has departed through the wedge at the
  right endpoint;
* the spacetime frequencies in the tube are away from time-component zero.

Localization by `Follows` then gives silence at each end, and allows testing the
time-nonstationary integral on a proxy for the axis lying below the tail.
-/
public theorem through (hd : D.Sound) {p : ℋ (Play c)} {K : Scale} {R : Ride}
    {U : Set Finger} {I : Set ℝ} {line : ℝ → Finger} {a b s : ℝ}
    (hs : s ∈ Ioo a b) (hi : Icc a b ⊆ I)
    (hs' : (line s).1 ∈ D.punct) (hb : (line b).1 ∉ D.wedge)
    (hu : ∃ d > 0, ∀ x ∈ U, d ≤ |x.2 0|)
    (hl : Follows R U I s line)
    (hdamp : R.Damp D)
    {r : Burst} {f u : ℋ Field} {calm : ℋ (Set Base)}
    (hc : Ev (∀ y ∈ R.live, D.v y.2 < D.lo (D.θ y.2) → y ∈ calm))
    (hw : R.Sends K (Track.area D I true) calm (eqn p) r false (level c true) u)
    (hf : ∀ x : ℋ (X 4), Ev (x ∈ interior D.wedge ∧ x 0 ∈ Icc a b) →
      K.Negl (pull p f x - r.force x)) :
    Rehearsal D K a b p f u := /-impl-/ by
  have hle {n : ℕ} (hn : n ≤ c.W) : (n : ℕ∞) ≤ level c true := WithTop.coe_le_coe.mpr
    ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by budget c [hn]))
  have hm {x : ℋ (X 4)} (hx : Ev (x ∈ interior D.wedge ∧ x 0 ∈ Icc a b)) :
      Ev (x ∈ Track.area D I true) := by
    evt [hx]
    exact ⟨hi hx.2, fun _ => hx.1⟩
  refine ⟨fun x hx n _ => hw.smooth x (hm hx) n le_top,
    fun x hx w hw' => hw.size w (hle hw') x (hm hx), ?_,
    endpoints hd hs hi hb hl hw, ?_⟩
  · intro x hx
    have h : K.Negl (forward (eqn p) u x - r.force x) :=
      fun e => .of_dom (hw.residual x (hm hx) e).val
    simpa using h.sub (hf x hx)
  · intro δ hp hn w hlw z hz hwt
    have h := under_slide hd hs hi hs' hu hl hdamp hc hp hn.cv hz hwt
    simpa [expi] using hw.quiet w (hle hlw.le) _ _ _ h

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

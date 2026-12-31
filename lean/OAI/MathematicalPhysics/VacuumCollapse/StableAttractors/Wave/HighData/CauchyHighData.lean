module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPair
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPairLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySpacetime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRSliceEst

-- strip and brick geometry

/-!
# Linear waves at high regularity: common proofs

Shared implementation for Linear, Regularity, LinearExtra.
See `Wave.Cauchy.Linear` for how to fit the pieces together.
This file takes care of qualitative spacetime upgrades and
synthesis of classical solutions from the Fourier evolution;
also collects common imports for all three implementations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HighData

set_option autoImplicit false

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open scoped Accelerate FastAdditive

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
variable {A : LinearEq ι} {a b t₀ : ℝ} {n : ℕ}

/-! ## Qualitative spacetime upgrades

On compact subregions of the slab (including the end faces), apply
`linear_spacetime` or `quasilinear_spacetime`. Slice bounds come from
the `YPath` and the bounded-region restriction of periodic Sobolev.
No uniformity in slab width needed for this step.
-/

private theorem convex : Convex ℝ (slab (Icc a b)) :=
  fun _ hx _ hy _ _ ha hb hab => convex_Icc _ _ hx hy ha hb hab

/-- Glue the local extensions from Sobolev embedding across the entire slab.
Agreement is pointwise. -/
theorem extend {s : Set (X 4)} (hs : IsClosed s) {f : X 4 → E}
    (hf : HNear n f s) {k : ℕ} (hk : 4 + 2*k < 2*n) :
    ∃ g, COn k g s ∧ EqOn g f s := by
  let t := fun x => {y | x ∈ s → y = f x}
  have ht (x) : Convex ℝ (t x) := by
    intro y hy z hz a b _ _ hab hx
    rw [hy hx, hz hx, ← add_smul, hab, one_smul]
  refine (exists_contMDiffMap_forall_mem_convex_of_local
    (modelWithCornersSelf ℝ (X 4)) (n := k) ht (fun x => ?_)).elim fun g hg =>
    ⟨g, fun _ _ => (contMDiff_iff_contDiff.mp g.contMDiff).contDiffAt, fun _ hx => hg _ hx⟩
  · by_cases hx : x ∈ s
    · obtain ⟨D, hD, g, hc, he⟩ := hf x hx
      exact ⟨interior D, interior_mem_nhds.mpr hD, g,
        contMDiffOn_iff_contDiffOn.mpr (fun y hy => (hc.cOn hk y hy).contDiffWithinAt),
        fun y hy hy' => (he ⟨hy', interior_subset hy⟩).symm⟩
    · exact ⟨sᶜ, hs.isOpen_compl.mem_nhds hx, fun _ => 0,
        contMDiffOn_iff_contDiffOn.mpr contDiffOn_const, fun _ hy hy' => (hy hy').elim⟩

private theorem sliceBound_aux {u : ℝ → X 3 → E} (hu : HPath n (Icc a b) u)
    {s : Set (X 4)} (hs : IsCompact s) (hsub : s ⊆ slab (Icc a b)) :
    ∃ B, ∀ t, let D := {x | X.cons t x ∈ interior s}
      MemH n (u t) D ∧ hNorm n (u t) D ≤ B := by
  obtain ⟨R, hR⟩ := (hs.image X.continuous_tail).isBounded.subset_closedBall 0
  let C := Module.finrank ℝ E * Torus.readCost 3 n R
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hu.hnorm.const_mul C)
  refine ⟨max B 0, fun t => ?_⟩
  intro D
  by_cases ht : t ∈ Icc a b
  · have hd : D ⊆ Metric.closedBall 0 R :=
      fun x hx => hR ⟨X.cons t x, interior_subset hx, X.tail_cons ..⟩
    exact ⟨((hu.has t ht).hOn (Metric.isBounded_closedBall.subset hd)).mem,
      ((hu.has t ht).bd.hNorm_le hd).trans (le_max_of_le_left (hB ⟨t, ht, rfl⟩))⟩
  · have he : 0 =ᵐ[volIn D] u t :=
      (ae_restrict_mem isOpen_interior.measurableSet).mono fun x hx =>
        (ht (@hsub (X.cons t x) (interior_subset (show x ∈ D from interior_subset hx)))).elim
    refine ⟨memH_zero.congr he, ?_⟩
    rw [← memH_zero.norm_congr he, hNorm_zero]
    exact le_max_right ..

private theorem via_compact (hab : a < b) (hn : 6 ≤ n) {u : X 4 → E}
    (hy : YPath n (Icc a b) (ydata u)) (hc : ContinuousOn u (slab (Icc a b)))
    (h : ∀ s L B, s ⊆ slab (Icc a b) → IsCompact s → HGeom s L →
      SliceBound n s u B → MemH n u s) :
    HNear n u (slab (Icc a b)) := by
  rw [hNear_iff]
  intro x hx
  let s := slab (Icc a b) ∩ Metric.closedBall x 1
  have sub : s ⊆ slab (Icc a b) := inter_subset_left
  have hs : IsCompact s := (isCompact_closedBall ..).inter_left (FIR.strip_closed ..)
  have hball := Metric.closedBall_mem_nhds x zero_lt_one
  have hi : (interior s).Nonempty := by
    rw [interior_inter, inter_comm]
    exact mem_closure_iff_nhds.mp (FIR.strip_regular hab hx) _ (interior_mem_nhds.mpr hball)
  obtain ⟨L, hL⟩ := (LipDomain.of_convex (convex.inter (convex_closedBall ..))
    hi).hGeom hs.isBounded
  obtain ⟨A, hA⟩ := sliceBound_aux hy.fst hs sub
  obtain ⟨B, hB⟩ := sliceBound_aux hy.snd hs sub
  have hOn : HOn n u s := ⟨h s L (max A B) sub hs hL
    (fun t => ⟨(hA t).1, le_max_of_le_left (hA t).2, (hB t).1, le_max_of_le_right (hB t).2⟩),
    hc.mono sub⟩
  have hm : s ∈ 𝓝[slab (Icc a b)] x :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hball)
  obtain ⟨g, hg, he⟩ := hNear_iff.mp (hOn.hNear hL (by omega)) x (mem_of_mem_nhdsWithin hx hm)
  exact ⟨g, hg, he.filter_mono (nhdsWithin_le_of_mem hm)⟩

theorem nearL (hab : a < b) (hn : 6 ≤ n)
    {f u : X 4 → ι → E}
    (hu : LSol n (Icc a b) A f u)
    (hp : HNear (n-1) A.wp (slab (Icc a b)))
    (hl : HNear (n-2) (fun x => (A x).low) (slab (Icc a b)))
    (hf : HNear (n-2) f (slab (Icc a b))) :
    HNear n u (slab (Icc a b)) := by
  obtain ⟨p, cp, pe⟩ := extend (FIR.strip_closed ..) hp (k := 1) (by omega)
  refine via_compact hab hn hu.path hu.smooth.continuousOn fun s L B hs hc hg hb => ?_
  obtain ⟨P, hP⟩ := exists_jetBound_of_isCompact hc (fun x hx => cp x (hs hx))
  obtain ⟨_, _, _, bulk⟩ := linear_spacetime (E := E) ι n hn
  obtain ⟨M, h1, h2, h3, h4⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop P).and
    ((eventually_ge_atTop (hNorm (n-1) A.wp s)).and
      (eventually_ge_atTop (hNorm (n-2) (fun x => (A x).low) s))))).exists
  have sub := interior_subset.trans hs
  refine (bulk hg A (fun x hx => hu.smooth x (sub hx)) (fun x hx => hu.eqn x (sub hx))
    h1 ?_ ((hp.mono hs).hOn hc).mem h3 ((hl.mono hs).hOn hc).mem h4 hb
    ((hf.mono hs).hOn hc).mem).1
  exact fun x hx => ((hP x (interior_subset hx)).mono h2).congr
    (((pe.mono hs).eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)).symm)

theorem nearQ (hab : a < b) (hn : 6 ≤ n)
    {Q : QEq ι} {f u : X 4 → ι → ℝ}
    (hu : QSol n (Icc a b) Q f u)
    (hp : ∀ x ∈ slab (Icc a b), CAt (↑(n-1 : ℕ)) Q.wp (x, u x))
    (hl : ∀ x ∈ slab (Icc a b), CAt (↑(n-2 : ℕ)) Q.low (x, jet u (pd 0 u) x))
    (hf : HNear (n-2) f (slab (Icc a b))) :
    HNear n u (slab (Icc a b)) := by
  refine via_compact hab hn hu.path hu.smooth.continuousOn fun s L B hs hc hg hb => ?_
  have cu : COn 2 u s := fun x hx => hu.smooth x (hs hx)
  have cj : COn 1 (jet u (pd 0 u)) s :=
    fun x hx => (cu x hx).jet ((cu x hx).pd _ le_rfl)
  obtain ⟨U, hU⟩ := exists_jetBound_of_isCompact hc (n := 2) cu
  obtain ⟨P, hP⟩ := exists_jetBound_of_isCompact
    (hc.image_of_continuousOn (continuousOn_id.prodMk cu.continuousOn))
    (n := n-1) (f := Q.wp) (by rintro _ ⟨x, hx, rfl⟩; exact hp x (hs hx))
  obtain ⟨Z, hZ⟩ := exists_jetBound_of_isCompact
    (hc.image_of_continuousOn (continuousOn_id.prodMk cj.continuousOn))
    (n := n-2) (f := Q.low) (by rintro _ ⟨x, hx, rfl⟩; exact hl x (hs hx))
  obtain ⟨M, h1, h2, h3, h4, h5, h6⟩ := (eventually_ge_atTop 1 |>.and
    (eventually_ge_atTop U |>.and (eventually_ge_atTop P |>.and
      (eventually_ge_atTop Z |>.and (eventually_ge_atTop B |>.and
        (eventually_ge_atTop (hNorm (n-2) f s))))))).exists
  obtain ⟨_, _, _, bulk⟩ := quasilinear_spacetime ι n hn
  refine (bulk hg Q h1 (fun x hx => hu.eqn x (hs (interior_subset hx)))
    (fun x hx => (hU x (interior_subset hx)).mono h2)
    (fun x hx => (hP _ ⟨x, interior_subset hx, rfl⟩).mono h3)
    (fun x hx => (hZ _ ⟨x, interior_subset hx, rfl⟩).mono h4)
    ?_ ((hf.mono hs).hOn hc).mem h6).1
  intro t
  obtain ⟨hp, hp', hq, hq'⟩ := hb t
  exact ⟨hp, hp'.trans h5, hq, hq'.trans h5⟩

theorem slab_cons {I : Set ℝ} {P : X 4 → Prop}
    (h : ∀ t ∈ I, ∀ x, P (X.cons t x)) : ∀ z ∈ slab I, P z :=
  fun z hz => X.cons_tail z ▸ h _ hz z.tail

/-! ### Choosing a smoother representative

Change the solution outside the slab to attain the pointwise
regularity available by spacetime Sobolev embedding. On the slab
we retain the equation even on the end faces.
-/

private theorem extend_solution (hab : a < b) (hn : 6 ≤ n) {u : X 4 → E}
    (hc : COn 2 u (slab (Icc a b))) (hu : HNear n u (slab (Icc a b))) :
    ∃ v, COn ↑(n-3 : ℕ) v (slab (Icc a b)) ∧ COn 2 v (slab (Icc a b)) ∧
      EqOn (ydata v) (ydata u) (Icc a b) ∧
      EqOn (pds [0, 0] v) (pds [0, 0] u) (slab (Icc a b)) := by
  obtain ⟨v, hv, he⟩ := extend (FIR.strip_closed ..) hu (k := n-3) (by omega)
  have hv' := hv.lower (show 2 ≤ (↑(n-3 : ℕ) : ℕ∞) by exact_mod_cast show 2 ≤ n-3 by omega)
  refine ⟨v, hv, hv', ?_, fun _ hz => (FIR.jets_strip_all hab hv' hc he hz).jets _ le_rfl⟩
  intro t ht
  refine Prod.ext (funext fun x => @he (X.cons t x) ht) (funext fun x => ?_)
  exact (FIR.jets_strip_all hab hv' hc he (x := X.cons t x) ht).jets [0] (by decide)

theorem upgradeL (hab : a < b) (hn : 6 ≤ n) {u f : X 4 → ι → E}
    (hu : LSol n (Icc a b) A f u)
    (ha : COn ↑(n-1 : ℕ) A (slab (Icc a b)))
    (hf : COn ↑(n-1 : ℕ) f (slab (Icc a b))) :
    ∃ v, LSol n (Icc a b) A f v ∧ EqOn (ydata v) (ydata u) (Icc a b) ∧
      COn ↑(n-3 : ℕ) v (slab (Icc a b)) := by
  have h := nearL hab hn hu (ha.hNear.clm (.fst ..))
    ((ha.hNear.clm (.snd ..)).of_le (by omega)) (hf.hNear.of_le (by omega))
  obtain ⟨v, hc, hv, he, hd⟩ := extend_solution hab hn hu.smooth h
  refine ⟨v, ⟨hv, slab_cons ?_, hu.path.congr he⟩, he, hc⟩
  intro t ht x
  have hz : X.cons t x ∈ slab (Icc a b) := ht
  rw [hd hz, hu.eqn _ hz, ← Coeff.spatial_ydata _ (hu.smooth _ hz),
      ← Coeff.spatial_ydata _ (hv _ hz), he ht]

private theorem spatial {Q : QEq ι} {u : X 4 → ι → ℝ} {t : ℝ} {x : X 3}
    (h : CAt 2 u (X.cons t x)) :
    Q.acc u (X.cons t x) = Q.spatial t (ydata u t) x := by
  rw [QSym.spatial_eq, WP.spatial_ydata _ h, jet_ydata (h.diff (by decide))]
  rfl

theorem upgradeQ (hab : a < b) (hn : 6 ≤ n) {u : X 4 → ι → ℝ} {Q : QEq ι}
    (hu : QSol n (Icc a b) Q 0 u) {M}
    (hb : ∀ t ∈ Icc a b, ∀ x, QBound (n-1) Q (X.cons t x) ((ydata u t).jet x) M) :
    ∃ v, QSol n (Icc a b) Q 0 v ∧ EqOn (ydata v) (ydata u) (Icc a b) ∧
      COn ↑(n-3 : ℕ) v (slab (Icc a b)) := by
  have h := nearQ hab hn hu
    (slab_cons fun t ht x => (hb t ht x).wp.smooth)
    (slab_cons fun t ht x => by
      rw [← jet_ydata ((hu.smooth (X.cons t x) ht).diff (by decide))]
      exact ((hb t ht x).low.lower (by omega)).smooth) hNear_zero
  obtain ⟨v, hc, hv, he, hd⟩ := extend_solution hab hn hu.smooth h
  refine ⟨v, ⟨hv, slab_cons ?_, hu.path.congr he⟩, he, hc⟩
  intro t ht x
  have hz : X.cons t x ∈ slab (Icc a b) := ht
  rw [hd hz, hu.eqn _ hz, spatial (hu.smooth _ hz), spatial (hv _ hz), he ht]

/-! ## Synthesis from Fourier evolution

For `n ≥ 4` the pair ↔ Fourier solution correspondence and the
lifting lemma for pairs put us directly in the classical theory.
For a real Fourier solution use the real part of the complex
synthesized pair. Hyperbolicity is not needed in synthesis itself.
-/

theorem synth_pair (hab : a < b) (hn : 4 ≤ n)
    (ha : ContinuousOn A (slab (Icc a b))) (hp : ∀ t ∈ Icc a b, Torus.Per (slice A t))
    {f : ℝ → YData (ι → ℂ)} (hf : YPath n (Icc a b) f)
    {v : ℝ → State ι} (hv : (Y ι).ContOn n v (Icc a b))
    (hs : A.Solves .raw (Icc a b) v (fun t => (f t).state)) :
    YPath n (Icc a b) (fun t => (v t).fields) ∧
    A.pairEq f (fun t => (v t).fields) (Icc a b) := by
  have hn' : 3 ≤ n := by omega
  have hy := State.path_fields hv hn'
  exact ⟨hy, (LinearEq.pairEq_iff hab ha hp (hy.lower hn) (hf.lower hn')).mpr
    (hs.congr_eqOn ordConnected_Icc (fun _ ht => State.state_fields (hv.has ht) hn')
      (fun _ _ => rfl))⟩

/-- Source for a pair, kicking the second component only. -/
@[expose]
def kick (f : X 4 → ι → E) (t : ℝ) : YData (ι → E) :=
  (0, slice f t)

omit [FiniteDimensional ℝ E] in
theorem kick_path {f : X 4 → ι → E} (hf : HPath (n-1) (Icc a b) (slice f)) :
    YPath n (Icc a b) (kick f) :=
  YPath.mk' HPath.zero hf

theorem lift_pair (hab : a < b) (hn : 4 ≤ n) (ha : ContinuousOn A (slab (Icc a b)))
    {f : X 4 → ι → E} (hf : HPath (n-1) (Icc a b) (slice f))
    {y : ℝ → YData (ι → E)} (hy : YPath n (Icc a b) y)
    (he : A.pairEq (kick f) y (Icc a b)) :
    ∃ u, LSol n (Icc a b) A f u ∧ EqOn (ydata u) y (Icc a b) := by
  have hd t ht x := derivWithin_prod_iff.mp (he t ht x)
  obtain ⟨u, hu, h₁, h₂⟩ := hy.lift_two hab hn
    ((hy.spatial_coeff hn ha).add (hf.continuousOn (by omega)))
    (fun t ht x => by
      simpa only [add_zero] using (show HasDerivWithinAt (fun s => (y s).1 x)
        ((y t).2 x + 0) _ _ from (hd t ht x).1))
    (fun t ht x => by
      simp only [Pi.add_apply, X.tail_cons, X.cons_zero]
      exact (hd t ht x).2)
  refine ⟨u, ⟨hu, slab_cons ?_, hy.congr h₁⟩, h₁⟩
  intro t ht x
  have hz : X.cons t x ∈ slab (Icc a b) := ht
  rw [h₂ hz, ← Coeff.spatial_ydata _ (hu _ hz), h₁ ht]
  simp only [Pi.add_apply, X.tail_cons, X.cons_zero, slice]

theorem synth_complex (hab : a < b) (hn : 4 ≤ n)
    (ha : ContinuousOn A (slab (Icc a b))) (hp : ∀ t ∈ Icc a b, Torus.Per (slice A t))
    {f : X 4 → ι → ℂ} (hf : HPath (n-1) (Icc a b) (slice f))
    {v : ℝ → State ι} (hv : (Y ι).ContOn n v (Icc a b))
    (hs : A.Solves .raw (Icc a b) v (fun t => ofFields 0 (slice f t))) :
    ∃ u, LSol n (Icc a b) A f u ∧ ∀ t ∈ Icc a b, (ydata u t).state = v t := by
  obtain ⟨hy, he⟩ := synth_pair hab hn ha hp (kick_path hf) hv hs
  obtain ⟨u, hu, hd⟩ := lift_pair hab hn ha hf hy he
  exact ⟨u, hu, fun t ht => hd ht ▸ State.state_fields (hv.has ht) (by omega)⟩

theorem synth_real (hab : a < b) (hn : 4 ≤ n)
    (ha : ContinuousOn A (slab (Icc a b))) (hp : ∀ t ∈ Icc a b, Torus.Per (slice A t))
    {f : X 4 → ι → ℝ} (hf : HPath (n-1) (Icc a b) (slice f))
    {v : ℝ → State ι} (hv : (Y ι).ContOn n v (Icc a b))
    (hs : A.Solves .raw (Icc a b) v (fun t => ofRealFields 0 (slice f t)))
    (hr : ∀ t ∈ Icc a b, (Y ι).bar (v t) = v t) :
    ∃ u, LSol n (Icc a b) A f u ∧ ∀ t ∈ Icc a b, (ydata u t).realState = v t := by
  obtain ⟨hy, he⟩ := synth_pair hab hn ha hp ((kick_path hf).mapVal Complex.ofRealCLM) hv hs
  obtain ⟨u, hu, hd⟩ := lift_pair hab hn ha hf (hy.mapVal Complex.reCLM)
    (he.mapVal (hy.lower hn) Complex.reCLM)
  refine ⟨u, hu, fun t ht => ?_⟩
  rw [hd ht]
  change (((v t).fields.mapVal Complex.re).mapVal Complex.ofReal).state = _
  rw [State.fields_real (hr t ht), State.state_fields (hv.has ht) (by omega)]

omit [FiniteDimensional ℝ E] in
/-- Periodicity of the acceleration in a classical equation. -/
theorem per_acc {u : X 4 → ι → E} {t} (ha : Torus.Per (slice A t))
    (hp : ∀ w, w.length ≤ 2 → Torus.Per (slice (pds w u) t)) :
    Torus.Per (slice (fun x => (A x).acc u x) t) := by
  intro x k
  simp only [slice, Coeff.acc_slots]
  exact Finset.sum_congr rfl fun s _ =>
    congrArg₂ (fun a v => s.form (ι := ι) (E := E) a v) (ha x k) (hp _ s.length_part x k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HighData

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.CoreDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPara -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- internal

/-!
# Short homogeneous blocks and Duhamel bound

Duhamel solves with the actual residual
(on a low level of the Hilbert scale). Only after projecting do we
bound the integrand by higher norms, using slice replacements there.
There is no measurability hypothesis on the replacements.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

set_option autoImplicit false

open Wave Set
open Filter Topology MeasureTheory -- internal

variable {ι : Type} [Fintype ι]

lemma ReadyAt.validPara {D : Set (X 4)} {I : Set ℝ} {A : LinearEq ι}
    {c : Cover} {M : ℝ} (h : ReadyAt c D I A M) (s t j : ℝ) :
    A.Valid (.para c 0) (uIcc s t) j := /-impl-/
  ((h.low.subset (subset_univ _)).bounds_para ordConnected_uIcc isCompact_uIcc c 0 j).valid

-- begin internal

/-! ## Projected Duhamel -/

section Path
open Torus

private def amp (u : Field ι) (i : ι) (t : ℝ) : Torus.D 3 :=
  fc fun x => (slice u t x i : ℂ)

private lemma d_amp {u : Field ι} (h : COn 1 u univ) (i : ι) (k : Torus.Z 3) (t : ℝ) :
    HasDerivAt (fun r => amp u i r k) (amp (pd 0 u) i t k) t := by
  let L : (ι → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  exact hasDerivAt_fc_slice (fun x => (h x trivial).diff le_rfl)
    (continuousOn_univ.mp (h.pd 0 (l := 0) (by simp)).continuousOn) L k t

private lemma prim_amp {u : Field ι} (h : COn 2 u univ) (i : ι) (I : Set ℝ) :
    (tor 3).Prim (amp u i) (amp (pd 0 u) i) I := by
  intro k a _ b _
  have d := d_amp (h.lower (by decide)) i k
  have c := continuous_iff_continuousAt.mpr
    fun t => (d_amp (h.pd 0 (by decide)) i k t).continuousAt
  have hi := c.intervalIntegrable (μ := volume) a b
  exact ⟨hi, sub_eq_iff_eq_add'.mp
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) hi).symm⟩

private lemma prim_state {u : Field ι} (h : COn 6 u univ) (I : Set ℝ) :
    (Y ι).Prim (state u) (state (pd 0 u)) I :=
  Y.prim_iff.mpr ⟨fun i => prim_amp (h.lower (by decide)) i I,
    fun i => prim_amp (h.pd 0 (by decide)) i I⟩

private lemma per_dt {u : Field ι} (h : COn 1 u univ) (hp : ∀ t, Per (slice u t)) (t : ℝ) :
    Per (slice (pd 0 u) t) :=
  per_slice_pd uniqueDiffOn_univ h (fun t _ => hp t) 0 t (mem_univ _)

private lemma cont_state {u : Field ι} (h : COn 4 u univ) (hp : ∀ t, Per (slice u t)) (I : Set ℝ) :
    (Y ι).ContOn 4 (state u) I := by
  have hy : YPath 4 univ (ydata u) :=
    .mk' (hPath_slice h fun t _ => hp t)
      (hPath_slice (h.pd 0 (by decide)) fun t _ => per_dt (h.lower (by decide)) hp t)
  have := hy.realState (by decide)
  norm_num only at this
  exact this.mono (subset_univ I)

end Path

section
variable {D : Set (X 4)} {I : Set ℝ} {A : LinearEq ι} {c : Cover} {M : ℝ}
variable (h : ReadyAt c D I A M)
include h

private lemma block_eq {s t : ℝ} (hst : s ≤ t) (hs : Icc s t ⊆ I)
    {x y : State ι} (hx : (Y ι).Has 3 x) (hy : (Y ι).Has 3 y) (e : x.EqIn y (cross D s)) :
    block c D A t s x = block c D A t s y := by
  rw [← uIcc_of_le hst] at hs
  have v := h.validPara s t 3
  obtain ⟨_, p⟩ := v.op_U
  specialize p _ right_mem_uIcc _ left_mem_uIcc
  exact (Boundary.out_eq_iff (h.valid t) (p.has hx).reg (p.has hy).reg).mpr
    (v.U_out (h.out.mono hs) (fun r _ => (h.valid r).samples_self)
      (fun r _ => ⟨c, h.valid r⟩) left_mem_uIcc right_mem_uIcc hst hx hy e)

/-- Duhamel with terminal projection. We can apply e.g. a highpass on the output. -/
private lemma duhamel {s t : ℝ} (hst : s ≤ t) (hs : Icc s t ⊆ I)
    {u : Field ι} (hu : COn 6 u univ) (hp : ∀ τ, Torus.Per (slice u τ))
    {P : State ι → State ι} {j C B : ℝ} (hP : (Y ι).Op 3 (Y ι) 3 P C)
    (hb : ∀ r ∈ Icc s t, ∃ p, (Y ι).Has 3 p ∧
      (forcing c A r u).EqIn p (cross D r) ∧
      (Y ι).Bd j (P (block c D A t r p)) B) :
    (Y ι).Bd j (P (defect c D A t s u)) ((t-s)*B) := by
  -- The path solves at level 3.
  let J := uIcc s t
  have hc := cont_state (hu.lower (by decide)) hp J
  let f := fun r => forcing c A r u
  have cf : (Y ι).ContOn 3 f J := by
    have hc' := (h.validPara s t 4).cont_gen hc
    norm_num only at hc'
    exact ((cont_state (hu.pd 0 (by decide)) (per_dt (hu.lower (by decide)) hp) J).lower
      (by norm_num : (3 : ℝ) ≤ 4)).sub hc'
  have hc := hc.lower (t := 3) (by norm_num)
  have fi := cf.intble (μ := volume) isCompact_uIcc
  have sol : A.Solves (.para c 0) J (state u) f := by
    simpa [LinearEq.Solves, f, forcing] using prim_state hu J
  have v := h.validPara s t 3
  -- Duhamel; then apply terminal projection and P.
  have intl := v.intble_U right_mem_uIcc fi
  obtain ⟨_, hsop⟩ := (Boundary.isProj ι .out (h.valid s)).bounded 3
  obtain ⟨_, htop⟩ := (Boundary.isProj ι .out (h.valid t)).bounded 3
  have hs0 := hc.has left_mem_uIcc
  let g r := P (block c D A t r (f r))
  have intg : (Y ι).Intble 3 g (volume.restrict J) := hP.intble (htop.intble intl)
  have d : P (defect c D A t s u) = (Y ι).intv s t g := by
    unfold defect projects
    rw [block_eq h hst hs (hsop.has hs0) hs0 (Boundary.eqIn_out (h.valid s) hs0.reg),
      v.duhamel hc sol fi left_mem_uIcc right_mem_uIcc, LinearEq.run,
      htop.add ((v.cont_U left_mem_uIcc hs0).has right_mem_uIcc) intl.intv_has]
    unfold block projects
    rw [add_sub_cancel_left, htop.intv intl]
    exact hP.intv (htop.intble intl)
  rw [d, ← abs_of_nonneg (sub_nonneg.mpr hst)]
  -- Estimate the integrand *after* projection by replacing the input,
  -- separately for each slice. Lift the resulting bound to level j.
  have bd : ∀ᵐ r ∂volume.restrict J, (Y ι).Bd j (g r) B := by
    filter_upwards [ae_restrict_mem (measurableSet_uIcc (a := s) (b := t))] with r hr
    have hr' := cf.has hr
    unfold J at hr
    rw [uIcc_of_le hst] at hr
    obtain ⟨p, hp, e, b⟩ := hb r hr
    unfold g
    rwa [block_eq h hr.2 ((Icc_subset_Icc hr.1 le_rfl).trans hs) hr' hp e]
  have m : (Y ι).Mble j g (volume.restrict J) := ⟨bd.mono fun _ b => b.has, intg.mble.meas⟩
  exact (m.mass_const (bd.mono fun _ b => b.norm_le)).intv_bd

end

/-! ## High pass on the scale -/

private lemma hi_eq_tail {j : ℝ} {x : State ι} (hx : (Y ι).Has j x) (R) :
    hi R x = (Y ι).tail R x :=
  sub_eq_iff_eq_add'.mpr (hx.cut_add_tail R).symm

private lemma tail_to_hi {j l R C : ℝ} (h : (Y ι).Op j (Y ι) l ((Y ι).tail R) C) :
    (Y ι).Op j (Y ι) l (hi R) C :=
  ⟨fun hx hy => by rw [hi_eq_tail hx, hi_eq_tail hy, hi_eq_tail (hx.add hy), h.add hx hy],
   fun z _ hx => by rw [hi_eq_tail hx, hi_eq_tail (hx.smul z), h.smul z hx],
   fun hx => by rw [hi_eq_tail hx.has]; exact h.bd hx⟩

set_option backward.isDefEq.respectTransparency.types false in
private local instance instSolid : (Y ι).Solid := by unfold Y; infer_instance

-- end internal

lemma op_hi (j R : ℝ) : (Y ι).Op j (Y ι) j (hi R) 1 := /-impl-/
  tail_to_hi ((Y ι).solid_op_tail ..)

lemma op_hi_down {j l R : ℝ} (hR : 0 < R) (h : j ≤ l) :
    (Y ι).Op l (Y ι) j (hi R) (R^(j-l)) := /-impl-/
  tail_to_hi ((Y ι).solid_op_tail_down hR h)

/-! ## Uniform bounds -/

namespace Ready

variable {D : ℋ (Set (X 4))} {I : ℋ (Set ℝ)} {A : ℋ (LinearEq ι)} {c : Cover}

/-- Uniform bounds on projected para homogeneous blocks. -/
theorem blocks (hr : Ready c D I A) (B j : ℝ) :
    ∃ C > (0 : ℝ), Ev (∀ t s : ℝ, |t-s| ≤ B →
      (Y ι).Op j (Y ι) j (block c D A t s) C) := /-impl-/ by
  obtain ⟨M, h⟩ := hr
  obtain ⟨n, C, hC, b⟩ := LinearEq.op_U_para ι j
  obtain ⟨m, F, hF, p⟩ := Boundary.op_proj ι j
  let L := C * (.para c 0 : Mode).cost n ^ n * M ^ 100
  let P := F * c.cost m ^ m
  refine ⟨(|P|+1)*((|L|+1)*Real.exp (|L| * B)), by positivity, ?_⟩
  evt [h] with h
  intro t s hs
  have op : (Y ι).Op j (Y ι) j (A.U (.para c 0) t s) (L * Real.exp (L * |t-s|)) :=
    b ordConnected_uIcc isCompact_uIcc (h.low.subset (subset_univ _)) left_mem_uIcc right_mem_uIcc
  have proj := (p .out (h.valid t)).mono
    ((le_abs_self P).trans (le_add_of_nonneg_right zero_le_one))
  refine proj.comp (op.mono ?_)
  gcongr
  · linarith only [le_abs_self L]
  · exact le_abs_self L

/-- Duhamel defect bound, assuming slice-wise bounds for some lifts
of the forcing. -/
theorem defect_bound (hr : Ready c D I A) (B : ℝ)
    {j : ℝ} (hj : 3 ≤ j) :
    ∃ C > (0 : ℝ), Ev (∀ s t : ℝ, s ≤ t → t-s ≤ B → Icc s t ⊆ I →
      ∀ u : Field ι, COn 6 u univ → (∀ τ, Torus.Per (slice u τ)) →
      ∀ R : ℝ,
      (∀ r ∈ Icc s t, ∃ p : State ι,
        (forcing c A r u).EqIn p (cross D r) ∧ (Y ι).Bd j p R) →
      (Y ι).Bd j (defect c D A t s u) (C * (t-s) * R)) := /-impl-/ by
  obtain ⟨C, hC, b⟩ := blocks hr B j
  obtain ⟨_, h⟩ := hr
  refine ⟨C, hC, ?_⟩
  evt [b, h] with b h
  intro s t hst hB hs u hu hp R hb
  rw [mul_comm C, mul_assoc]
  refine duhamel h hst hs hu hp ((Y ι).op_lower le_rfl) ?_
  intro r hr
  obtain ⟨p, e, bp⟩ := hb r hr
  refine ⟨p, bp.has.lower hj, e, (b t r ?_).bd bp⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
  exact (sub_le_sub_left hr.1 t).trans hB

/-- High-pass variant of `defect_bound`, allowing two-term estimates. -/
theorem defect_hi (hr : Ready c D I A) (B : ℝ)
    {j l : ℝ} (hj : 3 ≤ j) (hl : j ≤ l) :
    ∃ C > (0 : ℝ), Ev (∀ s t : ℝ, s ≤ t → t-s ≤ B → Icc s t ⊆ I →
      ∀ u : Field ι, COn 6 u univ → (∀ τ, Torus.Per (slice u τ)) →
      ∀ R S : ℝ,
      (∀ r ∈ Icc s t, ∃ p q : State ι,
        (forcing c A r u).EqIn (p + q) (cross D r) ∧
        (Y ι).Bd j p R ∧ (Y ι).Bd l q S) →
      ∀ M : ℝ, 1 ≤ M →
        (Y ι).Bd j (hi M (defect c D A t s u))
          (C * (t-s) * (R + S * M^(j-l)))) := /-impl-/ by
  obtain ⟨C, hC, b⟩ := blocks hr B j
  obtain ⟨F, hF, b'⟩ := blocks hr B l
  obtain ⟨_, h⟩ := hr
  let G := max C F
  refine ⟨G, hC.trans_le (le_max_left ..), ?_⟩
  evt [b, b', h] with b b' h
  intro s t hst hB hs u hu hp R S hb M hM
  rw [mul_comm G, mul_assoc]
  refine duhamel h hst hs hu hp (op_hi 3 M) ?_
  intro r hr
  obtain ⟨p, q, e, bp, bq⟩ := hb r hr
  have le : |t-r| ≤ B := by
    rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
    exact (sub_le_sub_left hr.1 t).trans hB
  have oj := (b t r le).mono (le_max_left C F)
  have ol := (b' t r le).mono (le_max_right C F)
  have comp := (op_hi j M).comp oj
  refine ⟨p+q, (bp.has.add (bq.has.lower hl)).lower hj, e, ?_⟩
  rw [← Function.comp_apply (f := hi M), comp.add bp.has (bq.has.lower hl)]
  have tail := op_hi_down (ι := ι) (one_pos.trans_le hM) hl
  exact ((comp.bd bp).add (tail.bd (ol.bd bq))).mono (by unfold G; exact le_of_eq (by ring))

end Ready

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

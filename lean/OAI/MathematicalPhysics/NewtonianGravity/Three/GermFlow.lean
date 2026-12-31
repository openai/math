module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.FlowSpec
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Near
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.VF.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Integral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Flows in local germs

See `FlowSpec` for the setting. First bring the flow theory to the level of analytic
germs:

* Characterize the spacetime flow by an ODE in germs (`isFlowPath_iff`), without any
  interval qualifications; this works by the tube lemma, since the relevant time intervals
  are compact.
* Develop the API for completeness, the spacetime group action and the exponential.
  In particular, small germs are complete.
* Fundamental theorem of calculus directly in germ estimates (`GEst.ftc`).

Then treat error bounds, commutation and adjoint paths, by rectification:

* A path with small ODE defect is close to the exact solution (`GComplete.near_orbit`).
  This gives stability of flows as well as (approximate) semiconjugacy.
* For flow of X and a second field Y, we differentiate the path of pullbacks of Y
  (`GComplete.dt_adPath`), in preparation for Lie expansions. We also obtain the flow
  product formula for commuting fields.

In the adjoint argument, in our bracket convention (`Vec`) and writing the flows of X and -X as
`φ, β`, lift X, Y to spacetime as `X' = (1,X), Y' = (0,Y)`. The pullback `φ_t^* Y` is
`Dβ(Y')` evaluated on the graph of `φ`. Its time derivative is thus the same evaluation of
`D(Dβ(Y'))(X') = Dβ([Y',X'])`, because `Dβ(X') = 0` by rectification. Thus this derivative
is exactly `φ_t^* [Y,X]`. As a bonus, the commuting case gives the usual
`D(φ_t)(Y) = Y ∘ φ_t`.

Finally: Taylor estimates (observables and adjoint).
-/

noncomputable section

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter Set Topology
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {ι κ E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {l : Filter ι} {u : Filter κ} {ρ : κ → ι} {S : Set E} {T : Set F}
  {ε : ι → ℝ} {X : LGerm l S E}

/-! ## Time differentiation -/

/-- Domain for a full real-time path. -/
abbrev TimesSpace (T : Set F) : Set (ℝ × F) := univ ×ˢ T

/-- Differentiate in the first (time) variable. -/
@[expose] def AGerm.dt {U : Set (ℝ × F)} (φ : LGerm l U E) : LGerm l U E :=
  φ.dir (.const (fun _ => (1, 0)))

omit [CompleteSpace F] in
theorem AGerm.Rep.dt_iff {U : Set (ℝ × F)} {φ : LGerm l U E} {P} (h : φ.Rep P) {Q} :
    φ.dt.Rep Q ↔
    ∀ᶠ z in (ADom.local l U).filter, HasDerivAt (fun t => P z.1 (t, z.2.2)) (Q z.1 z.2) z.2.1 := by
  let Q' := fun i x => fderiv ℝ (P i) x (1, 0)
  have hr : φ.dt.Rep Q' := h.dir (AGerm.const_rep _)
  have hd : ∀ᶠ z in (ADom.local l U).filter,
      HasDerivAt (fun t => P z.1 (t, z.2.2)) (Q' z.1 z.2) z.2.1 :=
    h.analytic.mono fun z ha => ha.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun t => (t, z.2.2)) z.2.1
      ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2))
  exact ⟨fun hQ => hd.mp ((hr.eventually hQ).mono fun _ e h' => h'.congr_deriv e),
    fun hQ => hr.congr ((hd.and hQ).mono fun _ hz => hz.1.unique hz.2)⟩

omit [CompleteSpace F] in
theorem AGerm.dt_rep {U : Set (ℝ × F)} {φ : LGerm l U E} {P} (h : φ.Rep P) :
    φ.dt.Rep (fun i z => deriv (fun t : ℝ => P i (t, z.2)) z.1) :=
  φ.dt.rep_ok.congr ((h.dt_iff.mp φ.dt.rep_ok).mono fun _ hz => hz.deriv.symm)

/-- Inclusion of a time slice. -/
@[expose] def LMap.tSlice (t : ℝ) : LMap l T (TimesSpace T) :=
  (LMap.const t (mem_univ _)).pair 1

theorem LMap.tSlice_rep (t : ℝ) :
    (tSlice (l := l) (T := T) t).Rep (fun _ x => (t, x)) :=
  (const_rep _ _).pair one_rep

/-- Evaluate a path at a fixed time. -/
@[expose] def LMap.atTime (φ : LMap l (TimesSpace T) S) (t : ℝ) : LMap l T S :=
  φ.comp (tSlice t)

theorem LMap.Rep.atTime {φ : LMap l (TimesSpace T) S} {P} (h : φ.Rep P) (t : ℝ) :
    (φ.atTime t).Rep (fun i x => P i (t, x)) :=
  h.comp (tSlice_rep t)

/-- A local spacetime condition holds along whole time segments. -/
theorem ADom.eventually_segment {F : Type} [TopologicalSpace F] {T : Set F}
    {P : ι × ℝ × F → Prop}
    (h : ∀ᶠ z in (ADom.local l (TimesSpace T)).filter, P z) :
    ∀ᶠ z in (ADom.local l (TimesSpace T)).filter,
      ∀ s ∈ uIcc 0 z.2.1, P (z.1, s, z.2.2) := by
  apply eventually_local.mpr
  rintro ⟨t, x⟩ hx
  obtain ⟨a, ha⟩ := exists_lt (min 0 t)
  obtain ⟨b, hb⟩ := exists_gt (max 0 t)
  rw [lt_min_iff] at ha
  rw [max_lt_iff] at hb
  have hp := eventually_time (K := Icc a b) isCompact_Icc h
  have ht : Tendsto (fun z => z.2.1) (l ×ˢ 𝓝 (t, x)) (𝓝 t) :=
    (continuous_fst.tendsto _).comp tendsto_snd
  filter_upwards [(prod_le_local hx) (tendsto_right.eventually hp),
    ht.eventually (Icc_mem_nhds ha.2 hb.2)] with z hz htz s hs
  exact hz s (uIcc_subset_Icc ⟨ha.1.le, hb.1.le⟩ htz hs)

/-! ## Orbits -/

/-- A path follows the field, starting at `f`. -/
structure IsOrbit (X : LGerm l S E) (f : LMap l T S)
    (φ : LMap l (TimesSpace T) S) : Prop where
  init : φ.atTime 0 = f
  ode : φ.toG.dt = X.pre φ

namespace IsOrbit

variable {f : LMap l T S} {φ : LMap l (TimesSpace T) S} {g : ι → F → E}
  {P : ι → ℝ × F → E} {v : ι → E → E}

theorem of_ode (hv : X.Rep v) (hg : f.Rep g) (hP : φ.Rep P)
    (h0 : ∀ᶠ z in (ADom.local l T).filter, P z.1 (0, z.2) = g z.1 z.2)
    (hd : ∀ᶠ z in (ADom.local l (TimesSpace T)).filter,
      HasDerivAt (fun t => P z.1 (t, z.2.2)) (v z.1 (P z.1 z.2)) z.2.1) :
    IsOrbit X f φ :=
  ⟨(hP.atTime _).eq hg h0,
    ((hv.pre hP).eq' (hP.dt_iff.mpr hd)).symm⟩

variable (h : IsOrbit X f φ)
include h

theorem zero (hg : f.Rep g) (hP : φ.Rep P) :
    ∀ᶠ z in (ADom.local l T).filter, P z.1 (0, z.2) = g z.1 z.2 :=
  (hP.atTime 0).eventually (h.init.symm ▸ hg)

theorem derivative (hv : X.Rep v) (hP : φ.Rep P) :
    ∀ᶠ z in (ADom.local l (TimesSpace T)).filter,
      HasDerivAt (fun t => P z.1 (t, z.2.2)) (v z.1 (P z.1 z.2)) z.2.1 :=
  (hP.dt_iff (Q := fun i => v i ∘ P i)).mp (by rw [h.ode]; exact hv.pre hP)

/-- Recover the ordinary flow description with any representatives. -/
theorem solves (hv : X.Rep v) (hg : f.Rep g) (hP : φ.Rep P) :
    ∀ᶠ z in (ADom.local l (TimesSpace T)).filter,
      z.2.1 ∈ (analyticField (v z.1)).times (g z.1 z.2.2) ∧
      (analyticField (v z.1)).flow z.2.1 (g z.1 z.2.2) = P z.1 z.2 := by
  filter_upwards [
    ADom.eventually_segment (hP.tendsto.eventually hv.analytic),
    ADom.eventually_segment (h.derivative hv hP),
    ADom.tendsto_right.eventually (h.zero hg hP)] with z hm hd hz
  exact VF.SolvesOn.flow_end (f := fun t => P z.1 (t, z.2.2))
    ⟨hm, fun t ht => (hd t ht).hasDerivWithinAt⟩ hz

theorem rep_flow (hv : X.Rep v) (hg : f.Rep g) :
    φ.Rep (fun i z => (analyticField (v i)).flow z.1 (g i z.2)) :=
  φ.rep_ok.congr ((h.solves hv hg φ.rep_ok).mono fun _ hz => hz.2.symm)

end IsOrbit

theorem IsOrbit.unique {f : LMap l T S} {φ ψ : LMap l (TimesSpace T) S}
    (h : IsOrbit X f φ) (h' : IsOrbit X f ψ) : φ = ψ :=
  (h.rep_flow X.rep_ok f.rep_ok).eq' (h'.rep_flow X.rep_ok f.rep_ok)

theorem isFlowPath_iff {φ : LMap l (TimesSpace S) S} :
    IsFlowPath X φ ↔ IsOrbit X 1 φ := by
  constructor
  · intro h
    exact IsOrbit.of_ode X.rep_ok LMap.one_rep (h.rep X.rep_ok)
      (.of_forall fun _ => VF.flow_zero ..)
      ((h.defined X.rep_ok).mono fun _ ht => VF.hasDerivAt_flow _ ht)
  · intro h
    exact ⟨fun hv => (h.solves hv LMap.one_rep φ.rep_ok).mono fun _ hz => hz.1,
      fun hv => h.rep_flow hv LMap.one_rep⟩

/-- Construct a complete germ by checking the ODE locally. -/
theorem IsFlowPath.of_ode {φ : LMap l (Set.univ (α := ℝ) ×ˢ S) S}
    {v P} (hv : X.Rep v) (hP : φ.Rep P)
    (h0 : ∀ᶠ z in (ADom.local l S).filter, P z.1 (0, z.2) = z.2)
    (hd : ∀ᶠ z in (ADom.local l (Set.univ ×ˢ S)).filter,
      HasDerivAt (fun t => P z.1 (t, z.2.2)) (v z.1 (P z.1 z.2)) z.2.1) :
    IsFlowPath X φ :=
  isFlowPath_iff.mpr (IsOrbit.of_ode hv LMap.one_rep hP h0 hd)

theorem IsFlowPath.reidx {φ : LMap l (Set.univ (α := ℝ) ×ˢ S) S}
    (h : IsFlowPath X φ) (hu : Tendsto ρ u l) :
    IsFlowPath (X.reidx hu) (φ.reidx hu) :=
  have h' := isFlowPath_iff.mp h
  of_ode (X.rep_ok.reidx hu) (φ.rep_ok.reidx hu)
    ((ADom.tendsto_local_reindex hu).eventually (h'.zero LMap.one_rep φ.rep_ok))
    ((ADom.tendsto_local_reindex hu).eventually (h'.derivative X.rep_ok φ.rep_ok))

/-! ## Flow, group law, exponential -/

namespace GComplete

variable (h : GComplete X)
include h

theorem path_orbit : IsOrbit X 1 h.path :=
  isFlowPath_iff.mp h.isFlowPath

theorem path_zero {P} (hP : h.path.Rep P) :
    ∀ᶠ z in (ADom.local l S).filter, P z.1 (0, z.2) = z.2 :=
  h.path_orbit.zero LMap.one_rep hP

theorem path_deriv {P v} (hP : h.path.Rep P) (hv : X.Rep v) :
    ∀ᶠ z in (ADom.local l (Set.univ ×ˢ S)).filter,
      HasDerivAt (fun t => P z.1 (t, z.2.2)) (v z.1 (P z.1 z.2)) z.2.1 :=
  h.path_orbit.derivative hv hP

theorem reidx (hu : Tendsto ρ u l) : GComplete (X.reidx hu) :=
  (h.isFlowPath.reidx hu).complete

open LMap

private theorem path_add_along {a b c : LMap l T (univ (α := ℝ))} {r : LMap l T S}
    {s t x} (hs : a.Rep s) (ht : b.Rep t) (hst : c.Rep (fun i y => s i y + t i y)) (hx : r.Rep x)
    {P} (hP : h.path.Rep P) :
    ∀ᶠ z in (ADom.local l T).filter,
      P z.1 (s z.1 z.2 + t z.1 z.2, x z.1 z.2) =
        P z.1 (s z.1 z.2, P z.1 (t z.1 z.2, x z.1 z.2)) := by
  have he := h.path_orbit.solves X.rep_ok one_rep hP
  have h2 := ht.pair hx
  filter_upwards [
    h2.tendsto.eventually he, (hst.pair hx).tendsto.eventually he,
    (hs.pair (hP.comp h2)).tendsto.eventually he] with z hy hxy h'
  exact hxy.2.symm.trans ((VF.flow_add _ hy.1 hxy.1).trans
    ((congrArg _ hy.2).trans h'.2))

theorem path_add {P} (hP : h.path.Rep P) :
    ∀ᶠ z in (ADom.local l ((Set.univ (α := ℝ × ℝ)) ×ˢ S)).filter,
      P z.1 (z.2.1.1 + z.2.1.2, z.2.2) = P z.1 (z.2.1.1, P z.1 (z.2.1.2, z.2.2)) := by
  have r (f : ℝ × ℝ → ℝ) (hf : ∀ x, AnalyticAt ℝ f x) :=
    (fixed_rep (l := l) (S := univ) f (fun x _ => hf x) (T := univ)
      (fun _ _ => trivial)).comp (fst_rep (T := S))
  exact h.path_add_along
    (r _ (fun _ => analyticAt_fst))
    (r _ (fun _ => analyticAt_snd))
    (r _ (fun _ => analyticAt_fst.add analyticAt_snd))
    snd_rep hP

theorem atTime_zero : h.path.atTime 0 = 1 := h.path_orbit.init

theorem atTime_add (s t : ℝ) :
    h.path.atTime (s + t) = h.path.atTime s * h.path.atTime t :=
  have r := h.path.rep_ok
  (r.atTime _).eq ((r.atTime s).mul (r.atTime t))
    (h.path_add_along (const_rep s (mem_univ _)) (const_rep t (mem_univ _))
      (const_rep (s + t) (mem_univ _)) one_rep r)

theorem atTime_one :
    h.path.atTime 1 = (flowExp X).val := by
  let u : (LGEnd l S)ˣ :=
    { val := h.path.atTime 1
      inv := h.path.atTime (-1)
      val_inv := by rw [← h.atTime_add, add_neg_cancel, h.atTime_zero]
      inv_val := by rw [← h.atTime_add, neg_add_cancel, h.atTime_zero] }
  exact congrArg Units.val (flowExp_eq_of_rep u ((h.isFlowPath.rep X.rep_ok).atTime 1)).symm

theorem path_one {P} (hP : h.path.Rep P) :
    (flowExp X).val.Rep (fun i x => P i (1, x)) := by
  rw [← h.atTime_one]
  exact hP.atTime _

theorem exp_rep {v} (hv : X.Rep v) :
    (flowExp X).val.Rep (fun i => (analyticField (v i)).flow 1) :=
  h.path_one (h.isFlowPath.rep hv)

theorem exp_reidx (hu : Tendsto ρ u l) :
    (flowExp X).val.reidx hu = (flowExp (X.reidx hu)).val :=
  ((h.exp_rep X.rep_ok).reidx hu).eq' ((h.reidx hu).exp_rep (X.rep_ok.reidx hu))

theorem orbit (f : LMap l T S) :
    IsOrbit X f (h.path.comp (LMap.fst.pair (f.comp LMap.snd))) := by
  have hr := fst_rep (S := univ (α := ℝ)) |>.pair (f.rep_ok.comp snd_rep)
  exact IsOrbit.of_ode X.rep_ok f.rep_ok (h.path.rep_ok.comp hr)
    (f.rep_ok.tendsto.eventually (h.path_zero h.path.rep_ok))
    (hr.tendsto.eventually (h.path_deriv h.path.rep_ok X.rep_ok))

/-- A complete field itself is bounded, by differentiation in time. -/
theorem est : GEst 1 X := by
  have he : GEst 1 h.path.toG.dt := by
    rw [← mul_one (1 : ι → ℝ)]
    exact h.path.est.dir (GEst.const_fixed _)
  rw [h.path_orbit.ode] at he
  have e : (X.pre h.path).pre (tSlice 0) = X :=
    ((X.rep_ok.pre h.path.rep_ok).pre (tSlice_rep _)).eq X.rep_ok
      ((h.path_zero h.path.rep_ok).mono fun _ e => congrArg _ e)
  exact e ▸ he.pre _

/-! ## Scaling -/

open Asymptotics

private theorem rescale (c : ι → ℝ) (hc : c =O[l] (1 : ι → ℝ))
    {Y : LGerm l S E} (hY : Y.Rep (fun i x => c i • X.rep i x)) {P} (hP : h.path.Rep P) :
    ∃ k : GComplete Y, k.path.Rep (fun i z => P i (z.1 * c i, z.2)) := by
  let a : LMap l (TimesSpace S) (univ (α := ℝ)) := LMap.fst
  have est := a.est.mul (GEst.const hc)
  rw [one_mul] at est
  let b := ofGEst _ est
  have hb : b.Rep (fun i z => z.1 * c i) :=
    AGerm.Rep.mul (show a.Rep _ from fst_rep) (AGerm.const_rep c)
  have hm := hb.pair snd_rep
  have hr := hP.comp hm
  have hp : IsFlowPath Y (h.path.comp (b.pair LMap.snd)) := by
    refine .of_ode hY hr ?_ ?_
    · filter_upwards [h.path_zero hP] with z hz
      change P z.1 (0 * c z.1, z.2) = _
      rw [zero_mul, hz]
    · filter_upwards [hm.tendsto.eventually (h.path_deriv hP X.rep_ok)] with z hz
      have hd : HasDerivAt (fun t => t * c z.1) (c z.1) z.2.1 :=
        ((hasDerivAt_id z.2.1).mul_const (c z.1)).congr_deriv (one_mul _)
      exact hz.scomp (h := fun t => t * c z.1) _ hd
  exact ⟨hp.complete, by rw [← hp.eq_path]; exact hr⟩

/-- Completeness after bounded time rescaling. -/
theorem scale (c : ι → ℝ) (hc : c =O[l] (1 : ι → ℝ)) :
    GComplete ((AGerm.const c : LGerm l S ℝ) • X) :=
  (h.rescale c hc ((AGerm.const_rep c).smul X.rep_ok) h.path.rep_ok).choose

theorem quicken (c : ι → ℝ) (hc : c =O[l] (1 : ι → ℝ)) {P} (hP : h.path.Rep P) :
    (h.scale c hc).path.Rep (fun i z => P i (z.1 * c i, z.2)) :=
  (h.rescale c hc ((AGerm.const_rep c).smul X.rep_ok) hP).choose_spec

theorem const_smul (t : ℝ) : GComplete (t • X) :=
  (h.rescale _ (isBigO_const_one ℝ t l) (X.rep_ok.const_smul t) h.path.rep_ok).choose

theorem exp_smul (t : ℝ) {P} (hP : h.path.Rep P) :
    (flowExp (t • X)).val.Rep (fun i x => P i (t, x)) :=
  have rp := (h.rescale _ (isBigO_const_one ℝ t l) (X.rep_ok.const_smul t) hP).choose_spec
  ((h.const_smul t).path_one rp).congr (.of_forall fun _ => by rw [one_mul])

theorem atTime_eq (t : ℝ) :
    h.path.atTime t = (flowExp (t • X)).val :=
  (h.path.rep_ok.atTime t).eq' (h.exp_smul t h.path.rep_ok)

theorem exp_add_smul (s t : ℝ) :
    flowExp ((s + t) • X) = flowExp (s • X) * flowExp (t • X) :=
  Units.ext (by rw [Units.val_mul, ← h.atTime_eq, ← h.atTime_eq, ← h.atTime_eq, h.atTime_add])

theorem neg : GComplete (-X) :=
  neg_one_smul ℝ X ▸ h.const_smul (-1)

theorem exp_neg : flowExp (-X) = (flowExp X)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  rw [Units.val_mul, ← h.atTime_one, ← neg_one_smul ℝ X,
    ← h.atTime_eq, ← h.atTime_add, neg_add_cancel, h.atTime_zero]
  rfl

theorem path_neg {P} (hP : h.path.Rep P) :
    h.neg.path.Rep (fun i z => P i (-z.1, z.2)) := by
  have hY : (-X).Rep (fun i x => (-1 : ℝ) • X.rep i x) :=
    X.rep_ok.neg.congr (.of_forall fun _ => (neg_one_smul _ _).symm)
  have rp := (h.rescale _ (isBigO_const_one ℝ (-1 : ℝ) l) hY hP).choose_spec
  exact rp.congr (.of_forall fun _ => by rw [mul_neg_one])

theorem neg_path_comp :
    h.neg.path.comp (LMap.fst.pair h.path) = LMap.snd :=
  have r := h.isFlowPath.rep X.rep_ok
  ((h.path_neg r).comp (fst_rep.pair r)).eq snd_rep
    ((h.isFlowPath.defined X.rep_ok).mono fun _ hz => VF.flow_neg _ hz)

theorem path_congr {X' : LGerm l S E} (h' : GComplete X') (e : X = X') :
    h.path = h'.path := by subst X'; rfl

theorem comp_neg_path :
    h.path.comp (LMap.fst.pair h.neg.path) = LMap.snd := by
  rw [← h.neg.neg.path_congr h (neg_neg _)]
  exact h.neg.neg_path_comp

end GComplete

theorem IsOrbit.eval_one {f : LMap l T S} {φ : LMap l (TimesSpace T) S}
    (h : IsOrbit X f φ) (hx : GComplete X) :
    φ.atTime 1 = (flowExp X).val.comp f :=
  ((h.rep_flow X.rep_ok f.rep_ok).atTime _).eq' ((hx.exp_rep X.rep_ok).comp f.rep_ok)

/-! ## Examples -/

open LMap

theorem zero_isFlowPath :
    IsFlowPath (0 : LGerm l S E) LMap.snd :=
  .of_ode AGerm.zero_rep snd_rep (.of_forall fun _ => rfl)
    (.of_forall fun _ => hasDerivAt_const _ _)

theorem zero_complete : GComplete (0 : LGerm l S E) :=
  zero_isFlowPath.complete

@[simp] theorem flowExp_zero : flowExp (0 : LGerm l S E) = 1 := by
  apply Units.ext
  rw [← zero_complete.atTime_one, ← zero_isFlowPath.eq_path]
  exact (snd_rep.atTime _).eq' one_rep

/-- A small analytic field is complete: the analytic flow estimates apply in every chart. -/
theorem GSmall.complete (h : GSmall X) : GComplete X := by
  obtain ⟨w, hw, he⟩ := h
  let V i := analyticField (X.rep i)
  let P (i) (z : ℝ × E) := (V i).flow z.1 z.2
  have hs (z : ℝ × E) (hz : z ∈ TimesSpace S) :
      (∀ᶠ p in l ×ˢ 𝓝 z, p.2.1 ∈ (V p.1).times p.2.2) ∧
      AEst l (fun _ => z) 1 (fun i y => P i y - y.2) w := by
    rw [← near_const z]
    exact VF.aEst_flow_small V (by
      rw [near_const]
      exact ADom.eventually_local.mp X.analytic_rep _ hz.2) (he _ hz.2) hw z.1
  obtain ⟨φ, hφ, _⟩ := exists_near (S := TimesSpace S) (ψ := P) snd_rep
    (fun z hz => (hs z hz).2) hw
  exact (IsFlowPath.of_ode X.rep_ok hφ
    (.of_forall fun _ => VF.flow_zero ..)
    (ADom.eventually_local.mpr fun z hz => (hs z hz).1.mono fun _ ht =>
      VF.hasDerivAt_flow _ ht)).complete

/-! ## Fundamental theorem in germ estimates -/

omit [CompleteSpace E] [CompleteSpace F] in
theorem gest_zero_iff (p : LGerm l T E) : GEst 0 p ↔ p = 0 := by
  refine ⟨fun h => p.rep_ok.eq AGerm.zero_rep
    (ADom.eventually_local.mpr fun x hx => ?_), by rintro rfl; exact GEst.zero⟩
  exact Asymptotics.isBigO_zero_right_iff.mp
    (LocEst.move h (u := l ×ˢ 𝓝 x) tendsto_fst (.of_tendsto tendsto_snd hx)).isBigO

theorem LMap.near_zero_iff (f g : LMap l T S) :
    Near 0 f g ↔ f = g :=
  (gest_zero_iff _).trans (sub_eq_zero.trans ⟨LMap.ext, congrArg _⟩)

variable {p : LGerm l (TimesSpace T) E}

-- Represent the difference exactly, by integrating along segments (no growth assumption).
private theorem ftc_rep {Q} (h : p.dt.Rep Q) :
    (p - (p.pre (tSlice 0)).pre LMap.snd).Rep
      (fun i z => ∫ t in 0..z.1, Q i (t, z.2)) := by
  refine (p.rep_ok.sub ((p.rep_ok.pre (tSlice_rep _)).pre snd_rep)).congr ?_
  filter_upwards [
    ADom.eventually_segment (p.rep_ok.dt_iff.mp h),
    ADom.eventually_segment h.analytic] with z hd ha
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable fun t ht =>
      ((ha t ht).continuousAt.comp (f := fun x => (x, z.2.2))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)).symm

/-- Fundamental theorem with an analytic error weight. -/
theorem GEst.ftc (h : GEst ε p.dt) :
    GEst ε (p - (p.pre (tSlice 0)).pre LMap.snd) := by
  -- Integrate after reparametrizing by the fixed interval [0,1].
  let U := TimesSpace T ×ˢ (univ : Set ℝ)
  let f (x : (ℝ × F) × ℝ) := (x.2 * x.1.1, x.1.2)
  have ha (x) : AnalyticAt ℝ f x :=
    (analyticAt_snd.mul (analyticAt_fst.comp analyticAt_fst)).prod
      (analyticAt_snd.comp analyticAt_fst)
  let r : LMap l U (TimesSpace T) :=
    fixed f (fun x _ => ha x) (fun _ hx => ⟨trivial, hx.1.2⟩)
  have hr : r.Rep (fun _ => f) := fixed_rep ..
  have hp := p.dt.rep_ok
  refine (ftc_rep hp).gest fun z hz => ?_
  have hi := aEst_intervalIntegral (x := fun _ => z) (a := 0) (b := 1)
    (fun _ _ => (h.pre r).aest (hp.pre hr) ⟨hz, trivial⟩)
  rw [← one_mul ε]
  refine ((LMap.fst.est.aest fst_rep hz).smul hi).congr (.of_forall fun y => ?_)
  have e := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun s => p.dt.rep y.1 (s, y.2.2)) y.2.1
  rw [zero_mul, one_mul] at e
  exact e.symm

theorem GEst.ftc_time (h : GEst ε p.dt) (t : ℝ) :
    GEst ε (p.pre (tSlice t) - p.pre (tSlice 0)) :=
  have e := ((p.rep_ok.sub ((p.rep_ok.pre (tSlice_rep 0)).pre snd_rep)).pre
    (tSlice_rep t)).eq'
      ((p.rep_ok.pre (tSlice_rep t)).sub (p.rep_ok.pre (tSlice_rep 0)))
  e ▸ (h.ftc.pre (tSlice t))

theorem AGerm.eq_initial_of_dt_zero (h : p.dt = 0) :
    p = (p.pre (tSlice 0)).pre LMap.snd :=
  sub_eq_zero.mp ((gest_zero_iff _).mp (((gest_zero_iff _).mpr h).ftc))

end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter LMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {ι E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter ι} {S : Set E} {T : Set F} {U : Set G}
  {ε : ι → ℝ} {X : LGerm l S E}

/-! ## Chain rules -/

namespace PathCalc

theorem pre_one (a : LGerm l S H) : a.pre 1 = a :=
  (a.rep_ok.pre one_rep).eq' a.rep_ok

theorem zero_pre (f : LMap l T S) : (0 : LGerm l S H).pre f = 0 :=
  (AGerm.zero_rep.pre f.rep_ok).eq' AGerm.zero_rep

theorem pre_pre (a : LGerm l S H) (f : LMap l T S) (g : LMap l U T) :
    (a.pre f).pre g = a.pre (f.comp g) :=
  ((a.rep_ok.pre f.rep_ok).pre g.rep_ok).eq'
    (a.rep_ok.pre (f.rep_ok.comp g.rep_ok))

theorem pre_pre_time (a : LGerm l S H) (p : LMap l (TimesSpace T) S) (t : ℝ) :
    (a.pre p).pre (tSlice t) = a.pre (p.atTime t) :=
  pre_pre ..

theorem est_pre_sub {a b : LGerm l S H} (h : GEst ε (a - b)) (f : LMap l T S) :
    GEst ε (a.pre f - b.pre f) := by
  change GEst ε (AGerm.pullL f.into a - AGerm.pullL f.into b)
  rw [← map_sub]
  exact h.pre f

/-- Chain rule comparing derivatives in two directions, through any LMap. -/
theorem pre_dir_sub (a : LGerm l S G) (f : LMap l T S) (X : LGerm l S E) (Y : LGerm l T F) :
    (a.pre f).dir Y - (a.dir X).pre f =
      (a.der.pre f).app (f.toG.dir Y - X.pre f) := by
  have ra := a.rep_ok; have rf := f.rep_ok; have rx := X.rep_ok; have ry := Y.rep_ok
  refine (((ra.pre rf).dir ry).sub ((ra.dir rx).pre rf)).eq
    ((ra.der.pre rf).app ((rf.dir ry).sub (rx.pre rf))) ?_
  filter_upwards [rf.tendsto.eventually ra.analytic, rf.analytic] with z ha hf
  rw [fderiv_comp _ ha.differentiableAt hf.differentiableAt, map_sub]
  rfl

theorem pre_dir (a : LGerm l S G) {f : LMap l T S} {Y : LGerm l T F}
    (e : f.toG.dir Y = X.pre f) :
    (a.pre f).dir Y = (a.dir X).pre f := by
  apply sub_eq_zero.mp
  rw [pre_dir_sub, e, sub_self]
  exact map_zero (AGerm.appL _)

theorem dt_pre (a : LGerm l S G) {p : LMap l (TimesSpace T) S} (e : p.toG.dt = X.pre p) :
    (a.pre p).dt = (a.dir X).pre p :=
  pre_dir a e

private theorem est_dt_pre (a : LMap l S U) {p : LMap l (TimesSpace T) S}
    (h : GEst ε (p.toG.dt - X.pre p)) :
    GEst ε ((a.comp p).toG.dt - (a.toG.dir X).pre p) := by
  change GEst ε ((a.toG.pre p).dir (AGerm.const (fun _ => (1, 0))) - _)
  rw [pre_dir_sub, ← one_mul ε]
  exact (a.est.der.pre p).app h

/-! ## Spacetime -/

private def along (c : ℝ) (X : LGerm l S E) : LGerm l (TimesSpace S) (ℝ × E) :=
  (AGerm.const (fun _ => c)).pair (X.pre LMap.snd)

private def graph (p : LMap l (TimesSpace T) S) : LMap l (TimesSpace T) (TimesSpace S) :=
  LMap.fst.pair p

private theorem graph_rep {p : LMap l (TimesSpace T) S} {P} (hp : p.Rep P) :
    (graph p).Rep (fun i z => (z.1, P i z)) :=
  fst_rep.pair hp

private theorem along_rep (c : ℝ) {v} (hv : X.Rep v) :
    (along c X).Rep (fun i z => (c, v i z.2)) :=
  (AGerm.const_rep _).pair (hv.pre snd_rep)

variable {p : LMap l (TimesSpace T) S}

private theorem dt_graph_error (h : GEst ε (p.toG.dt - X.pre p)) :
    GEst ε ((graph p).toG.dt - (along 1 X).pre (graph p)) := by
  have rp := p.rep_ok
  have rg := graph_rep rp
  have rt := p.toG.dt.rep_ok
  have rd := (rg.dt_iff (Q := fun i z => (1, p.toG.dt.rep i z))).mpr
    ((rp.dt_iff.mp rt).mono fun z hz => (hasDerivAt_id z.2.1).prodMk hz)
  have e : (graph p).toG.dt - (along 1 X).pre (graph p) =
      AGerm.pair 0 (p.toG.dt - X.pre p) :=
    (rd.sub ((along_rep 1 X.rep_ok).pre rg)).eq
      (AGerm.zero_rep.pair (rt.sub (X.rep_ok.pre rp)))
      (.of_forall fun _ => Prod.ext (sub_self _) rfl)
  rw [e]
  exact GEst.zero.pair h

private theorem dt_graph (h : p.toG.dt = X.pre p) :
    (graph p).toG.dt = (along 1 X).pre (graph p) :=
  sub_eq_zero.mp ((gest_zero_iff _).mp
    (dt_graph_error ((gest_zero_iff _).mpr (sub_eq_zero.mpr h))))

private theorem dt_snd :
    (LMap.snd : LMap l (TimesSpace S) S).toG.dt = 0 :=
  (snd_rep.dt_iff.mpr (.of_forall fun _ => hasDerivAt_const _ _)).eq' AGerm.zero_rep

private theorem snd_graph (p : LMap l (TimesSpace T) S) :
    LMap.snd.comp (graph p) = p :=
  (snd_rep.comp (graph_rep p.rep_ok)).eq' p.rep_ok

private theorem graph_snd : graph (LMap.snd : LMap l (TimesSpace S) S) = 1 :=
  (graph_rep snd_rep).eq' one_rep

private theorem graph_comp (q : LMap l (TimesSpace S) U) (p : LMap l (TimesSpace T) S) :
    (graph q).comp (graph p) = graph (q.comp (graph p)) :=
  ((graph_rep q.rep_ok).comp (graph_rep p.rep_ok)).eq'
    (graph_rep (q.rep_ok.comp (graph_rep p.rep_ok)))

private theorem at_graph (q : LMap l (TimesSpace S) U) (p : LMap l (TimesSpace T) S) (t : ℝ) :
    (q.comp (graph p)).atTime t = (q.atTime t).comp (p.atTime t) :=
  ((q.rep_ok.comp (graph_rep p.rep_ok)).atTime t).eq'
    ((q.rep_ok.atTime t).comp (p.rep_ok.atTime t))

private theorem near_graph {q : LMap l (TimesSpace T) S} (h : Near ε p q) :
    Near ε (graph p) (graph q) := by
  have e : (graph p).toG - (graph q).toG = AGerm.pair 0 (p.toG - q.toG) :=
    ((graph_rep p.rep_ok).sub (graph_rep q.rep_ok)).eq
      (AGerm.zero_rep.pair (p.rep_ok.sub q.rep_ok))
      (.of_forall fun _ => Prod.ext (sub_self _) rfl)
  rw [Near, e]
  exact GEst.zero.pair h

end PathCalc

open PathCalc

/-! ## Rectification -/

namespace GComplete

variable (h : GComplete X)
include h

theorem dt_pull (a : LGerm l S G) :
    (a.pre h.path).dt = (a.dir X).pre h.path :=
  dt_pre a h.path_orbit.ode

private theorem pre_cancel (a : LGerm l (TimesSpace S) H) :
    (a.pre (graph h.path)).pre (graph h.neg.path) = a := by
  have e : h.path.comp (graph h.neg.path) = LMap.snd := h.comp_neg_path
  rw [pre_pre, graph_comp, e, graph_snd, pre_one]

/-- The backward chart is constant along spacetime trajectories. -/
private theorem rectifies :
    h.neg.path.toG.dir (along 1 X) = 0 := by
  have e : h.neg.path.toG.pre (graph h.path) = LMap.snd.toG :=
    congrArg LMap.toG h.neg_path_comp
  refine (h.pre_cancel _).symm.trans ?_
  rw [← dt_pre _ (dt_graph h.path_orbit.ode), e, dt_snd, zero_pre]

/-- If the differential defect is small, compare with the exact solution. -/
theorem near_orbit (p : LMap l (TimesSpace T) S) {f : LMap l T S}
    (init : p.atTime 0 = f) (he : GEst ε (p.toG.dt - X.pre p)) :
    Near ε p (h.path.comp (LMap.fst.pair (f.comp LMap.snd))) := by
  -- Pull back along the flow, rectifying: the pulled-back path q is nearly constant.
  let q := h.neg.path.comp (graph p)
  have dq : GEst ε q.toG.dt := by
    have r := est_dt_pre h.neg.path (dt_graph_error he)
    rw [h.rectifies, zero_pre, sub_zero] at r
    exact r
  have e₀ : q.atTime 0 = f := by
    rw [at_graph, init, h.neg.atTime_zero]
    exact ident_comp _
  have hn : Near ε q ((q.atTime 0).comp LMap.snd) := dq.ftc
  -- Push forward again, preserving the estimate.
  have r := (Near.refl _ h.path).comp (near_graph hn)
  have eq : h.path.comp (graph q) = p := by
    rw [← graph_comp, ← comp_assoc]
    have e : h.path.comp (graph h.neg.path) = LMap.snd := h.comp_neg_path
    rw [e, snd_graph]
  rw [eq, e₀] at r
  exact r

theorem near_exp (p : LMap l (TimesSpace T) S) {f : LMap l T S}
    (init : p.atTime 0 = f) (he : GEst ε (p.toG.dt - X.pre p)) :
    Near ε (p.atTime 1) ((flowExp X).val.comp f) := by
  rw [← (h.orbit f).eval_one h]
  exact (h.near_orbit p init he).comp (.refl _ (tSlice 1))

end GComplete

/-! ## Stability and semiconjugacy -/

theorem flow_path_near (h : GComplete X) {Y : LGerm l S E} (k : GComplete Y)
    (he : GEst ε (X - Y)) :
    LMap.Near ε h.path k.path := by
  have r : Near ε h.path (k.path.comp (graph ((1 : LGEnd l S).comp LMap.snd))) :=
    k.near_orbit _ h.atTime_zero (by
      rw [h.path_orbit.ode]
      exact est_pre_sub he _)
  have e : (1 : LGEnd l S).comp (LMap.snd : LMap l (TimesSpace S) S) = LMap.snd :=
    ident_comp _
  have e' : k.path.comp 1 = k.path := comp_ident _
  rw [e, graph_snd, e'] at r
  exact r

theorem flow_near (h : GComplete X) {Y : LGerm l S E} (k : GComplete Y)
    (he : GEst ε (X - Y)) :
    LMap.Near ε (flowExp X).val (flowExp Y).val := by
  rw [← h.atTime_one, ← k.atTime_one]
  exact (flow_path_near h k he).comp (.refl _ (tSlice 1))

theorem flow_near_one (h : GComplete X) (he : GEst ε X) :
    LMap.Near ε (flowExp X).val 1 := by
  have r := flow_near h zero_complete (by rw [sub_zero]; exact he)
  rw [flowExp_zero] at r
  exact r

theorem LMap.atTime_comp_out (f : LMap l S T) (p : LMap l (TimesSpace U) S) (t : ℝ) :
    (f.comp p).atTime t = f.comp (p.atTime t) :=
  comp_assoc ..

/-- Approximate semiconjugacy for complete fields. -/
theorem flow_near_semiconj (h : GComplete X) {Y : LGerm l T F} (k : GComplete Y)
    (f : LMap l S T) (he : GEst ε (f.toG.dir X - Y.pre f)) :
    LMap.Near ε (f.comp (flowExp X).val) ((flowExp Y).val.comp f) := by
  rw [← h.atTime_one, ← atTime_comp_out]
  apply k.near_exp
  · rw [atTime_comp_out, h.atTime_zero]
    exact comp_ident _
  · rw [← pre_pre]
    change GEst ε ((f.toG.pre h.path).dt - _)
    rw [h.dt_pull]
    exact est_pre_sub he _

theorem flow_semiconj (h : GComplete X) {Y : LGerm l T F} (k : GComplete Y)
    (f : LMap l S T) (he : f.toG.dir X = Y.pre f) :
    f.comp (flowExp X).val = (flowExp Y).val.comp f :=
  (near_zero_iff ..).mp
    (flow_near_semiconj h k f (by rw [he, sub_self]; exact GEst.zero))

theorem flow_near_one_at (h : GComplete X) (f : LMap l T S) (he : GEst ε (X.pre f)) :
    LMap.Near ε ((flowExp X).val.comp f) f := by
  have r := flow_near_semiconj zero_complete h f (by
    rw [AGerm.dir_zero, zero_sub]
    exact he.neg)
  have e : f.comp 1 = f := comp_ident _
  rw [flowExp_zero, Units.val_one, e] at r
  exact r.symm

/-! ## Adjoint -/

namespace PathCalc

variable (X Y : LGerm l S E)

private theorem snd_dir_along (c : ℝ) :
    LMap.snd.toG.dir (along c X) = X.pre LMap.snd :=
  (snd_rep.dir (along_rep c X.rep_ok)).eq (X.rep_ok.pre snd_rep)
    (.of_forall fun _ => by rw [fderiv_snd]; rfl)

omit [CompleteSpace E] in
private theorem pair_dir (a : LGerm l S F) (b : LGerm l S G) :
    (a.pair b).dir X = (a.dir X).pair (b.dir X) := by
  have ra := a.rep_ok
  have rb := b.rep_ok
  refine ((ra.pair rb).dir X.rep_ok).eq ((ra.dir X.rep_ok).pair (rb.dir X.rep_ok)) ?_
  filter_upwards [ra.analytic, rb.analytic] with z ha hb
  rw [(ha.differentiableAt.hasFDerivAt.prodMk hb.differentiableAt.hasFDerivAt).fderiv]
  rfl

private theorem along_dir (c d : ℝ) :
    (along c X).dir (along d Y) = along 0 (X.dir Y) := by
  rw [along, pair_dir, AGerm.const_dir, pre_dir _ (snd_dir_along ..)]
  rfl

private theorem along_sub (c d : ℝ) :
    along c X - along d Y = along (c - d) (X - Y) :=
  ((along_rep c X.rep_ok).sub (along_rep d Y.rep_ok)).eq'
    (along_rep _ (X.rep_ok.sub Y.rep_ok))

private theorem vb_along (c d : ℝ) :
    AGerm.vb (along c X) (along d Y) = along 0 (X.dir Y - Y.dir X) := by
  rw [AGerm.vb_apply, along_dir, along_dir, along_sub, sub_self]

private theorem slice_dir (t : ℝ) :
    (tSlice t).toG.dir X = (along 0 X).pre (tSlice t) := by
  refine ((tSlice_rep t).dir X.rep_ok).eq
    ((along_rep 0 X.rep_ok).pre (tSlice_rep t)) (.of_forall fun z => ?_)
  change fderiv ℝ (fun x => (t, id x)) z.2 _ = _
  rw [((hasFDerivAt_const t z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id z.2)).fderiv]
  rfl

end PathCalc

namespace GComplete

variable (h : GComplete X) (Y : LGerm l S E)
include h

/-- Path of pullbacks of Y by the flow of X. The defining expression is
`D β (0,Y)` evaluated on the graph of the flow; here `β` is the flow of -X. -/
def adPath : LGerm l (TimesSpace S) E :=
  (h.neg.path.toG.dir (along 0 Y)).pre (graph h.path)

theorem dt_adPath :
    (h.adPath Y).dt = h.adPath (Y.dir X - X.dir Y) := by
  rw [adPath, adPath, dt_pre _ (dt_graph h.path_orbit.ode), ← vb_along Y X 0 1,
    AGerm.dir_vb, h.rectifies, AGerm.zero_dir, sub_zero]

variable {Y} in
theorem est_adPath (hY : GEst ε Y) :
    GEst ε (h.adPath Y) := by
  have hv : GEst ε (along 0 Y) :=
    GEst.zero.pair (hY.pre LMap.snd)
  rw [← one_mul ε]
  exact (h.neg.path.est.dir hv).pre _

private theorem adPath_back :
    (h.adPath Y).pre (graph h.neg.path) = h.neg.path.toG.dir (along 0 Y) :=
  h.pre_cancel _

/-- At fixed time, the path indeed gives the pullback. Equivalently Y is pushed
forward to this path by the inverse flow at that time. -/
theorem adPath_slice (t : ℝ) :
    ((h.adPath Y).pre (tSlice t)).pre (h.neg.path.atTime t) =
      (h.neg.path.atTime t).toG.dir Y := by
  have rp := h.neg.path.rep_ok
  have e : (tSlice t).comp (h.neg.path.atTime t) = (graph h.neg.path).comp (tSlice t) :=
    ((tSlice_rep t).comp (rp.atTime t)).eq' ((graph_rep rp).comp (tSlice_rep t))
  rw [pre_pre, e, ← pre_pre, h.adPath_back, ← pre_dir _ (slice_dir Y t)]
  rfl

theorem adPath_initial :
    (h.adPath Y).pre (tSlice 0) = Y := by
  have e := h.adPath_slice Y 0
  rw [h.neg.atTime_zero, pre_one] at e
  rw [e]
  exact (one_rep.dir Y.rep_ok).eq Y.rep_ok
    (.of_forall fun _ => by rw [fderiv_id]; rfl)

/-! ## Commuting flows -/

private theorem neg_carries (e : X.dir Y = Y.dir X) :
    h.neg.path.toG.dir (along 0 Y) = Y.pre h.neg.path := by
  have hz : (h.adPath Y).dt = 0 := by
    rw [dt_adPath, e, sub_self]
    exact (gest_zero_iff _).mp (h.est_adPath GEst.zero)
  rw [← h.adPath_back, AGerm.eq_initial_of_dt_zero hz, adPath_initial, pre_pre, snd_graph]

private theorem carries (e : X.dir Y = Y.dir X) :
    h.path.toG.dir (along 0 Y) = Y.pre h.path := by
  rw [← h.neg.neg.path_congr h (neg_neg _)]
  exact h.neg.neg_carries _ (by rw [AGerm.neg_dir, AGerm.dir_neg, e])

private theorem add_flow (k : GComplete Y) (e : X.dir Y = Y.dir X) :
    IsFlowPath (X + Y) (h.path.comp (graph k.path)) := by
  have he : along 1 Y = AGerm.const (fun _ => (1, 0)) + along 0 Y :=
    (along_rep 1 Y.rep_ok).eq ((AGerm.const_rep _).add (along_rep 0 Y.rep_ok))
      (.of_forall fun _ => Prod.ext (add_zero _).symm (zero_add _).symm)
  apply isFlowPath_iff.mpr
  refine ⟨?_, ?_⟩
  · rw [at_graph, h.atTime_zero, k.atTime_zero]
    exact ident_comp _
  · change (h.path.toG.pre (graph k.path)).dt = _
    rw [dt_pre _ (dt_graph k.path_orbit.ode), ← pre_pre, he, AGerm.dir_add,
      h.carries Y e]
    change (h.path.toG.dt + _).pre _ = _
    rw [h.path_orbit.ode]
    exact congrArg (·.pre (graph k.path)) (map_add (AGerm.pullL h.path.into) X Y).symm

end GComplete

/-- Two commuting complete germs. -/
theorem flow_add_of_comm (h : GComplete X) {Y : LGerm l S E} (k : GComplete Y)
    (e : X.dir Y = Y.dir X) :
    GComplete (X + Y) ∧ flowExp (X + Y) = flowExp X * flowExp Y := by
  have r := h.add_flow Y k e
  refine ⟨r.complete, Units.ext ?_⟩
  rw [Units.val_mul, ← r.complete.atTime_one, ← r.eq_path,
    at_graph, h.atTime_one, k.atTime_one]
  rfl

end OAI.MathematicalPhysics.NewtonianGravity.Three

end
end

/-!
## Taylor expansion along a local germ flow

* Lie expansion of observable (`GComplete.taylor`).
* Adjoint expansion. Application to transporting one flow through another by a
  truncated adjoint (`BCH.transport_flow`).

Both are instances of a Taylor theorem directly on analytic estimates. The remainder
is bounded (in local analytic norms, with small domain shrinkage implicit in germs)
by control of the first neglected quantity.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

noncomputable section

open Filter Finset LMap PathCalc
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {ι E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {l : Filter ι} {S : Set E} {w : ι → ℝ} {X : LGerm l S E} {f : LGerm l S F}

/-! ### Taylor estimate for paths -/

namespace PathCalc

private def wgt (n : ℕ) : LGerm l (TimesSpace S) ℝ :=
  (n.factorial : ℝ)⁻¹ • ((1 - (LMap.fst : LMap l (TimesSpace S) Set.univ).toG) ^ n)

private theorem wgt_rep (n : ℕ) :
    (wgt (l := l) (S := S) n).Rep (fun _ z => (n.factorial : ℝ)⁻¹ * (1 - z.1) ^ n) :=
  ((AGerm.one_rep.sub fst_rep).pow n).const_smul _

private theorem wgt_zero : wgt (l := l) (S := S) 0 = 1 := by
  rw [wgt, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]

private theorem wgt_est (n : ℕ) : GEst 1 (wgt (l := l) (S := S) n) := by
  rw [← one_pow n]
  exact ((GEst.one.sub LMap.fst.est).pow n).const_smul _

private theorem wgt_dt (n : ℕ) :
    (wgt (l := l) (S := S) (n + 1)).dt = -wgt n := by
  symm
  refine (wgt_rep n).neg.eq' ((wgt_rep _).dt_iff.mpr (.of_forall fun z => ?_))
  refine ((((hasDerivAt_id z.2.1).const_sub 1).pow (n + 1)).const_mul
    ((n + 1).factorial : ℝ)⁻¹).congr_deriv ?_
  rw [Nat.add_sub_cancel, mul_neg_one, mul_neg, ← mul_assoc, Nat.factorial_succ, Nat.cast_mul,
    mul_inv_rev, mul_assoc (n.factorial : ℝ)⁻¹, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr
      (Nat.succ_ne_zero n)), mul_one]
  rfl

private theorem correct_dt {n : ℕ} {r p : LGerm l (TimesSpace S) F}
    (e : r.dt = wgt (l := l) (S := S) n • p) :
    (r + wgt (l := l) (S := S) (n + 1) • p).dt = wgt (l := l) (S := S) (n + 1) • p.dt := by
  unfold AGerm.dt at e ⊢
  rw [AGerm.add_dir, e, AGerm.smul_dir]
  change _ + (_ + (wgt (l := l) (S := S) _).dt • p) = _
  rw [wgt_dt, neg_smul, add_left_comm, add_neg_cancel, add_zero]

omit [CompleteSpace F] in
private theorem correct_slice (n : ℕ) (r p : LGerm l (TimesSpace S) F) (t : ℝ) :
    (r + wgt (l := l) (S := S) n • p).pre (tSlice t) =
      r.pre (tSlice t) + ((n.factorial : ℝ)⁻¹ * (1 - t) ^ n) • p.pre (tSlice t) :=
  have hr := r.rep_ok
  have hp := p.rep_ok
  have hs := tSlice_rep (l := l) (T := S) t
  ((hr.add ((wgt_rep n).smul hp)).pre hs).eq'
    ((hr.pre hs).add ((hp.pre hs).const_smul _))

variable (p : ℕ → LGerm l (TimesSpace S) F) (next : ∀ i, (p i).dt = p (i + 1))
include next

-- Construct the path given by formally Taylor expanding from t to 1.
private theorem correct (n : ℕ) :
    ∃ r : LGerm l (TimesSpace S) F,
      r.pre (tSlice 1) = (p 0).pre (tSlice 1) ∧
      r.pre (tSlice 0) =
        ∑ i ∈ range (n + 1), (i.factorial : ℝ)⁻¹ • (p i).pre (tSlice 0) ∧
      r.dt = wgt (l := l) (S := S) n • p (n + 1) := by
  induction n with
  | zero =>
      exact ⟨p 0, rfl,
        by rw [sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul],
        by rw [next, wgt_zero, one_smul]⟩
  | succ n ih =>
      obtain ⟨r, h1, h0, hd⟩ := ih
      refine ⟨r + wgt (l := l) (S := S) (n + 1) • p (n + 1), ?_, ?_, ?_⟩
      · rw [correct_slice, h1, sub_self, pow_succ, mul_zero, mul_zero, zero_smul, add_zero]
      · rw [sum_range_succ, correct_slice, h0, sub_zero, one_pow, mul_one]
      · rw [correct_dt hd, next]

/-- Path Taylor estimate, with error controlled in the same germ norms. -/
theorem taylor (k : ℕ) (hw : GEst w (p k)) :
    GEst w ((p 0).pre (tSlice 1) -
      ∑ i ∈ range k, (i.factorial : ℝ)⁻¹ • (p i).pre (tSlice 0)) := by
  cases k with
  | zero =>
      rw [range_zero, sum_empty, sub_zero]
      exact hw.pre _
  | succ n =>
      obtain ⟨r, h1, h0, hd⟩ := correct p next n
      rw [← h1, ← h0]
      apply GEst.ftc_time
      rw [hd, ← one_mul w]
      exact (wgt_est n).smul hw

end PathCalc

/-! ### Expansion of observables -/

/-- Repeated directional differentiation. -/
@[expose] def iterDir (X : LGerm l S E) (f : LGerm l S F) : ℕ → LGerm l S F
  | 0 => f
  | n + 1 => (iterDir X f n).dir X

/-- Finite Lie expansion along the flow with remainder bounded via next derivative. -/
theorem GComplete.taylor (h : GComplete X) {n : ℕ} (hw : GEst w (iterDir X f (n + 1))) :
    GEst w (f.pre (flowExp X).val -
      ∑ i ∈ range (n + 1), (i.factorial : ℝ)⁻¹ • iterDir X f i) := by
  have hr := PathCalc.taylor (fun i => (iterDir X f i).pre h.path)
    (fun i => h.dt_pull _) (n + 1) (hw.pre _)
  simp only [pre_pre_time, h.atTime_one, h.atTime_zero, pre_one] at hr
  exact hr

theorem GComplete.est_pre_sub (h : GComplete X) (hw : GEst w (f.dir X)) :
    GEst w (f.pre (flowExp X).val - f) := by
  simpa [iterDir] using h.taylor (n := 0) (f := f) hw

namespace BCH

/-! ### Adjoint and transport -/

variable {Y : LGerm l S E}

/-- Carry X through the inverse flow of Y. -/
private theorem carry (h : GComplete Y) {k : ℕ} (est : GEst w (vecIter k (-Y) X)) :
    GEst w ((flowExp (-Y)).val.toG.dir X -
      (vecExp k (-Y) X).pre (flowExp (-Y)).val) := by
  let Z i := vecIter i (-Y) X
  have next (i) : (h.adPath (Z i)).dt = h.adPath (Z (i + 1)) := by
    dsimp only [Z]
    rw [h.dt_adPath, vecIter_succ, AGerm.vb_apply, AGerm.neg_dir,
      AGerm.dir_neg, neg_sub_neg]
  have hr := PathCalc.taylor (fun i => h.adPath (Z i)) next k (h.est_adPath est)
  simp only [h.adPath_initial] at hr
  rw [← h.neg.atTime_one, ← h.adPath_slice]
  rw [vecExp_def]
  exact est_pre_sub hr _

theorem est_vb {v} (hx : GEst v X) (hy : GEst w Y) :
    GEst (v * w) (AGerm.vb X Y) := by
  rw [AGerm.vb_apply]
  refine (hx.dir hy).sub ?_
  rw [mul_comm]
  exact hy.dir hx

theorem est_vecExp (hx : GEst 1 X) (hy : GEst w Y) (k : ℕ) :
    GEst w (vecExp k X Y) := by
  have h (n) : GEst w (vecIter n X Y) := by
    induction n with
    | zero => exact hy
    | succ n ih =>
        rw [vecIter_succ, ← one_mul w]
        exact est_vb hx ih
  rw [vecExp_def]
  exact GEst.sum fun n _ => (h n).const_smul _

private theorem swing {a b c : (LGEnd l S)ˣ}
    (r : Near w ((a⁻¹).val * b.val) (c.val * (a⁻¹).val)) :
    Near w (b.val * a.val) (a.val * c.val) := by
  have h := Near.refl w a.val
  have d := h.mul (r.mul h)
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul,
    mul_assoc c.val, Units.inv_mul, mul_one] at d
  exact d

/-- Transport a small disturbance through a complete field by truncated adjoint.
The error is controlled by the first omitted commutator. -/
theorem transport_flow {k : ℕ} (hX : GSmall X) (hY : GComplete Y)
    (est : GEst w (vecIter k (-Y) X)) :
    Near w
      ((flowExp X).val * (flowExp Y).val)
      ((flowExp Y).val * (flowExp (vecExp k (-Y) X)).val) := by
  have hs : GSmall (vecExp k (-Y) X) :=
    let ⟨_, small, h⟩ := hX
    ⟨_, small, est_vecExp hY.est.neg h k⟩
  apply swing
  rw [← hY.exp_neg]
  exact flow_near_semiconj hX.complete hs.complete _ (carry hY est)

end BCH
end
end OAI.MathematicalPhysics.NewtonianGravity.Three

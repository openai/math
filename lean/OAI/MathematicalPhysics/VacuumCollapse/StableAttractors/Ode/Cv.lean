module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Stable -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Primitive

-- internal

/-!
# Jet convergence

Along converging trajectories; no hypotheses on convergence outside
the trajectories. In particular usable at boundary trajectories.
No derivative loss.

* `cvJet_prop` (linear propagators): by the factorization through a
  universal smooth map of the coefficient path (Variation).
* `cvJet_flow` (flows): at positive order, differentiate the flow once;
  this introduces a propagator along the flow. We can already apply the
  flow and propagator results to get jet convergence at one lower order;
  that suffices.
* `cvJet_advect`: combine, advecting a propagator along a flow.
* `cvJet_flow_of_family`: can produce nearby flows and establish
  convergence, given field jet convergence also at nearby points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology

variable {P E ι J : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞} {s t : ℋ ℝ} {a b : ℝ}

/-! ### Propagator convergence -/

-- begin internal

section

/-- Test jet convergence into a space of continuous curves by evaluation
at each converging sequence of times. -/
private theorem curve_cv {K : Type} [TopologicalSpace K] [CompactSpace K]
    [Axes P ι] {x : ℋ P} {y : P}
    {f : ℋ (P → C(K, E))} {g : P → C(K, E)}
    (hf : Ev (CAt k f x)) (hg : CAt k g y)
    (h : ∀ (i : ℋ K) j, Cv i j → CvJet k (fun q => f q i) x (fun q => g q j) y) :
    CvJet k f x g y := by
  refine ⟨UCAt.of_ev hf, hg, fun w hw => ?_⟩
  have step (i : ℋ K) j (c : Cv i j) : Cv (pds w f x i) (pds w g y j) := by
    change Cv _ (ContinuousMap.evalCLM ℝ j (pds w g y))
    rw [← pds_clm _ w (hg.lower hw)]
    exact ((h _ _ c).cv w hw).congr_ev (hf.mono fun h =>
      pds_clm (ContinuousMap.evalCLM ℝ i) w (h.lower hw))
  refine ContinuousMap.tendsto_nhds_compactOpen.mpr fun S hs _ hu hm =>
    Ev.forall_imp.mpr fun i hi => ?_
  obtain ⟨j, hj, c⟩ := exists_cv_mem hs hi
  exact (step i j c).eventually (hu.mem_nhds (hm hj))

private theorem line_cv {r : ℋ ℝ} {u}
    (hs : Cv s a) (ht : Cv t b) (h : Cv r u) : Cv (line s t r) (line a b u) :=
  ((cv_const.sub h).mul hs).add (h.mul ht)

private theorem lift_time (hs : Cv s a) (ht : Cv t b) {u} (hu : u ∈ uIcc a b) :
    ∃ r : ℋ ℝ, Ev (r ∈ uIcc s t) ∧ Cv r u := by
  rw [← image_line] at hu
  obtain ⟨j, hj, rfl⟩ := hu
  exact ⟨_, .all (line_mem _ _ hj), line_cv hs ht cv_const⟩

-- Jet convergence along paths gives regularity throughout both intervals.

private theorem regularity [Axes P ι]
    {f : ℋ (P → E)} {g : P → E} {x : ℋ (ℝ → P)} {y : ℝ → P}
    (hs : Cv s a) (ht : Cv t b) {n : ℕ} (hn : n ≤ k)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u ∈ uIcc a b, Cv r u →
      CvJet k f (x r) g (y u)) :
    Ev (∀ r ∈ uIcc s t, CAt n f (x r)) ∧ ∀ u ∈ uIcc a b, CAt n g (y u) := by
  constructor
  · refine Ev.forall_imp.mpr fun r hr => ?_
    obtain ⟨u, hu, c⟩ := exists_cv_uIcc hs ht hr
    exact (h r hr u hu c).uc n hn
  intro u hu
  obtain ⟨r, hr, c⟩ := lift_time hs ht hu
  exact (h r hr u hu c).reg.lower hn

open Universal
attribute [local instance] compact_uIcc

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

private theorem factor_sample {A : P → ℝ → R} {x : P}
    (h : ∀ r ∈ uIcc a b, CAt k (uncurry A) (x, r)) :
    ∃ f : P × ℝ × ℝ → C(uIcc (0 : ℝ) 1, R), CAt k f (x, a, b) ∧
      ∀ᶠ q in 𝓝 (x, a, b), (∀ r : uIcc (0 : ℝ) 1, f q r = sample A r q) ∧
        solve (A q.1) q.2.1 q.2.2 = response (f q) := by
  obtain ⟨f, hf, he⟩ := factor (A := fun _ => A) (p := ()) (a := x) (s := a) (t := b)
    (fun r hr => joint_const_param (h r hr))
  exact ⟨_, hf.contDiffAt, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he⟩

private theorem cvJet_solve [Axes P ι] [Fintype ι]
    {A : ℋ (P → ℝ → R)} {B : P → ℝ → R}
    {x : ℋ P} {y : P} (hs : Cv s a) (ht : Cv t b)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u ∈ uIcc a b, Cv r u →
      CvJet k (uncurry A) (x, r) (uncurry B) (y, u)) :
    CvJet k (fun q => solve (A q.1) q.2.1 q.2.2) (x, s, t)
      (fun q => solve (B q.1) q.2.1 q.2.2) (y, a, b) := by
  refine CvJet.of_fin fun n hn => ?_
  obtain ⟨ha, hb⟩ := regularity hs ht hn h
  -- Factor through path space; for each finite order we have enough
  -- regularity simultaneously throughout the interval.
  obtain ⟨f, hf⟩ := Ev.exists_iff.mp (ha.mono fun h => factor_sample h)
  obtain ⟨g, hg, e⟩ := factor_sample hb
  suffices jet : CvJet n f (x, s, t) g (y, a, b) by
    exact (jet.smooth contDiff_response.contDiffAt).congr
      (hf.mono fun h => h.2.mono fun _ hu => hu.2)
      (e.mono fun _ hu => hu.2)
  -- Reduce to tests at a single (converging) time.
  refine curve_cv (hf.mono And.left) hg fun r u c => ?_
  suffices jet : CvJet n (sample A r) (x, s, t) (sample B u) (y, a, b) by
    exact jet.congr (hf.mono fun h => h.2.mono fun _ hu => hu.1 _) (e.mono fun _ hu => hu.1 _)
  have cr := c.post continuous_subtype_val.continuousAt
  have hh := h _ (.all (line_mem _ _ r.2)) _ (line_mem _ _ u.2) (line_cv hs ht cr)
  -- The sampled coefficient is just rescaled and evaluated at the
  -- corresponding time. For composition recenter x at y.
  let d : ℋ P := x - y
  apply (CvJet.translate_iff (y := (y, s, t)) (a := (d, 0)) (.all (by simp [d]))).mp
  have q := CvJet.id (k := (n : ℕ∞)) ((cv_const (a := y)).prodMk_nhds (hs.prodMk_nhds ht))
  have j := q.fst.prodMk (((CvJet.const (cr.const_sub 1)).mul q.snd.fst).add
    ((CvJet.const cr).mul q.snd.snd))
  have jet := j.thenPost ((hh.lower hn).translate (a := (d, 0)) (.all (by simp [d, line])))
  simp only [comp_def, Prod.add_def, add_zero] at jet ⊢
  exact (q.snd.snd.sub q.snd.fst).smul jet

end

-- end internal

/-- Parameterized propagator jets converge, given coefficient jet
convergence. No need for parameter convergence: can recenter by
translation. -/
public theorem cvJet_prop [Axes P ι] [Fintype ι] [CompleteSpace E]
    {A : ℋ (P → ℝ → E →L[ℝ] E)} {B : P → ℝ → E →L[ℝ] E}
    {x : ℋ P} {y : P} (hs : Cv s a) (ht : Cv t b)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u ∈ uIcc a b, Cv r u →
      CvJet k (uncurry A) (x, r) (uncurry B) (y, u)) :
    CvJet k (fun q => prop (A q.1) q.2.1 q.2.2) (x, s, t)
      (fun q => prop (B q.1) q.2.1 q.2.2) (y, a, b) := /-impl-/ by
  exact (cvJet_solve (A := A) (B := B) hs ht h :)

/-! ### Flow convergence -/

-- begin internal

private def finish (v : ℝ → E → E) (q : ℝ × ℝ × E) :=
  flow v q.1 q.2.1 q.2.2

private def carry {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : ℝ → E → E) (A : ℝ → E → F →L[ℝ] F) (q : ℝ × ℝ × E) :=
  prop (fun r => A r (flow v q.1 r q.2.2)) q.1 q.2.1

private def column [Axes E J] (v : ℝ → E → E) (i : Unit ⊕ Unit ⊕ J) (q : ℝ × ℝ × E) :=
  let W := carry v (fun r => fderiv ℝ (v r)) q
  match i with
  | .inl _ => -W (v q.1 q.2.2)
  | .inr (.inl _) => v q.2.1 (finish v q)
  | .inr (.inr j) => W (Axes.vec j)

private theorem pd_eq [Axes E J] [CompleteSpace E] {v : ℝ → E → E} {x : E}
    (h : Flows v a b x)
    (hv : ∀ r ∈ uIcc a b, CAt 1 (uncurry v) (r, flow v a r x)) (i) :
    pd i (finish v) =ᶠ[𝓝 (a, b, x)] column v i := by
  have e : ∀ᶠ q in 𝓝 (a, b, x), ∀ r ∈ uIcc q.1 q.2.1,
      CAt 1 (uncurry v) (r, flow v q.1 r q.2.2) := by
    refine eventually_all_uIcc continuousAt_fst continuousAt_snd.fst fun r hr => ?_
    have cf := (h.mono hr).continuousAt.comp
      (f := fun z => (z.1.1, z.2, z.1.2.2)) (x := ((a, b, x), r)) (by fun_prop)
    exact (continuousAt_snd.prodMk cf).eventually ((hv _ hr).ev (by simp))
  filter_upwards [h.eventually, e] with q h hv
  have hj := fun r hr => joint_of_contDiffAt (hv r hr)
  have d : DifferentiableAt ℝ (finish v) q := CAt.diff1 (h.contDiffAt hv)
  have d' : DifferentiableAt ℝ (fun z => finish v (q.1, z)) q.2 :=
    d.comp (f := fun z => (q.1, z)) q.2 (by fun_prop)
  rcases i with (_ | (_ | j))
  · rw [pd_inl _ d, column, carry, ← h.fderiv_eq_prop hj]
    exact (h.hasDerivAt_left hj).deriv
  · rw [pd_inr _ d, pd_inl _ d']
    exact h.hasDerivAt.deriv
  · rw [pd_inr _ d, pd_inr _ d', column, carry, ← h.fderiv_eq_prop hj]
    rfl

/-- Convergence for the propagator along the flow, given convergence
already for flow jets. Apply the parameterized propagator theorem with
(start time, initial state) as parameters. -/
private theorem advect [Axes E J] [Fintype J]
    {v : ℋ (ℝ → E → E)} {w : ℝ → E → E} {x : ℋ E} {y : E}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : ℋ (ℝ → E → F →L[ℝ] F)} {B : ℝ → E → F →L[ℝ] F}
    (hs : Cv s a) (ht : Cv t b)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u ∈ uIcc a b, Cv r u →
      CvJet k (finish v) (s, r, x) (finish w) (a, u, y) ∧
      CvJet k (uncurry A) (r, flow v s r x) (uncurry B) (u, flow w a u y)) :
    CvJet k (finish v) (s, t, x) (finish w) (a, b, y) ∧
    CvJet k (carry v A) (s, t, x) (carry w B) (a, b, y) := by
  refine ⟨(h _ (.all right_mem_uIcc) _ right_mem_uIcc ht).1, ?_⟩
  have hx : Cv x y := by simpa [finish] using (h _ (.all left_mem_uIcc) _ left_mem_uIcc hs).1.val
  have i := CvJet.id (k := k) (hs.prodMk_nhds (ht.prodMk_nhds hx))
  refine ((i.fst.prodMk i.snd.snd).prodMk (i.fst.prodMk i.snd.fst)).thenPost
    (cvJet_prop (P := ℝ × E) (A := fun q r => A r (flow v q.1 r q.2))
      (B := fun q u => B u (flow w q.1 u q.2)) hs ht ?_)
  intro r hr u hu c
  have p := CvJet.id (k := k) ((hs.prodMk_nhds hx).prodMk_nhds c)
  have d := h r hr u hu c
  have e := (p.fst.fst.prodMk (p.snd.prodMk p.fst.snd)).thenPost d.1
  exact (p.snd.prodMk e).thenPost d.2

-- end internal

/-- Flow jets converge given field jet convergence only on the
converging trajectories. -/
public theorem cvJet_flow [Axes E J] [Fintype J]
    {v : ℋ (ℝ → E → E)} {w : ℝ → E → E} {x : ℋ E} {y : E}
    (hv : Ev (Flows v s t x)) (hw : Flows w a b y)
    (hs : Cv s a) (ht : Cv t b)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u ∈ uIcc a b, Cv r u →
      Cv (flow v s r x) (flow w a u y) ∧
      CvJet k (uncurry v) (r, flow v s r x) (uncurry w) (u, flow w a u y)) :
    CvJet k (fun q => flow v q.1 q.2.1 q.2.2) (s, t, x)
      (fun q => flow w q.1 q.2.1 q.2.2) (a, b, y) := /-impl-/ by
  let : FiniteDimensional ℝ E := Axes.finiteDimensional
  refine CvJet.of_fin fun n hn => ?_
  induction n using Nat.strong_induction_on generalizing t b with
  | h n ih =>
  -- Qualitative regularity of both flows.
  obtain ⟨ha, hb⟩ := regularity (x := fun r => (r, flow v s r x))
    hs ht hn fun r hr u hu c => (h r hr u hu c).2
  have rf := UCAt.of_ev ((hv.and ha).mono fun p => p.1.contDiffAt p.2)
  have rg := hw.contDiffAt hb
  have stop := h _ (.all right_mem_uIcc) _ right_mem_uIcc ht
  cases n with
  | zero => exact .of_zero rf rg stop.1
  | succ n =>
    rw [Nat.cast_succ] at hn ha hb rf rg ⊢
    -- Differentiate once; reduce to convergence for each column.
    refine .of_pd rf rg stop.1 fun i => ?_
    suffices jet : CvJet n (column v i) (s, t, x) (column w i) (a, b, y) from
      jet.congr ((hv.and ha).mono fun p => pd_eq p.1 (fun r hr => (p.2 r hr).lower le_add_self) i)
        (pd_eq hw (fun u hu => (hb u hu).lower le_add_self) i)
    have start := h _ (.all left_mem_uIcc) _ left_mem_uIcc hs
    simp only [flow_self] at start
    have hk := le_self_add.trans hn
    specialize @ih n (Nat.lt_succ_self _)
    -- Apply the induction hypothesis, also on subintervals (same start),
    -- then the propagator theorem to transport the variation.
    obtain ⟨f, d⟩ := advect (v := v) (w := w) (k := n)
      (A := fun r => fderiv ℝ (v r)) (B := fun u => fderiv ℝ (w u))
      hs ht (by
        intro r hr u hu c
        refine ⟨ih ((hv.and hr).mono fun p => p.1.mono p.2) (hw.mono hu) c ?_ hk,
          (h r hr u hu c).2.fderivR hn⟩
        intro p hp q hq cp
        exact h p (mem_of_prefix hr hp) q (uIcc_subset_uIcc_left hu hq) cp)
    have j := CvJet.id (k := (n : ℕ∞)) (hs.prodMk_nhds (ht.prodMk_nhds start.1))
    rcases i with (_ | (_ | i))
    · exact (d.eval ((j.fst.prodMk j.snd.snd).thenPost (start.2.lower hk))).neg
    · exact (j.snd.fst.prodMk f).thenPost (stop.2.lower hk)
    · exact d.eval (CvJet.const cv_const)

/-- Simultaneous convergence of flow jets and propagator jets along
the flow, given field and coefficient jet convergence on converging
trajectories. -/
public theorem cvJet_advect [Axes E J] [Fintype J]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : ℋ (ℝ → E → F →L[ℝ] F)} {B : ℝ → E → F →L[ℝ] F}
    {v : ℋ (ℝ → E → E)} {w : ℝ → E → E} {x : ℋ E} {y : E}
    (hv : Ev (Flows v s t x)) (hw : Flows w a b y)
    (hs : Cv s a) (ht : Cv t b)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u ∈ uIcc a b, Cv r u →
      Cv (flow v s r x) (flow w a u y) ∧
      CvJet k (uncurry v) (r, flow v s r x) (uncurry w) (u, flow w a u y) ∧
      CvJet k (uncurry A) (r, flow v s r x) (uncurry B) (u, flow w a u y)) :
    CvJet k (fun q => flow v q.1 q.2.1 q.2.2) (s, t, x)
      (fun q => flow w q.1 q.2.1 q.2.2) (a, b, y) ∧
    CvJet k (fun q => prop (fun r => A r (flow v q.1 r q.2.2)) q.1 q.2.1) (s, t, x)
      (fun q => prop (fun r => B r (flow w q.1 r q.2.2)) q.1 q.2.1) (a, b, y) := /-impl-/ by
  refine advect hs ht fun r hr u hu c => ⟨?_, (h r hr u hu c).2.2⟩
  refine cvJet_flow ((hv.and hr).mono fun p => p.1.mono p.2) (hw.mono hu) hs c ?_
  intro p hp q hq cp
  have jet := h p (mem_of_prefix hr hp) q (uIcc_subset_uIcc_left hu hq) cp
  exact ⟨jet.1, jet.2.1⟩

/-! ### Finding nearby trajectories -/

-- begin internal

private theorem tiny_iff {F : Type} [NormedAddCommGroup F]
    {x y : ℋ F} {z} (h : Cv y z) : OdeTiny ordinary (x - y) ↔ Cv x z := by
  rw [OdeTiny, ← cv_zero_iff]
  exact ⟨fun g => by simpa using g.add h, fun g => by simpa using g.sub h⟩

-- end internal

/-- Flow jets converge, including existence for the moving problem,
given field jet convergence in the monad of the trajectory.
Apply `stable_path` to get existence and convergence of trajectories
first (linearization along the limit trajectory). -/
public theorem cvJet_flow_of_family [Axes E J] [Fintype J]
    {v : ℋ (ℝ → E → E)} {w : ℝ → E → E} {x : ℋ E} {y : E}
    (hk : 1 ≤ k) (hw : Flows w a b y)
    (hs : Cv s a) (ht : Cv t b) (hx : Cv x y)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u ∈ uIcc a b, Cv r u →
      ∀ z : ℋ E, Cv z (flow w a u y) →
      CvJet k (uncurry v) (r, z) (uncurry w) (u, flow w a u y)) :
    Ev (Flows v s t x) ∧
    CvJet k (fun q => flow v q.1 q.2.1 q.2.2) (s, t, x)
      (fun q => flow w q.1 q.2.1 q.2.2) (a, b, y) := /-impl-/ by
  let : FiniteDimensional ℝ E := Axes.finiteDimensional
  let z (u) := flow w a u y
  let g (u) := w u (z u)
  let A (u) := fderiv ℝ (w u) (z u)
  -- Use z as an approximate trajectory, valid also at nearby times.
  have hd {u} (hu : Flows w a u y) : HasDerivAt z (g u) u := hu.hasDerivAt
  have hg {u} (hu : Flows w a u y) : ContinuousAt g u :=
    hu.regular.continuousAt.comp (f := fun r => (r, z r))
      (continuousAt_id.prodMk (hd hu).continuousAt)
  have hz {u} (hu : u ∈ uIcc a b) := (hd (hw.mono hu)).continuousAt
  have hf : Ev (∀ r ∈ uIcc s t, Flows w a r y) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    obtain ⟨u, hu, hc⟩ := exists_cv_uIcc hs ht hr
    exact (cv_const.prodMk_nhds (hc.prodMk_nhds cv_const)).eventually (hw.mono hu).eventually
  have hA : Coeff A a b := by
    refine hw.coeff_fderiv fun u hu => ?_
    obtain ⟨r, hr, c⟩ := lift_time hs ht hu
    exact joint_of_contDiffAt ((h r hr u hu c _ cv_const).reg.lower hk)
  -- Duration and linear propagator bounded, data and equation errors
  -- infinitesimal, linearization valid up to infinitesimal error.
  refine (stable_path (v := v) (x := x) (A := A) (z := z) (g := g)
    (Cv.dom (ht.sub hs)) ((hs.prodMk_nhds ht).eventually hA.eventually) ?_
    (hf.mono fun h _ hr => (hd (h _ hr)).hasDerivWithinAt)
    (hf.mono fun h _ hr => (hg (h _ hr)).continuousWithinAt)
    ?_ ?_ ?_).elim ?_
  · intro r hr p hp
    obtain ⟨u, hu, hc⟩ := exists_cv_uIcc hs ht hr
    obtain ⟨q, hq, cp⟩ := exists_cv_uIcc hs hc hp
    exact (Cv.post (cp.prodMk_nhds hc) (hA.mono (uIcc_subset_uIcc_left hu hq) hu).continuousAt).dom
  · exact (tiny_iff (hs.post (hz left_mem_uIcc))).mpr (by simpa [z] using hx)
  · intro r hr
    obtain ⟨u, hu, hc⟩ := exists_cv_uIcc hs ht hr
    exact (tiny_iff (hc.post (hg (hw.mono hu)))).mpr
      (h r hr u hu hc _ (hc.post (hz hu))).val
  · intro r hr j hj
    obtain ⟨u, hu, hc⟩ := exists_cv_uIcc hs ht hr
    have jet := h r hr u hu hc j ((tiny_iff (hc.post (hz hu))).mp hj)
    exact ⟨(jet.uc 1 hk).mono (fun h => joint_of_contDiffAt h),
      (tiny_iff (hc.post (hA u hu).continuousAt)).mpr (jet.right.fderiv_cv hk)⟩
  · intro hv he
    -- We now have existence and convergence; conclude for jets.
    refine ⟨hv, cvJet_flow hv hw hs ht fun r hr u hu hc => ?_⟩
    have hm := (tiny_iff (hc.post (hz hu))).mp (he r hr)
    exact ⟨hm, h r hr u hu hc _ hm⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

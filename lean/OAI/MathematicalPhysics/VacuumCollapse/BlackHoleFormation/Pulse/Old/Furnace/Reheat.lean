module

public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseOldFurnaceReserve
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Vertex
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Probe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From conormal bounds to geometric continuity

We first discuss the transfer of estimates for the connection to
estimates on the cap geometry, including at null infinity. We then
reduce comparison of stored solutions to conormal estimates, which
we test only on bounded chambers at the tip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Furnace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter SmoothBranching.NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## A criterion for stability in a chart

Given two levels of ambient derivatives for the connection converging
_after_ a parametrization, and bare convergence of the section in value,
bootstrap to one such level for the curvature and section.
-/

open SmoothBranching.Cartan Filling SmoothBranching.Ultra
open Collar (Probe Root)
attribute [local irreducible] sectionRate

structure Test (r : Rig) where
  chart : V 4 → V 4
  x : V 4
  n : ℕ∞ω
  finite : n ≤ ∞
  cd : ContDiffAt ℝ ∞ chart x
  visits : ∀ᶠ y in 𝓝 x, chart y ∈ r.K

variable {r : Rig} {k : Reference}

lemma Test.mem (T : Test r) : T.chart T.x ∈ r.K := T.visits.self_of_nhds

def Test.probe {ι} (T : Test r) (L : Root ι) : Probe ι (V 4) (V 4) :=
  ⟨L, T.x, fun _ => T.chart⟩

structure Sight (k : Reference) (T : Test r) {ι} (L : Root ι) (s : ι → State) : Prop where
  sound : ∀ᶠ i in L.l, Sound r k (s i)
  conn : (T.probe L).Two T.n (fun i => (s i).A)
  scaleVal : Tendsto (fun p => (s p.1).I (T.chart p.2)) (T.probe L).loc
    (𝓝 ((s L.ref).I (T.chart T.x)))

lemma low {m : ℕ} : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

namespace Sight

variable {ι} {L : Root ι} {s : ι → State} {T : Test r} (h : Sight k T L s)
include h

lemma base : Sound r k (s L.ref) := L.has h.sound

lemma section_one : (T.probe L).One T.n (fun i => (s i).I) := by
  have cd : ∀ᶠ z in (T.probe L).loc, SectionAt (s z.1).A (s z.1).I (T.chart z.2) ∧
      ContDiffAt ℝ 1 (s z.1).I (T.chart z.2) := by
    filter_upwards [tendsto_fst.eventually h.sound, tendsto_snd.eventually T.visits]
      with _ hs hz using ⟨hs.sectionAt hz, (hs.cdI hz).of_le (by decide)⟩
  suffices v : (T.probe L).Val T.n (fun i => (s i).I) from
    ⟨cd.mono fun _ h => h.2, v, L.changeAt ((h.conn.one.val.clm sectionRate).clm_apply v)
      (cd.mono fun _ h => h.1.hasFDerivAt.fderiv.symm)⟩
  have c := T.cd.of_le (show 1 ≤ _ by decide)
  let P (s : State) (y : V 4) :=
    HasFDerivAt (s.I ∘ T.chart)
      ((sectionRate (s.A (T.chart y)) (s.I (T.chart y))).comp (fderiv ℝ T.chart y)) y
  have a : ∀ᶠ z in (T.probe L).loc, P (s z.1) z.2 := by
    filter_upwards [cd, tendsto_snd.eventually (c.eventually (by decide))] with z h hz
    exact h.1.hasFDerivAt.comp _ (hz.differentiableAt one_ne_zero).hasFDerivAt
  have b := (L.focus _).eventually a
  refine .of_forall_nat T.finite fun m => ?_
  induction m with
  | zero =>
    intro _
    exact .zero h.scaleVal (a.mono fun _ hy => hy.continuousAt) (b.mono fun _ hy => hy.continuousAt)
  | succ m ih =>
    intro hm
    have hm' : (m : ℕ∞ω) ≤ T.n := le_trans (Nat.cast_le.mpr (Nat.le_succ m)) hm
    rw [Nat.cast_succ]
    exact .succ_of_hasFDerivAt h.scaleVal (by exact a) (by exact b)
      ((((h.conn.one.val.of_le hm').clm sectionRate).clm_apply (ih hm')).clm_comp
        ((T.cd.fderiv_right (m := ∞) le_rfl).of_le low).tendsCAt)

lemma scale : (T.probe L).One T.n (fun i => omegaOf (s i).I) :=
  h.section_one.post (contDiff_apply ℝ ℝ (0 : Fin 6)).contDiffAt

lemma metric_two : (T.probe L).Two T.n (fun i => (s i).fill.g) :=
  h.conn.post (cd_metric contDiffAt_id)

lemma curvature : (T.probe L).One T.n (fun i => wCurv (s i).A) := by
  let d (p : Fiber × (V 4 →L[ℝ] Fiber)) (i : Fin 4) := p.2 (Pi.single i 1)
  let W (p : Fiber × (V 4 →L[ℝ] Fiber)) (l k i j : Fin 4) :=
    pair (e p.1 l) ((d p i j - d p j i + p.1 i * p.1 j - p.1 j * p.1 i) *ᵥ (e p.1 k))
  have c (p) : ContDiffAt ℝ (T.n+1) W p := by
    refine contDiffAt_pi.mpr fun l => contDiffAt_pi.mpr fun k =>
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    have a := contDiffAt_pi.mp (cd_e (x := p) (k := T.n+1) contDiffAt_fst)
    have b := contDiffAt_pi.mp (show ContDiffAt ℝ (T.n+1) Prod.fst p from contDiffAt_fst)
    have D (i j) : ContDiffAt ℝ (T.n+1) (fun p => d p i j) p :=
      contDiffAt_pi.mp (contDiffAt_snd.clm_apply contDiffAt_const) j
    exact cd_pair (a l) (((((D i j).sub (D j i)).add ((b i).matrix_mul (b j))).sub
      ((b j).matrix_mul (b i))).matrix_mulVec (a k))
  exact (h.conn.one.pair h.conn.d).post (c _)

end Sight

section

def bulk {z} (hz : z ∈ interior r.K) : Test r :=
  ⟨id, z, ∞, le_rfl, contDiffAt_id, mem_interior_iff_mem_nhds.mp hz⟩

variable [GeometryAPI] {s₀ : State}

lemma Sound.inv_curvature (hs : Sound r k s₀) {z} (hz : z ∈ interior r.K) :
    (omegaOf s₀.I z)⁻¹ • wCurv s₀.A z = s₀.fill.d z := by
  have hn := Sound.inside_ne (hs.rig.interior_iff.mp hz).2.1
  rw [hs.mult (interior_subset hz) hn, inv_smul_smul₀ (hs.ne hz)]
  rfl

lemma Sight.interior_d {ι} {L : Root ι} {s} {z} {hz : z ∈ interior r.K}
    (h : Sight k (bulk hz) L s) :
    L.At ∞ (fun i => (s i).fill.d) z := by
  have hd := (h.scale.val.inv (h.base.ne hz)).smul h.curvature.val
  refine L.changeAt hd ?_
  filter_upwards [tendsto_fst.eventually h.sound,
    tendsto_snd.eventually (isOpen_interior.eventually_mem hz)]
    with _ hs hy using hs.inv_curvature hy

end

/-!
## Dividing through the ramification

On a ramified chart the available tiers for Weyl and the scale include one
ambient derivative each, with no loss of chart derivatives. Express the
quotient by integrating these derivatives. Parameterize the transverse
segment itself by a ramified variable, so we stay in one chart smoothly.
-/

section

variable {ι} {L : Root ι} {s₀ : State}

structure Face (m : ℕ) (x : V 4) : Prop where
  even : Even m
  pos : 0 < m
  time : x 0 = 0
  ne : sp x ≠ 0
  scri : ram m x ∈ scri

lemma ram_cone {m : ℕ} (he : Even m) (x : V 4) : ram m x ∈ cone := by
  simpa [ram, cone] using he.pow_nonneg (x 0)

variable {m : ℕ} {x : V 4}

def face (hr : r.Good) (n : ℕ) (hx : Face m x) : Test r where
  chart := ram m
  x := x
  n := n
  finite := low
  cd := Vertex.ram_cd m hx.ne
  visits := by
    filter_upwards [(Vertex.ram_cd m hx.ne).continuousAt.eventually
      (hr.cone_in_K (hr.lower hx.scri) (hr.scri_lt hx.scri))]
      with y hy using hy (ram_cone hx.even y)

namespace Divide

/-! Ordinarily, dividing by the defining function might seem to
require many ambient derivatives of numerator and denominator if
we try to do it in ramified coordinates (both vanish to high
order there). Instead use a ratio/ratio formula. Write each of
them as `(y 0)^m * ratio` where `ratio` is an average of **one**
ambient derivative along a path to the face. Crucially we can
take the path to have smooth lift through the ramification. -/

def shrink (p : V 4 × ℝ) := tx (p.2 * p.1 0) (sp p.1)

lemma smooth : ContDiff ℝ ∞ shrink :=
  (contDiff_snd.mul ((contDiff_apply ..).comp contDiff_fst)).tx (contDiff_sp.comp contDiff_fst)

lemma fixed (ht : x 0 = 0) (t : ℝ) : shrink (x, t) = x := by
  simp only [shrink, ht, mul_zero]
  rw [← ht, tx_sp]

def path (m : ℕ) (y : V 4) (t : ℝ) := ram m (shrink (y, t))

lemma path_eq (y : V 4) (t : ℝ) :
    path m y t = tx (rad (sp y) + t ^ m * y 0 ^ m) (sp y) := by
  simp [path, ram, shrink, mul_pow]

lemma path_ne {y : V 4} (hy : sp y ≠ 0) (t : ℝ) : path m y t ≠ 0 := by
  rw [path_eq]
  intro h
  exact hy (by simpa using congrArg sp h)

structure Strip (r : Rig) (m : ℕ) (y : V 4) : Prop where
  pos : 0 < m
  ne : sp y ≠ 0
  visits : ∀ t ∈ Icc (0 : ℝ) 1, path m y t ∈ r.K

lemma strip (hr : r.Good) (hx : Face m x) : ∀ᶠ y in 𝓝 x, Strip r m y := by
  have hm : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, path m y t ∈ r.K := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hs := smooth.continuous.continuousAt (x := (x, t)) |>.tendsto
    rw [fixed hx.time] at hs
    exact hs.eventually (face hr 0 hx).visits
  filter_upwards [continuous_sp.continuousAt.eventually_ne hx.ne, hm]
    with y hy hm using ⟨hx.pos, hy, hm⟩

variable {y : V 4}

lemma last : path m y 1 = ram m y := by simp [path_eq, ram]

lemma Strip.start (b : Strip r m y) (hr : r.Good) : path m y 0 ∈ scri :=
  ⟨by simp [path_eq, zero_pow b.pos.ne'], hr.time_K (b.visits 0 (left_mem_Icc.mpr zero_le_one))⟩

lemma Strip.end_mem (b : Strip r m y) : ram m y ∈ r.K :=
  last ▸ b.visits 1 (right_mem_Icc.mpr zero_le_one)

lemma Strip.end_ne (b : Strip r m y) : ram m y ≠ 0 :=
  last ▸ path_ne b.ne 1

def speed (m : ℕ) (t : ℝ) := m * t ^ (m - 1)

lemma speed_smooth (m : ℕ) : ContDiff ℝ ∞ (speed m) :=
  contDiff_const.mul (contDiff_id.pow _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def spread (m : ℕ) (f : V 4 → E) (p : V 4 × ℝ) : E :=
  speed m p.2 • pd 0 f (ram m (shrink p))

def ratio (m : ℕ) (f : V 4 → E) (y : V 4) : E :=
  ∫ t in (0 : ℝ)..1, spread m f (y, t)

variable [CompleteSpace E]

lemma rate (b : Strip r m y) {f : V 4 → E}
    (hf : ∀ z ∈ r.K, ContDiffAt ℝ ∞ f z) (hf0 : f (path m y 0) = 0) :
    (y 0 ^ m) • ratio m f y = f (ram m y) := by
  have p (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t => f (path m y t))
      ((y 0 ^ m) • spread m f (y, t)) t := by
    have d := (hf _ (b.visits t ht)).differentiableAt (by decide)
    rw [path_eq] at d
    change HasDerivAt _ ((y 0 ^ m) • speed m t • pd 0 f (path m y t)) t
    simp only [path_eq, smul_smul]
    rw [mul_comm]
    exact (hasDerivAt_tx_left d).scomp t
      (((hasDerivAt_pow m t).mul_const (y 0 ^ m)).const_add _)
  have cp : Continuous (path m y) := by
    rw [show path m y = _ from funext (path_eq y)]
    exact (continuous_const.add ((continuous_id.pow m).mul continuous_const)).tx continuous_const
  have c : ContinuousOn (fun t => (y 0 ^ m) • spread m f (y, t)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.smul ((speed_smooth m).continuous.continuousOn.smul (fun t ht =>
      have d : ContDiffAt ℝ ∞ (pd 0 f) _ := (hf _ (b.visits t ht)).pds [0] le_rfl
      (d.continuousAt.comp cp.continuousAt).continuousWithinAt))
  rw [ratio, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (path m y t))
      (by rwa [uIcc_of_le zero_le_one])
      (c.intervalIntegrable_of_Icc zero_le_one),
    hf0, last, sub_zero]

lemma fixed_ratio (hm : 0 < m) (ht : x 0 = 0) (f : V 4 → E) :
    ratio m f x = pd 0 f (ram m x) := by
  simp only [ratio, spread, fixed ht]
  rw [intervalIntegral.integral_smul_const]
  have d (t) : HasDerivAt (fun t : ℝ => t ^ m) (speed m t) t := hasDerivAt_pow m t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((speed_smooth m).continuous.intervalIntegrable ..),
    zero_pow hm.ne', one_pow, sub_zero, one_smul]

omit [CompleteSpace E] in
lemma ratio_tends {f : ι → V 4 → E} {n : ℕ} {hr : r.Good} {hx : Face m x}
    (h : ((face hr n hx).probe L).One n f) :
    L.At n (fun i => ratio m (f i)) x := by
  unfold ratio
  refine TendsCAt.integral_unit (fun t _ => ?_) (by simp)
  have d : L.At n (fun i => pd 0 (f i) ∘ ram m) (shrink (x, t)) := by
    rw [fixed hx.time]
    exact h.pd_val 0
  exact ((speed_smooth m).comp contDiff_snd |>.contDiffAt.of_le low).tendsCAt.smul
    ((smooth.contDiffAt.of_le low).tendsCAt.andThen d)

end Divide

open Divide

lemma Sound.nonzero (h : Sound r k s₀) (hx : Face m x) :
    ratio m (omegaOf s₀.I) x ≠ 0 := by
  rw [fixed_ratio hx.pos hx.time, pd, h.derivative hx.scri]
  exact (h.rig.pd_pos hx.scri (strip h.rig hx).self_of_nhds.end_ne).ne'

variable [GeometryAPI]

lemma Sound.spread_d (h : Sound r k s₀) (b : Strip r m x)
    (hne : ratio m (omegaOf s₀.I) x ≠ 0) :
    (ratio m (omegaOf s₀.I) x)⁻¹ • ratio m (wCurv s₀.A) x = s₀.fill.d (ram m x) := by
  rw [inv_smul_eq_iff₀ hne]
  have hz := b.start h.rig
  by_cases ht : x 0 = 0
  · rw [path, fixed ht] at hz
    rw [fixed_ratio b.pos ht, fixed_ratio b.pos ht]
    have D := h.divide b.end_mem b.end_ne
    have eq : wCurv s₀.A =ᶠ[𝓝 (ram m x)] fun q => omegaOf s₀.I q • s₀.fill.d q :=
      D.mono fun _ h => h.2
    rw [eq.pd_eq, pd_fun_smul (f := s₀.fill.d) ((h.cdO b.end_mem).differentiableAt (by decide))
      (D.self_of_nhds.1.differentiableAt (by decide)), h.zero hz, zero_smul, add_zero]
  · apply smul_right_injective _ (pow_ne_zero m ht)
    beta_reduce
    rw [← smul_assoc,
      Divide.rate b (fun _ => h.cdO) (h.zero hz),
      Divide.rate b (fun _ hz => cd_wCurv (h.reg hz).cd) (h.vanishes hz (path_ne b.ne 0)),
      h.mult b.end_mem b.end_ne]
    rfl

lemma Sight.face_d {n : ℕ} {hr : r.Good} {hx : Face m x}
    {s} (h : Sight k (face hr n hx) L s) :
    L.At n (fun i => (s i).fill.d ∘ ram m) x := by
  have o := ratio_tends h.scale
  have w := ratio_tends h.curvature
  have hn := h.base.nonzero hx
  refine L.changeAt ((o.inv hn).smul w) ?_
  filter_upwards [tendsto_fst.eventually h.sound, tendsto_snd.eventually (strip hr hx),
    o.tendsto.eventually (eventually_ne_nhds hn)] with _ hs hb he using hs.spread_d hb he

end

/-!
## Heat of a comparison

To establish continuity for stored solves, suffice the same
conormal input bounds for differences as in the original existence
proof (only on the first chamber, with any fixed top short of the
spatial end).
-/

section

open SmoothBranching.NP.WP SmoothBranching.NP.WP.Buffer SmoothBranching.NP.CE

/-- To prove convergence, exhibit a wave difference on the rig
that satisfies the conormal hypothesis on initial chambers and
reads off the connection difference. -/
structure Contrast (r : Rig) (k : Reference) (ε : Hy ℝ)
    (u : Hy WField) (s : Hy State) (s₀ : State) : Prop where
  sound : Ev (Sound r k s)
  base : Sound r k s₀
  heat : AllEarly u ε
  diff : Ev (EqOn (s.A - s₀.A) (cx r.b u) r.S)

variable {ε : Hy ℝ} {u : Hy WField} {s : Hy State} {s₀ : State}

lemma cd_b (hr : r.Good) {z} (hz : z ∈ r.K) : ContDiffAt ℝ ∞ r.b z :=
  cd_coframe (hr.regular _ (hr.sub hz)).cd

lemma jet_zero {x : V 4} {n : ℕ} (ht : ε ≺ 1) {f : Hy WField}
    (h : ∀ y : Hy (V 4), Near (𝓝 x) y → JetAt .base n ε f y) :
    TendsCAt n uf @f 0 x := by
  refine .of_near_jet contDiffAt_const fun y hy => ⟨(h y hy).cd, fun j hj => ?_⟩
  rw [iteratedFDeriv_zero, Pi.zero_apply]
  exact SE.near_zero.mpr
    ((Budget.bound_base.mp ((h y hy).iter (.of_forall (by exact_mod_cast hj)))).trans_strict ht)

namespace Contrast

variable (h : Contrast r k ε u s s₀) {T : Test r}

/-- Probe calculus uses a distinguished member; adjoin the reference. -/
abbrev root (_ : Contrast r k ε u s s₀) : Root (State × WField) :=
  Root.adjoin uf (fun i => (@s i, @u i)) (s₀, 0)

include h

lemma tiny : ε ≺ 1 :=
  let ⟨_, _, e⟩ := h.heat (topTime / 2) (by norm_num [topTime])
  e.tiny

lemma cd (T : Test r) : (T.probe h.root).Cd 2 Prod.snd := by
  refine Root.ev_adjoin ?_ (.of_forall fun _ => contDiffAt_const)
  refine (eventually_prod_near (fun y => ContDiffAt ℝ 2 u (T.chart y))).mpr fun y hy => ?_
  obtain ⟨b, hb, ht⟩ := stop h.base.rig T.mem (hy.map_nhds T.cd.continuousAt)
  obtain ⟨_, _, H⟩ := h.heat b hb
  exact (H.cd ((hy.ev T.visits).mono fun e => h.base.rig.upper e) ht).mono
    fun c => c.of_le (by decide)

lemma face_wave (n m : ℕ) (hm : 4 * n + 4 ≤ m) (x : V 4) (hx : Face m x) :
    ((face h.base.rig n hx).probe h.root).Two n Prod.snd := by
  suffices ∀ w : List (Fin 4), w.length ≤ 2 →
      ((face h.base.rig n hx).probe h.root).Val n (fun s => pds w s.2) from
    Probe.two_of_pd (h.cd _) (this [] (by simp)) (fun i => this [i] (by simp))
      (fun i j => this [i, j] le_rfl)
  intro w hw
  refine Root.at_adjoin ?_
  change TendsCAt n uf (fun i => pds w (@u i) ∘ ram m) (pds w (0 : WField) ∘ ram m) x
  rw [show pds w (0 : WField) = 0 from funext fun _ => pds_zero]
  refine jet_zero h.tiny fun y hy => ?_
  obtain ⟨b, hb, ht⟩ := stop h.base.rig (h.base.rig.lower hx.scri)
    (hy.map_nhds (Vertex.ram_cd m hx.ne).continuousAt)
  obtain ⟨_, _, H⟩ := h.heat b hb
  exact Vertex.vertex_ram H.tiny H.input H.start H.bound
    hx.even hm hw hy hx.ne ht

variable [CE.API]

lemma bulk_wave {z : V 4} (hz : z ∈ interior r.K) :
    ((bulk hz).probe h.root).Two ∞ Prod.snd := by
  refine Probe.two_of_at contDiffAt_id.tendsCAt (Root.at_adjoin (TendsCAt.infty fun n =>
    jet_zero h.tiny fun _ hx => ?_))
  exact h.heat.bulk h.base.rig ⟨hx.ev (bulk hz).visits, (bulk hz).mem, hx⟩ n (.inr hz)

lemma near_I {x : Hy (V 4)} {z} (p : CapPoint r x z) :
    Near (𝓝 (s₀.I z)) (s.I x) := by
  refine (h.base.track (h.sound.mono fun h => h.toCapSolution) h.tiny ?_ p).2
  intro y y₀ p
  have d := decode_jet (h.heat.bulk h.base.rig p 0 (.inl rfl))
    (.of_near (cd_b h.base.rig p.shadow) p.near)
  refine (Bound.of_ev_eq ?_).trans (Budget.bound_base.mp d.val)
  exact (h.diff.and p.mem).mono fun t => congrArg norm (t.1 (h.base.rig.sub t.2))

lemma sight (hu : (T.probe h.root).Two T.n Prod.snd) :
    Sight k T h.root Prod.fst where
  sound := ⟨h.sound, h.base⟩
  scaleVal := by
    have ht := (tendsto_prod_near (s.I ∘ T.chart) (𝓝 (s₀.I (T.chart T.x)))).mpr fun v hv =>
      h.near_I ⟨hv.ev T.visits, T.mem, hv.map_nhds T.cd.continuousAt⟩
    have hc := (h.base.cdI T.mem).continuousAt.comp T.cd.continuousAt
    exact fun _ hm => Root.ev_adjoin (ht hm) (hc hm)
  conn := by
    have conv : (T.probe h.root).Converges T.n := (T.cd.of_le T.finite).tendsCAt
    have fin : T.n+1+1 ≤ ∞ := add_le_add_left (add_le_add_left T.finite _) _
    have a := Probe.two_fixed conv ((h.base.reg T.mem).cd.of_le fin)
    have b := Probe.two_fixed conv ((cd_b h.base.rig T.mem).of_le fin)
    let d (p : Fiber × Mat 4 4 × WVal) := p.1 + decode p.2.1 p.2.2
    have cd (p) : ContDiffAt ℝ ∞ d p :=
      contDiffAt_fst.add (cd_decode contDiffAt_snd.fst contDiffAt_snd.snd)
    refine ((a.pair (b.pair hu)).post ((cd _).of_le fin)).congr (Root.ev_adjoin ?_ ?_)
    · filter_upwards [tendsto_fst.eventually h.diff, tendsto_snd.eventually T.visits] with p e hz
      filter_upwards [h.base.rig.isOpen.eventually_mem (h.base.rig.sub hz)]
        with _ hz using (sub_eq_iff_eq_add'.mp (e hz)).symm
    · refine .of_forall fun _ => .of_forall fun _ => ?_
      change _ + decode _ 0 = _
      rw [(lin_decode _).map_zero, add_zero]

lemma conv [GeometryAPI] : Conv r uf (fun i => (@s i).fill) s₀.fill := by
  suffices Conv r h.root.l (fun i => i.1.fill) s₀.fill from
    this.reindex (a := fun i => (@s i, @u i)) Root.tendsto_adjoin
  refine ⟨?_, ?_⟩
  · intro z hz
    have g := h.sight (T := bulk hz) (h.bulk_wave hz)
    exact ⟨g.metric_two.one.val, g.scale.val, g.interior_d⟩
  · intro n m hm he x ht hn hs
    have hx : Face m x := ⟨he, by omega, ht, hn, hs⟩
    have g := h.sight (T := face h.base.rig n hx) (h.face_wave n m hm x hx)
    have H : ((face h.base.rig n hx).probe h.root).Fields n (fun i => i.1.fill.toCap) :=
      ⟨g.metric_two, g.face_d⟩
    exact H.pack_val

end Contrast

/-! ## Application to stored solves -/

variable {P : Buffer r} [Profile] {a₀ : SE.Seed r k} {b₀ : Batch}
  {a : Hy (SE.Seed r k)} {b : Hy Batch}

lemma contrast_varies (h : Ev (Stored P a b)) (h₀ : Stored P a₀ b₀)
    (hu : AllEarly (b.u - b₀.u) ε) :
    Contrast r k ε (b.u - b₀.u) (b.state a) (b₀.state a₀) where
  sound := h.mono Stored.sound
  base := h₀.sound
  heat := hu
  diff := .of_forall (fun _ => by
    change decode _ (_ + _) - decode _ (_ + _) = decode _ (_ - _)
    rw [← (lin_decode _).map_sub, add_sub_add_left_eq_sub])

open SmoothBranching.NP.G SmoothBranching.NP.SE

variable [SampleAPI] [RefAPI] [IntegralAPI] [GAPI] [ReducedAPI] [GaugeAPI]
  [ProfileAPI] [YMAPI] [IndicialAPI]

lemma contrast_ideal (hf : SE.Family ε a) (h : Ev (Stored P a b)) :
    Contrast r k ε b.u (b.state a) (center r k) where
  sound := h.mono Stored.sound
  base := sound_center P.rig hf.kit.valid
  diff := .of_forall (fun hz => total_sub P.rig _ hz)
  heat :=
    have sol : P.Solved (b.seed a) b.u ε :=
      ⟨small hf b.w (h.mono fun h => h.corr), h.mono fun h => h.reached⟩
    sol.early

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Furnace

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Curvature
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.AngularOps
import Mathlib.Tactic.ScopedNS

/-!
# Spectral testing

Assembly of the spectral argument in PRS I.C (SB Rb).
For a spectral test use surjectivity of the scattering matrix of
a primary, given frequency and angular cutoff. We have surjectivity
in vacuum thanks to the cone construction. On analytic arcs from
vacuum we then have sparsity of exceptions — including finiteness of
the projection from the imaginary frequency axis. This makes us
eligible for the staircase construction.

Two uses of the test:
* At high background regularity, prescribe horizon data at a passing
  frequency (`Sound`).
* For the cap argument in spherical symmetry, deduce injectivity at
  a passing frequency. This includes identifying the cap perturbation
  equations with a special case at angular cutoff zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Sphere Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastInstances.Normed Tempo

open Polaris

variable {m n : ℕ} {lam : ℂ}

/-- Pass if this half has a surjective scattering matrix (with
the square restriction satisfying a Fredholm alternative). -/
def test (seed : ∀ m, Seed m) : Pair.Test := fun half m lam =>
  ∃ p : Pair, ∃ i, p.half i = half ∧
    ∃ W : Scatter m, Scatters p i lam (seed m) W ∧ Function.Surjective W ∧
      (Function.Surjective (W.comp (wheel m).square) →
        Function.Injective (W.comp (wheel m).square))

/-! ## Genericity -/

variable {p q : Pair} {i j : Bool}

/-- Producing arbitrary metric horizon outputs with zero gas:
this step uses the vacuum cone solution. -/
theorem vacuum_metric [CurvatureAPI] (hp : p.Valid) (vac : ¬p.Live)
    (hz : 0 ≤ lam.re) {seed : Seed m} (hs : Seeds m seed)
    {W : Scatter m} (hw : Scatters p i lam seed W) (u : Polar m) :
    ∃ v, W v = (u,0) := by
  obtain ⟨v, M, hM, hv, ht⟩ := hs.vacuum lam hz u
  have hi : Inbound p i lam 1 seed v (M,0) := by
    refine ⟨?_, CurvatureAPI.vacuum hp vac hM i 1⟩
    have hc := hM.smooth.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds (by constructor <;> norm_num : (-4 : ℝ) ∈ belt))
    rw [← hv]
    exact hc.continuousWithinAt
  obtain ⟨turn, e, -⟩ := hw.captures _ _ hi u 0
    (by rw [(hp.vacuum vac i).1]; exact ht)
    (fun _ _ => by rw [Packet.zero_apply]; exact tendsto_const_nhds)
  exact ⟨_, e⟩

theorem vacuum_surjective [CurvatureAPI] (hp : p.Valid) (vac : ¬p.Live)
    (hz : 0 ≤ lam.re) {seed : Seed m} (hs : Seeds m seed)
    {W : Scatter m} (hw : Scatters p i lam seed W)
    (fred : Function.Injective ((wheel m).block W) →
      Function.Surjective ((wheel m).block W)) :
    Function.Surjective W := by
  rintro ⟨u, g⟩
  obtain ⟨f, hf⟩ := fred (hw.vacuum vac) g
  change (W (0,f)).2 = g at hf
  obtain ⟨v, hv⟩ := vacuum_metric hp vac hz hs hw (u - (W (0,f)).1)
  refine ⟨v + (0,f), ?_⟩
  rw [map_add, hv]
  exact Prod.ext (sub_add_cancel ..) ((zero_add _).trans hf)

section
variable [WheelAPI] [Compatibility] [CurvatureAPI] [ExceptionTheory]

variable {seed : ∀ m, Seed m}

theorem sparse {G : ℝ → Pair} {L : ℝ} (arc : Pair.Arc G i L)
    (hs : Seeds m (seed m)) :
    (∀ z : ℂ, 0 ≤ z.re → test seed ((G 0).half i) m z) ∧
      Sparse L (fun a z => ¬ test seed ((G a).half i) m z) := by
  obtain ⟨W, schedule, scatters, high⟩ :=
    WheelAPI.scattering G i L arc m (seed m) hs (fun a ha z hz =>
      Compatibility.compact (G a) (arc.valid a ha) i z hz m (seed m) hs)
  have pass {a} (ha : a ∈ Icc 0 L) {z : ℂ} (hz : 0 ≤ z.re)
      (surj : Function.Surjective (W a z)) :
      test seed ((G a).half i) m z :=
    ⟨G a, i, rfl, W a z, scatters a ha z hz, surj,
      (ExceptionTheory.fred schedule a ha z hz).1.mpr⟩
  have h0 : 0 ∈ Icc 0 L := left_mem_Icc.mpr arc.pos.le
  have vac : ¬(G 0).Live := fun h => lt_irrefl _ ((arc.live 0 h0).mp h)
  have surj (z : ℂ) (hz : 0 ≤ z.re) : Function.Surjective (W 0 z) :=
    vacuum_surjective (arc.valid _ h0) vac hz hs (scatters 0 h0 z hz)
      (ExceptionTheory.fred schedule 0 h0 z hz).2.mp
  have sp := ExceptionTheory.sparse schedule high surj
  refine ⟨fun z hz => pass h0 hz (surj z hz), ⟨?_, ?_, ?_⟩⟩
  · intro a ha
    apply (sp.vertical a ha).subset
    rintro z ⟨hz, fail⟩
    exact ⟨hz, mt (pass ha hz) fail⟩
  · intro z hz
    apply (sp.horizontal z hz).subset
    rintro a ⟨ha, fail⟩
    exact ⟨ha, mt (pass ha hz) fail⟩
  · apply sp.imaginary.subset
    rintro a ⟨ha, z, hz, fail⟩
    exact ⟨ha, z, hz, mt (pass ha hz.ge) fail⟩

theorem spectrum (hs : ∀ m, Seeds m (seed m)) :
    Pair.Spectrum (test seed) := by
  intro G i L arc
  exact {
    vacuum := fun m => (sparse arc (hs m)).1
    axis := fun m => (sparse arc (hs m)).2.imaginary
    horizontal := fun m z hz => ((sparse arc (hs m)).2.horizontal z hz).countable
    vertical := fun m a ha => ((sparse arc (hs m)).2.vertical a ha).countable }

end

/-! ## Locality

Preparing to transfer between pairs sharing a primary.
-/

def Same (p : Pair) (i : Bool) (q : Pair) (j : Bool) : Prop :=
  p.half i = q.half j

variable {y : ℝ}

namespace Same

variable (h : Same p i q j)
include h

theorem symm : Same q j p i := Eq.symm h

theorem c : p.c i = q.c j :=
  congrArg Pair.Half.c h

theorem vals (hy : y ≤ p.c i) :
    (p.rad i).q y = (q.rad j).q y ∧
    (p.rad i).k y = (q.rad j).k y ∧
    (p.rad i).R y = (q.rad j).R y ∧
    (p.rad i).l y = (q.rad j).l y ∧
    (p.rad i).f y = (q.rad j).f y := by
  have hy' := hy.trans_eq h.c
  have e := congrArg (fun b : Pair.Half =>
    (b.rad.q y, b.rad.k y, b.rad.R y, b.rad.l y, b.rad.f y)) h
  simpa only [Pair.half, ite_eq_left hy, ite_eq_left hy', Prod.mk.injEq] using e

theorem small : p.Small i n ↔ q.Small j n := by
  unfold Pair.Small Pair.b Pair.κ
  rw [(h.vals le_rfl).2.1, h.c]

theorem params_eq (hy : y < p.c i) :
    params (p.rad i) y = params (q.rad j) y := by
  have ek : (p.rad i).k =ᶠ[𝓝 y] (q.rad j).k :=
    (ge_mem_nhds hy).mono fun _ e => (h.vals e).2.1
  have el : (p.rad i).l =ᶠ[𝓝 y] (q.rad j).l :=
    (ge_mem_nhds hy).mono fun _ e => (h.vals e).2.2.2.1
  rw [params, params, (h.vals hy.le).1, ek.eq_of_nhds, el.eq_of_nhds, el.deriv_eq, ek.deriv_eq]

theorem particle_eq (hy : y < p.c i) (z) :
    particle (p.rad i) y z = particle (q.rad j) y z := by
  have ef : Function.uncurry (p.rad i).f =ᶠ[𝓝 (y,z)] Function.uncurry (q.rad j).f :=
    (continuousAt_fst.eventually (ge_mem_nhds hy)).mono fun _ e =>
      congrFun (h.vals e).2.2.2.2 _
  unfold particle Pair.fy Pair.fz
  rw [ef.fderiv_eq, (h.vals hy.le).2.2.2.2]

theorem stress_eq (hy : y ≤ p.c i) :
    stress (m := m) (p.rad i) y = stress (q.rad j) y := by
  obtain ⟨eq, -, eR, -, ef⟩ := h.vals hy
  funext u f
  rw [stress, stress, eq, eR, ef]

variable {s : Seed m} {v : Column m} {P : Profile m}

theorem inbound (hp : Inbound p i lam n s v P) :
    Inbound q j lam n s v P := by
  refine ⟨hp.1, fun t ht => ?_⟩
  rw [← h.c] at ht
  have r := hp.2 t ht
  obtain ⟨eq, ek, -, el, -⟩ := h.vals ht.2.le
  refine ⟨⟨r.reg.state, r.reg.gas, by rw [← eq]; exact r.reg.band⟩, fun hn => ?_⟩
  have e := r.evo (eq.symm ▸ hn)
  have H : total (p.rad i) 0 P t = total (q.rad j) 0 P t := by
    rw [total, total, h.stress_eq ht.2.le]
  constructor
  · rw [← el]; exact e.du
  · rw [← H, ← h.params_eq ht.2]; exact e.dw
  · rw [← H, ← h.params_eq ht.2, ← eq]; exact e.dd
  · intro z hz
    rw [vlasov, ← eq, ← ek, ← el, ← h.particle_eq ht.2]
    exact e.gas z hz

theorem transverse (P : Profile m) (e : ℝ) :
    (fun t => P.gas t (Pair.zTr ((p.rad i).q t) e))
      =ᶠ[𝓝[<] (p.c i)] (fun t => P.gas t (Pair.zTr ((q.rad j).q t) e)) :=
  eventually_mem_nhdsWithin.mono fun _ ht => by dsimp; rw [(h.vals (le_of_lt ht)).1]

theorem trace {M : State m} {b : BandData m}
    (tr : Trace (p.rad i) (p.c i) (𝓝[<] (p.c i)) P M b) :
    Trace (q.rad j) (q.c j) (𝓝[<] (q.c j)) P M b := by
  rw [← h.c]
  refine ⟨tr.state, fun e he => (tr.tr e he).congr' (h.transverse _ _), ?_, ?_⟩
  · rw [← h.stress_eq le_rfl]
    refine tr.stress.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using by rw [h.stress_eq (le_of_lt ht)]
  · refine tr.qdw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using by rw [(h.vals (le_of_lt ht)).1]

end Same

/-! ## Two implications of passing the test -/

variable {seed : ∀ m, Seed m}

/-- Strong realization of horizon data. -/
theorem sound (hs : ∀ m, Seeds m (seed m)) : Sound (test seed) := by
  intro m
  refine ⟨seed m, hs m, ?_⟩
  intro p _ i lam _ pass n hn sm u b cb
  obtain ⟨q, j, e, W, hw, surj, -⟩ := pass
  change Same q j p i at e
  obtain ⟨⟨v,turn⟩, hv⟩ := surj (u,b)
  obtain ⟨P, M, hP, tr, hM⟩ := hw.realizes n hn (e.small.mpr sm) v turn u b hv cb
  exact ⟨v, P, M, e.inbound hP, e.trace tr, hM⟩

/-- Injectivity for spherically symmetric profiles. -/
theorem radial_kernel (hs : Seeds 0 (seed 0)) (pass : test seed (p.half i) 0 lam)
    (v : Polar 0) (P : Profile 0) (hi : Inbound p i lam 1 (seed 0) (v,0) P)
    (hu : Tendsto (fun y => (P.state y).1) (𝓝[<] (p.c i)) (𝓝 0))
    (hb : ∀ e ∈ Icc (1.6 : ℝ) 1.9,
      Tendsto (fun y => P.gas y (Pair.zTr ((p.rad i).q y) e)) (𝓝[<] (p.c i)) (𝓝 0)) :
    v = 0 ∧ ∀ y ∈ Ioo (-4) (p.c i), P.IsAt y 0 := by
  obtain ⟨q, j, e, W, hw, surj, fred⟩ := pass
  change Same q j p i at e
  have inj : Function.Injective (W.comp (wheel 0).square) := by
    apply fred
    intro x
    obtain ⟨⟨w,f⟩, h⟩ := surj x
    exact ⟨(w.1,f), (hw.congr _ _ _ (hs.ignores rfl lam w)).symm.trans h⟩
  obtain ⟨f, out, unique⟩ :=
    hw.captures _ _ (e.symm.inbound hi) 0 0
      (by rw [e.c]; exact hu)
      (fun t ht => by
        rw [e.c, Packet.zero_apply]
        exact (hb t ht).congr' (e.symm.transverse _ _))
  have hf : (v,f) = 0 := inj (out.trans (map_zero _).symm)
  have hv : v = 0 := congrArg Prod.fst hf
  rw [← e.c]
  exact ⟨hv, unique (Prod.ext hv rfl) (congrArg Prod.snd hf)⟩

/-! ## The cap-column calculation

We turn a kernel in the radial equations used for cap matching
into a kernel in the scattering problem. The latter actually uses
fewer constraints at the horizon (only undifferentiated metric,
and pointwise transverse trace).
-/

namespace RadialKernel

variable (h : Seam.Column)

/-- Package the scalar variables as angular fields of degree zero. -/
def row (u v : ℂ) : Data 0 :=
  (Scalar.const 0 u, Scalar.const 0 v, 0)

def profile : Profile 0 :=
  (fun y => ((row (h.u y) (h.v y), 0), row (h.d y) (-h.w y), 0),
   fun y z => Gas.const 0 (h.g y z))

theorem state_eq :
    (profile h).state = fun y => ((row (h.u y) (h.v y), 0), row (h.d y) (-h.w y), 0) := rfl

theorem gas_eq :
    (profile h).gas = fun y z => Gas.const 0 (h.g y z) := rfl

variable {h}

theorem cd_state (hr : h.Regular y) :
    ContDiffAt ℝ 1 (profile h).state y :=
  let c := (Scalar.const 0).restrictScalars ℝ
  let put {f g} (hf : ContDiffAt ℝ 1 f y) (hg : ContDiffAt ℝ 1 g y) :
      ContDiffAt ℝ 1 (fun y => row (f y) (g y)) y :=
    (c.contDiff.comp_contDiffAt y hf).prodMk
      ((c.contDiff.comp_contDiffAt y hg).prodMk contDiffAt_const)
  ((put hr.u hr.v).prodMk contDiffAt_const).prodMk
    ((put hr.d hr.w.neg).prodMk contDiffAt_const)

theorem row_deriv {u v : ℝ → ℂ} {du dv : ℂ}
    (hu : HasDerivAt u du y) (hv : HasDerivAt v dv y) :
    HasDerivAt (fun t => row (u t) (v t)) (row du dv) y :=
  let c := (Scalar.const 0).restrictScalars ℝ
  (c.hasFDerivAt.comp_hasDerivAt y hu).prodMk
    ((c.hasFDerivAt.comp_hasDerivAt y hv).prodMk (hasDerivAt_const ..))

theorem deriv_profile {r : Radial} (hr : h.Rows r y) :
    deriv (profile h).state y =
      ((row (h.d y) (-h.w y), 0),
        row (2*(r.l y : ℂ)*h.d y - h.D r y) (-(3*h.A r y + 3*h.C r y)), 0) :=
  let c := hasDerivAt_const y (0:TF 0)
  (((row_deriv hr.du hr.dv).prodMk c).prodMk
    ((row_deriv hr.dd hr.dw.neg).prodMk c)).deriv

variable {z : ℝ}

theorem cd_gas (hr : h.Regular y) (hz : 0 < z) :
    ContDiffAt ℝ 1 (Function.uncurry (profile h).gas) (y,z) :=
  ((Gas.const 0).restrictScalars ℝ).contDiff.comp_contDiffAt _ (hr.g z hz)

theorem cont_slice (hr : h.Regular y) :
    ContinuousOn (h.g y) (Ioi 0) :=
  fun z hz =>
    ((hr.g z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt

/-! ### The two stress slots -/

open MeasureTheory

/-- Keep track of the integrand for a complex moment. -/
def Moment (R : ℝ) (b : ℂ) (w : ℝ → ℂ) : Prop :=
  IntegrableOn w (Ioi 0) ∧ b = (R : ℂ)^2 * ∫ z in Ioi (0:ℝ), w z

namespace Moment

variable {R : ℝ} {a b : ℂ} {v w : ℝ → ℂ}

theorem sub (ha : Moment R a v) (hb : Moment R b w) :
    Moment R (a-b) (fun z => v z - w z) :=
  ⟨ha.1.sub hb.1, by rw [ha.2, hb.2, integral_sub ha.1 hb.1, mul_sub]⟩

theorem mul (ha : Moment R a v) (c : ℂ) :
    Moment R (c*a) (fun z => c * v z) :=
  ⟨ha.1.const_mul _, by rw [ha.2, integral_const_mul, mul_left_comm]⟩

theorem eq_of (ha : Moment R a v) (hb : Moment R b w)
    (e : ∀ z, 0 < z → v z = w z) : a = b := by
  rw [ha.2, hb.2, setIntegral_congr_fun measurableSet_Ioi e]

end Moment

def dark (r : Radial) (y : ℝ) (j : ℤ) (z : ℝ) : ℂ :=
  (r.f y z : ℂ)^2 * (z:ℂ)^j / z

def light (r : Radial) (h : Seam.Column) (y : ℝ) (j : ℤ) (z : ℝ) : ℂ :=
  2 * (r.f y z : ℂ) * h.g y z * (z:ℂ)^j / z

def diff (r : Radial) (h : Seam.Column) (y : ℝ) (j : ℤ) (z : ℝ) : ℂ :=
  light r h y j z - 2*h.u y*dark r y j z

abbrev load (r : Radial) (h : Seam.Column) (y : ℝ) : Source 0 :=
  total r 0 (profile h) y

def loadAt (r : Radial) (h : Seam.Column) (y z : ℝ) : Source 0 :=
  stressInt (ray (r.q y) z) (r.f y z)
    (((profile h).state y).1, (profile h).gas y z)

section

variable (hp : p.Valid) (hy : y < p.Y - p.c (!i))
include hp hy
local notation "r" => p.rad i

theorem moment_int (w : ℝ → ℂ) (hw : ContinuousOn w (Ioi 0))
    (hs : ∀ z, (r).f y z = 0 → w z = 0) : IntegrableOn w (Ioi 0) := by
  obtain ⟨a, ha, b, hclip⟩ := z_clip ((r).q y)
  have hw' : ContinuousOn w (Icc a b) := hw.mono (fun _ hz => ha.trans_le hz.1)
  refine .of_forall_sdiff_eq_zero hw'.integrableOn_Icc measurableSet_Ioi ?_
  intro z hz
  exact hs z (f_zero hp hy hz.1 (fun he => hz.2 (hclip z hz.1 he)))

theorem cont_f : ContinuousOn (fun z => ((r).f y z : ℂ)) (Ioi 0) :=
  fun z hz => (cplx ((hp.f_two _ _ hy z hz).comp z
    (contDiffAt_const.prodMk contDiffAt_id))).continuousAt.continuousWithinAt

omit hp hy in
theorem cont_pow {w : ℝ → ℂ} (hw : ContinuousOn w (Ioi 0)) (j : ℤ) :
    ContinuousOn (fun z => w z * (z:ℂ)^j / z) (Ioi 0) :=
  let c : ContinuousOn Complex.ofReal (Ioi 0) := Complex.continuous_ofReal.continuousOn
  have hn : ∀ z ∈ Ioi (0:ℝ), (z:ℂ) ≠ 0 :=
    fun _ hz => Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hz).ne'
  (hw.mul (c.zpow₀ j (fun z hz => Or.inl (hn z hz)))).div c hn

theorem dark_moment (j : ℤ) :
    Moment ((r).R y) (↑((r).R y ^ 2 * Radial.moment j ((r).f y) : ℝ)) (dark r y j) := by
  constructor
  · refine moment_int hp hy _ (cont_pow ((cont_f hp hy).pow 2) j) ?_
    intro z hz
    simp [dark, hz]
  · rw [Complex.ofReal_mul, Complex.ofReal_pow, Radial.moment, ← integral_complex_ofReal]
    simp only [dark, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_zpow]

variable (hr : h.Regular y)
include hr

theorem light_moment (j : ℤ) :
    Moment ((r).R y) (h.moment r j y) (light r h y j) := by
  refine ⟨moment_int hp hy _
    (cont_pow ((continuousOn_const.mul (cont_f hp hy)).mul (cont_slice hr)) j) ?_, rfl⟩
  intro z hz
  simp [light, hz]

theorem C_moment :
    Moment ((r).R y) (h.C r y) (diff r h y 0) :=
  (light_moment hp hy hr 0).sub ((dark_moment hp hy 0).mul (2*h.u y))

theorem D_moment :
    Moment ((r).R y) (h.D r y) (diff r h y (-2)) :=
  (light_moment hp hy hr (-2)).sub ((dark_moment hp hy (-2)).mul (2*h.u y))

theorem load_moment (L : Source 0 →L[ℂ] ℂ) :
    Moment ((r).R y) (L (load r h y)) (fun z => L (loadAt r h y z) / z) := by
  have hi : IntegrableOn (fun z => z⁻¹ • loadAt r h y z) (Ioi (0:ℝ)) :=
    integrable_stress hp hy _ (fun z hz => ((cd_gas hr hz).comp z
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt)
  have e : (fun z => L (loadAt r h y z) / z) =
      fun z => L (z⁻¹ • loadAt r h y z) := by
    funext z
    rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.ofReal_inv, div_eq_inv_mul]
  rw [e]
  refine ⟨L.integrable_comp hi, ?_⟩
  rw [L.integral_comp_comm hi, load, total, Fields.state_zero, Pi.zero_apply, add_zero,
    stress, ← Complex.coe_smul, map_smul, smul_eq_mul, Complex.ofReal_pow]
  rfl

end

open ContinuousLinearMap (fst snd)

def yy (g : SO) : Source 0 →L[ℂ] ℂ :=
  ((Angular.eval (b := scalarFiber) (m := 0) g).comp (fst ℂ _ _)).comp (fst ℂ _ _)

def sy (g : SO) : Source 0 →L[ℂ] ℂ :=
  (((Angular.eval (b := scalarFiber) (m := 0) g).comp
    (fst ℂ _ _)).comp (snd ℂ _ _)).comp (fst ℂ _ _)

theorem yy_apply (g T) : yy g T = T.1.1 g := rfl
theorem sy_apply (g T) : sy g T = T.1.2.1 g := rfl

section

variable (hp : p.Valid) (hy : y < p.Y - p.c (!i))
    (hr : h.Regular y)
include hp hy hr

local notation "r" => p.rad i
open Formula

theorem yy_load (g : SO) :
    (load r h y).1.1 g = 2 * h.D r y := by
  refine (load_moment hp hy hr (yy g)).eq_of ((D_moment hp hy hr).mul 2) ?_
  intro z hz
  simp only [yy_apply, loadAt, stressInt_apply, tensor, Angular.smul_apply,
    moment0_low, beta, Angular.sub_apply, val0_apply, state_eq, row,
    Scalar.const_apply, gas_eq, Gas.const_apply, smul_eq_mul, ray, Complex.ofReal_inv,
    diff, light, dark]
  rw [_root_.zpow_neg, zpow_ofNat]
  ring

theorem sy_load (g : SO) :
    (load r h y).1.2.1 g = h.C r y - 2*((r).q y : ℂ)*h.D r y - 2*h.v y*(r).D y := by
  refine (load_moment hp hy hr (sy g)).eq_of
    (((C_moment hp hy hr).sub ((D_moment hp hy hr).mul _)).sub
      ((dark_moment hp hy (-2)).mul _)) ?_
  intro z hz
  simp only [sy_apply, loadAt, stressInt_apply, tensor, one_mul, Angular.smul_apply,
    Angular.sub_apply, moment0_low, beta, gamma, ham, Angular.add_apply,
    val0_apply, map_zero, state_eq, row, Scalar.const_apply,
    Angular.zero_apply, mul_zero, add_zero, gas_eq, Gas.const_apply,
    smul_eq_mul, ray, Complex.ofReal_inv, Radial.energy, diff, light, dark, zpow_zero]
  rw [_root_.zpow_neg, zpow_ofNat]
  push_cast
  field_simp

end

/-! ### Radial equations -/

section

variable (hp : p.Valid) (hy : y < p.Y - p.c (!i))
local notation "r" => p.rad i

include hp hy

open Formula

/-- The two Einstein slots. The sy reduction uses the balance laws. -/
theorem radial_einstein (hr : h.Regular y) (rows : h.Rows r y)
    (bal : h.Balances r lam y) :
    (deriv (profile h).state y).2.1 =
      evolveW lam (params r y) ((profile h).state y, load r h y) := by
  rw [deriv_profile rows, evolveW_apply, symbInv]
  refine Prod.ext (Angular.ext _ _ fun g => ?_)
    (Prod.ext (Angular.ext _ _ fun g => ?_) (Subsingleton.elim ..))
  · simp only [Prod.fst_sub, Angular.smul_apply, Angular.sub_apply, yy_load hp hy hr,
      actualReg, reg, row, state_eq, params_l, Scalar.const_apply, smul_eq_mul]
    ring
  · simp only [Prod.fst_sub, Prod.snd_sub, Angular.smul_apply, Angular.sub_apply,
      yy_load hp hy hr, sy_load hp hy hr, actualReg, reg, B, state_eq, row, map_zero,
      lap_low, Angular.add_apply, Angular.zero_apply, Scalar.const_apply,
      smul_eq_mul, params, Params.q, Params.k, Params.l, Params.dl]
    have hl := bal.lEq
    rw [rows.dd.deriv, Seam.Column.B] at hl
    rw [(hp.dl _ _ hy).deriv, Seam.Column.A, Radial.P] at hl ⊢
    push_cast at hl ⊢
    linear_combination 4 * hl + 2 * ((r).l y : ℂ) * bal.rEq

end

open Formula in
theorem radial_vlasov {r : Radial} (hr : h.Regular y) (ha : h.Along r lam y) (hz : 0 < z) :
    vlasov r lam (profile h) y z = 0 := by
  let C := (Gas.const 0).restrictScalars ℝ
  have df (d) : fderiv ℝ (Function.uncurry (profile h).gas) (y,z) d =
      Gas.const 0 (fderiv ℝ (Function.uncurry h.g) (y,z) d) := by
    change fderiv ℝ (C ∘ Function.uncurry h.g) _ _ = _
    rw [fderiv_comp _ C.differentiableAt ((hr.g z hz).differentiableAt one_ne_zero),
      C.fderiv]; rfl
  rw [vlasov, sub_eq_zero, df, ha.transport z hz, gasSource_apply, spin_low, smul_zero,
    sub_zero, emit, spin_low, smul_zero, add_zero]
  apply Angular.ext
  intro g
  simp only [zham, du_apply, state_eq, gas_eq, row, smul_zero, sub_zero, map_zero, add_zero,
    Angular.add_apply, Angular.smul_apply, Angular.sub_apply, val0_apply,
    Scalar.const_apply, Gas.const_apply, smul_eq_mul, particle, Complex.ofReal_mul]
  ring

variable (hp : p.Valid) (hk : h.Kernel (p.rad i) lam (p.c i) (p.ehi i))
include hp hk

theorem band (hy : y ∈ Ico (-4) (p.c i)) :
    Banded ((p.rad i).q y) ((profile h).gas y) := by
  intro z hz he
  have hh : h.g y z = 0 := by
    by_contra hg
    obtain ⟨lo, hi⟩ := hk.band _ hy z hz hg
    apply he
    rw [abs_of_pos ((Real.sqrt_nonneg _).trans_lt lo)]
    exact ⟨lt_trans (by rw [Real.lt_sqrt (by norm_num)]; norm_num) lo,
           hi.trans ((hp.ehi_bounds i).2.trans (by norm_num))⟩
  simp only [gas_eq, hh, map_zero]

theorem reduced (hy : y ∈ Ico (-4) (p.c i)) :
    ReducedAt (p.rad i) lam 1 0 (profile h) y := by
  have hr := hk.regular _ hy
  have ha := hk.along _ hy
  refine ⟨⟨cd_state hr, fun _ => cd_gas hr, band hp hk hy⟩, fun _ => ?_⟩
  constructor
  · rw [deriv_profile ha.toRows, du_apply, state_eq]
    exact Prod.ext rfl (Subsingleton.elim ..)
  · exact radial_einstein hp (hy.2.trans (hp.c_lt i)) hr ha.toRows (hk.balances _ hy)
  · exact Subsingleton.elim ..
  · exact fun _ hz => radial_vlasov hr ha hz

/-! ### Boundary conditions -/

omit hp hk in
theorem row_eq {u v : ℂ} {x : Data 0}
    (he : ∀ g, x.1 g = u ∧ x.2.1 g = v) :
    row u v = x :=
  Prod.ext
    (Angular.ext _ _ (fun g => (Scalar.const_apply ..).trans (he g).1.symm))
    (Prod.ext (Angular.ext _ _ (fun g => (Scalar.const_apply ..).trans (he g).2.symm))
      (Subsingleton.elim ..))

omit hp in
theorem center {s : Seed 0} (hs : Seeds 0 s) :
    ∃ v, (profile h).state (-4) = s lam (v,0) := by
  obtain ⟨a,b,u,v,d,w⟩ := hk.core
  have H := hs.gauge rfl lam ((row a b,0),0)
  simp only [row, Scalar.const_apply] at H
  refine ⟨(row a b,0), ?_⟩
  simp only [state_eq, u, v, d, w]
  exact Prod.ext
    (Prod.ext (row_eq (fun g => ⟨(H g).1, (H g).2.1⟩)) (Subsingleton.elim ..))
    (Prod.ext (row_eq (fun g => (H g).2.2)) (Subsingleton.elim ..))

omit hp in
theorem horizon :
    Tendsto (fun y => ((profile h).state y).1) (𝓝[<] (p.c i)) (𝓝 0) := by
  have c : Tendsto (Scalar.const 0) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (Scalar.const 0).continuous.tendsto 0
  exact ((c.comp hk.horizon.u).prodMk_nhds
    ((c.comp hk.horizon.v).prodMk_nhds tendsto_const_nhds)).prodMk_nhds tendsto_const_nhds

theorem transverse (e : ℝ) (he : e ∈ Icc (1.6 : ℝ) 1.9) :
    Tendsto (fun y => (profile h).gas y (Pair.zTr ((p.rad i).q y) e))
      (𝓝[<] (p.c i)) (𝓝 0) := by
  have c : Tendsto (Gas.const 0) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (Gas.const 0).continuous.tendsto 0
  have hy := (hp.frozen i _ (hp.c_lt i)).dq.continuousAt
  have z : ContinuousAt (fun y => Pair.zTr ((p.rad i).q y) e) (p.c i) :=
    continuousAt_const.add (continuousAt_const.add (continuousAt_const.mul hy)).sqrt
  have hz : 0 < Pair.zTr ((p.rad i).q (p.c i)) e :=
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num) he.1) (Real.sqrt_nonneg _)
  exact c.comp ((hk.horizon.g _ hz).comp
    (tendsto_id.prodMk z.continuousWithinAt))

/-- Conclude by injectivity on radial profiles. -/
theorem vanish (hs : Seeds 0 (seed 0))
    (pass : test seed (p.half i) 0 lam) (hy : y ∈ Ico (-4) (p.c i)) :
    h.u y = 0 ∧ h.v y = 0 := by
  obtain ⟨v, eq⟩ := center hk hs
  have hi : Inbound p i lam 1 (seed 0) (v,0) (profile h) := by
    refine ⟨?_, fun _ h => reduced hp hk (Ioo_subset_Ico_self h)⟩
    rw [← eq]
    exact (cd_state (hk.regular _ ⟨le_rfl, hy.1.trans_lt hy.2⟩)).continuousAt.continuousWithinAt
  obtain ⟨hv, zero⟩ :=
    radial_kernel hs pass v _ hi (horizon hk) (transverse hp hk)
  have hy0 : (profile h).state y = 0 := by
    rcases hy.1.eq_or_lt with e|e
    · rw [← e, eq, hv, ← Prod.zero_eq_mk, map_zero]
    exact (zero _ ⟨e, hy.2⟩).state
  have u := congrArg (fun s : State 0 => s.1.1.1 1) hy0
  have v := congrArg (fun s : State 0 => s.1.1.2.1 1) hy0
  simpa [state_eq, row] using And.intro u v

end RadialKernel

theorem columns_good (hs : Seeds 0 (seed 0)) :
    Seam.ColumnsGood (test seed) :=
  fun _ hp _ _ _ _ pass _ hk _ hy => RadialKernel.vanish hp hk hs pass hy

/-! ## Conclusion -/

public theorem makeSpectral [Pair.Shooting] [WheelAPI] [Polaris.ExceptionTheory]
    [Polaris.CenterAPI] [Compatibility] [CurvatureAPI] : Spectral := by
  choose s hs using CenterAPI.seeds
  exact ⟨test s, sound hs, columns_good (hs 0),
    Pair.Shooting.exists_stair _ (spectrum hs)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Spec.makeSpectral

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

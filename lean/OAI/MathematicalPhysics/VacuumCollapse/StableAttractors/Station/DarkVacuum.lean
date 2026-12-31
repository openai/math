module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSpeakerAdj
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelStudio
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelSystem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.PairDual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelConstraint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailLinPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts.ChartRoundTrip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorVariationPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEHAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHessian
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondELinear

/-!
# Vacuum equations on dark fields (V J6)

The adjoint statement requires the forward PBH hypothesis. Under that
hypothesis the unstable output kills any retarded solution which is a Lie
derivative modulo a compact set in the clear region. This gives orthogonality
both to gauge sources and, by comparison, to the linearized Einstein tensor
of any test field. Apply the Einstein action Green identity.

Main steps, in order:

* In a vacuum region (`Medium`), a distribution solves the linearized
  Einstein equation if it annihilates the linearized outputs on tests in
  the physical pairing (`weak_vac`).
* The dark-invisibility argument (`potential`) shows two kinds of
  orthogonality, in the sense of zero *unstable coefficient of the
  response to a forcing*. Forcings which are themselves gauge sources
  (`gauge`); forcings corresponding to linearized Einstein outputs
  (`ein_source`). Here the equations are in lab coordinates.
* Transfer between lab `G` and aligned `GG` by naturality; the definition
  of the adjoint then yields vacuum by the second orthogonality
  (`backward_vac`). For the much easier direct equation, the unstable
  field solves the linearized Einstein equation in lab simply because
  the gauge constraint vanishes; the result `forward_vac` also includes
  the transfer to aligned coordinates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.DarkVacuum

set_option autoImplicit false

open scoped Accelerate FastAdditive
open scoped Source.Config
open Kernel ER Beat Weak MeasureTheory Filter Topology Set

local notation "Lin" => linEinPhys logScale

section
variable {g h k : TenF} {x : X 4}

lemma scale (x) : CAt ⊤ logScale x :=
  (contDiffAt_pi.mp contDiffAt_id 0).neg

lemma lin_zero (g) : Lin g 0 = 0 := by
  funext x
  unfold linEinPhys Frozen.linEin Frozen.varEin
  rw [Frozen.input_zero]
  exact (Inp.linEin_linear ..).map_zero

lemma lin_add (g) (hh : CAt 2 h x) (hk : CAt 2 k x) :
    Lin g (h + k) x = Lin g h x + Lin g k x := by
  unfold linEinPhys Frozen.linEin Frozen.varEin
  rw [Frozen.input_add _ hh hk]
  exact (Inp.linEin_linear ..).map_add _ _

lemma lin_congr (g) (e : h =ᶠ[𝓝 x] k) : Lin g h x = Lin g k x := by
  unfold linEinPhys Frozen.linEin Frozen.varEin
  rw [Frozen.input_congr_at e rfl]

end

/-! ## Weak vacuum by the Green identity -/

structure Medium (g : TenF) (D : Set (X 4)) : Prop where
  op : IsOpen D
  smooth : COn ⊤ g D
  temp {x} : x ∈ D → Temporal (unpack (g x))
  vac {x} : x ∈ D → einPhys logScale g x = 0

namespace Medium
variable {g : TenF} {D : Set (X 4)} {x : X 4}

lemma off_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} {a} (ha : Test D (a : TenF))
    (hs : COn ⊤ f D) (hz : ∀ x, a =ᶠ[𝓝 x] 0 → f x = 0) : Test D f := by
  have hc (x) (h : x ∉ tsupport a) := hz x (notMem_tsupport_iff_eventuallyEq.mp h)
  refine Test.of_supp (contDiff_iff_contDiffAt.mpr fun x => ?_) ha.compact ha.supp
    (fun x => not_imp_comm.mp (hc x))
  by_cases hx : x ∈ tsupport a
  · exact hs x (ha.supp hx)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (((isClosed_tsupport a).isOpen_compl.eventually_mem hx).mono fun y hy => hc y hy)

lemma int_pd {f : X 4 → ℝ} (h : Test D f) (i : Fin 4) :
    ∫ x, pd i f x = 0 := by
  have e := probe_pd (f := fun _ => (1 : ℝ)) (fun _ _ => contDiffAt_const) h i
  simpa [probe] using e.symm

lemma stokes {a b : X 4 → ℝ} {F : Fin 4 → X 4 → ℝ} (ha : Test D a) (hb : Test D b)
    (hF : ∀ i, Test D (F i))
    (e : ∀ x ∈ D, a x - b x = ∑ i, pd i (F i) x) :
    ∫ x, a x = ∫ x, b x := by
  have q (x) : a x - b x = ∑ i, pd i (F i) x := by
    by_cases hx : x ∈ D
    · exact e x hx
    have z {f : X 4 → ℝ} (hf : Test D f) : f x = 0 := by_contra fun h => hx (hf.mem h)
    rw [z ha, z hb, sub_self]
    exact (Finset.sum_eq_zero fun i _ => z ((hF i).pd i)).symm
  rw [← sub_eq_zero, ← integral_sub ha.integrable hb.integrable,
    integral_congr_ae (Eventually.of_forall q),
    integral_finsetSum _ (fun i _ => ((hF i).pd i).integrable)]
  exact Finset.sum_eq_zero fun i _ => int_pd (hF i) i

variable (m : Medium g D)
include m

local notation "P" => (fun x => pairDual (g x) (x 0))

lemma det (hx : x ∈ D) : (tensor g x).det ≠ 0 := (m.temp hx).lorentz.det

lemma lin {h} (hh : COn ⊤ h D) : COn ⊤ (Lin g h) D :=
  fun x hx => linEinPhys_cAt (m.smooth x hx) (m.det hx) (scale _) (hh x hx)

lemma test {a} (ha : Test D a) : Test D (Lin g a) :=
  off_test ha (m.lin fun _ _ => ha.smooth.contDiffAt) fun x hx =>
    (lin_congr _ hx).trans <| congrFun (lin_zero _) x

lemma pair_reg : COn ⊤ P D :=
  fun x hx => (pairDual_reg (m.temp hx) _).comp
    (f := fun y => (g y, y 0)) x ((m.smooth x hx).prodMk (contDiffAt_pi.mp contDiffAt_id 0))

lemma dual_test {θ : X 4 → Ten ℝ →L[ℝ] ℝ} (h : Test D θ) :
    ∃ a, Test D a ∧ ∀ x, P x (a x) = θ x := by
  have inv x (hx : x ∈ D) := pairDual_invertible (m.temp hx) (x 0)
  have reg : COn ⊤ (fun x => (P x).inverse) D :=
    fun x hx => (inv x hx).contDiffAt_map_inverse.comp (f := P) x (m.pair_reg x hx)
  refine ⟨_, h.apply reg, fun x => ?_⟩
  by_cases hz : θ x = 0
  · rw [hz, map_zero, map_zero]
  · exact (inv _ (h.mem hz)).self_apply_inverse _

-- We subtract the current at a=0 so that compact support follows
-- immediately from locality, without needing algebra of currents.

omit m in
def flux (g a w : TenF) (i : Fin 4) (x : X 4) :=
  density (g x) * Real.exp (2 * logScale x) * currentPhys logScale g a w x i

variable {a w : TenF}

lemma flux_reg (ha : COn ⊤ a D) (hw : COn ⊤ w D) (i) :
    COn ⊤ (flux g a w i) D := by
  intro x hx
  have hc := currentPhys_cAt (m := ⊤)
    (m.smooth x hx) (m.det hx) (scale _) (ha x hx) (hw x hx)
  have hd := (density_cAt (m.det hx)).comp (f := g) x (m.smooth x hx)
  exact (hd.mul (contDiffAt_const.mul (scale x)).exp).mul (contDiffAt_pi.mp hc i)

omit m in
lemma flux_eq (w : TenF) (i) (hz : a =ᶠ[𝓝 x] 0) :
    (flux g a w i - flux g 0 w i) x = 0 := by
  rw [Pi.sub_apply, sub_eq_zero, flux, flux, currentPhys, currentPhys,
    hz.self_of_nhds, grad4_congr hz]

lemma green_at (ha : COn ⊤ a D) (hw : COn ⊤ w D) (hx : x ∈ D) :
    P x (a x) (Lin g w x) - P x (Lin g a x) (w x) =
      ∑ i, pd i (flux g a w i) x := by
  rw [pairDual_apply, pairDual_apply, stressPair_comm _ (Lin g a x),
    stressPair, stressPair, ← mul_sub,
    mul_comm (Real.exp _), neg_mul, ← mul_neg]
  exact greenPhys ((m.smooth x hx).lower le_top) (m.det hx)
    ((scale _).lower le_top) (m.vac hx) ((ha x hx).lower le_top) ((hw x hx).lower le_top)

/-- On a vacuum background, move the Einstein operator across the physical pairing. -/
lemma green (ha : Test D a) (hw : COn ⊤ w D) :
    ∫ x, P x (a x) (Lin g w x) = ∫ x, P x (Lin g a x) (w x) := by
  have h : COn ⊤ a D := fun _ _ => ha.smooth.contDiffAt
  have h0 : COn ⊤ (0 : TenF) D := fun _ _ => contDiffAt_const
  have hf (i) : Test D (flux g a w i - flux g 0 w i) :=
    off_test ha (fun x hx =>
      (m.flux_reg h hw i x hx).sub (m.flux_reg h0 hw i x hx))
      (fun _ => flux_eq w i)
  refine stokes ((ha.apply m.pair_reg).apply_right (m.lin hw))
    (((m.test ha).apply m.pair_reg).apply_right hw) hf fun x hx => ?_
  rw [m.green_at h hw hx]
  have z := m.green_at h0 hw hx
  simp only [lin_zero, Pi.zero_apply, map_zero, zero_apply, sub_self] at z
  refine (sub_eq_self.mpr z.symm).symm.trans ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (pd_sub i ((m.flux_reg h hw i x hx).diff le_top)
      ((m.flux_reg h0 hw i x hx).diff le_top)).symm

/-- Weak vacuum follows just from testing against linearized Einstein
outputs, using the preceding identity on representatives. -/
lemma weak_vac {u : 𝒲 TenF} (hu : Valid D u)
    (hz : ∀ a, Test D a →
      wlim (∫ y, stressPair (g y) (u y) (Lin g a y) (y 0)) = 0)
    (hx : x ∈ D) : WEq (Lin g u) 0 x := by
  apply wEq_scalar
  intro b
  simp only [Pi.zero_apply, map_zero]
  have cv {φ} (t : Test D φ) :
      Tendsto (Weak.seq (probe (fun y => b (Lin g u y)) φ)) atTop (𝓝 0) := by
    obtain ⟨a, ha, ea⟩ := m.dual_test (t.smul_right (φ := fun _ => b) fun _ _ => contDiffAt_const)
    let θ := fun y => P y (Lin g a y)
    have hθ : Test D θ := (m.test ha).apply m.pair_reg
    have ee [Tick] (y) : θ y (u y) = stressPair (g y) (u y) (Lin g a y) (y 0) :=
      (pairDual_apply ..).trans (stressPair_comm ..)
    have e : opPair u θ = 0 := by
      unfold opPair
      simp_rw [ee]
      exact hz a ha
    rw [← e]
    apply (hu.opPair_tendsto hθ).congr
    intro n
    let : Tick := ⟨n⟩
    refine (m.green ha hu.smooth).symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall fun y =>
      DFunLike.congr_fun (ea y) (Lin g u y))
  have hd := m.op.mem_nhds hx
  refine ⟨⟨D, hd, ?_, fun t => converges_of_tendsto (cv t)⟩, WAt.zero, D, hd, fun {φ} t => ?_⟩
  · intro _ y hy
    exact (m.lin hu.smooth y hy).clm b
  · rw [pair_zero]
    exact wlim_eq (cv t)

end Medium

/-! ## Gauge orthogonality via finite-dimensional observation -/

-- If the output F approaches a nuisance space, its initial value
-- already belongs to that space.

lemma recover {B L I : Type} [AddCommGroup B] [Module ℝ B]
    [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    (F : B →ₗ[ℝ] (I → ℝ)) (N : L →ₗ[ℝ] (I → ℝ)) (b : B)
    (a : ℕ → B) (v : ℕ → L)
    (observe : ∀ T : B →ₗ[ℝ] ℝ, Tendsto (fun n => T (a n)) atTop (𝓝 0) → T b = 0)
    (h : Tendsto (fun n => F (a n) - N (v n)) atTop (𝓝 0)) :
    F b ∈ N.range := by
  by_contra he
  obtain ⟨f, t, ht, hall⟩ := geometric_hahn_banach_point_closed
    N.range.convex N.range.closed_of_finiteDimensional he
  have hz (x) : f (N x) = 0 := by
    by_contra hn
    have g := hall _ (N.mem_range_self ((t / f (N x)) • x))
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at g
    exact lt_irrefl _ g
  have hb : f (F b) = 0 := by
    apply observe (f.toLinearMap.comp F)
    simpa [Function.comp_def, hz] using (f.continuous.tendsto _).comp h
  rw [hb] at ht
  exact ht.not_ge (le_of_lt (by simpa using hall 0 N.range.zero_mem))

public lemma test_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : E →L[ℝ] F) (d : Detector) {f : X 3 → E} (hf : CAt ⊤ f d.d) :
    d.test (b ∘ f) = b (d.test f) := by
  unfold Detector.test
  rw [b.iteratedFDeriv_comp_left hf (by norm_cast)]
  rfl

public lemma test_skyQ {d : Detector} (hd : d.Good) {f} (hf : CAt ⊤ f d.d)
    (g : Mat 4) (v : X 4)
    (he : f =ᶠ[𝓝[shell 3] d.d] fun u => g.skyQ u ⬝ᵥ v) :
    d.test f = 0 := by
  let w := g.skyFrame.inv.mv v
  let L : X 3 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (-(dotProductBilin ℝ ℝ (X.tail w)))
  have eq : f =ᶠ[𝓝[shell 3] d.d] fun u => w 0 + L u := by
    filter_upwards [he] with u hu
    rw [hu, dotProduct_comm, Mat.skyQ, Mat.dot_tp_mv]
    have hx := X.dot_cons 1 (w 0) (-u) (X.tail w)
    rw [X.cons_tail, one_mul, neg_dotProduct, dotProduct_comm u] at hx
    exact hx
  unfold Detector.test
  rw [shell_hessian_congr hd.d (hf.lower le_top)
    (contDiffAt_const.add L.contDiff.contDiffAt) eq hd.db hd.dc hd.bc, iteratedFDeriv_two_apply]
  rw [show fderiv ℝ (fun x => w 0 + L x) = fun _ => L from
    funext fun _ => (L.hasFDerivAt.const_add _).fderiv]
  simp

variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ}
variable (hs : s.Good) (hl : s.Lobby R)
include hs hl

open Cyl (tube)

/-- If the retarded solution in lab is Lie modulo a compact in the
clear domain, late echoes of its unstable coefficient have readings
approaching sky-affine (`Studio.potential`). By `recover`, even before
echo the readings are sky-affine, so detector measurements vanish and
forward PBH applies. -/
lemma potential (pb : s.inDark R = ⊥) {f : TenF} (hf : Transient c f)
    {v} (hv : COn 3 v (tube 1))
    (hp : ∃ t, ∀ x ∈ tube 1, x 0 < t → v x = 0)
    {K : Set (X 4)} (hc : IsCompact K) (hk : K ⊆ s.clear)
    (he : ∀ y ∈ tube 1 \ (s.orbit.phi '' K),
      (s.orbit.ret f).g y = JPhys logScale s.orbit.g v y) :
    s.orbit.retU f = 0 := by
  rw [← Submodule.mem_bot ℝ, ← pb, mem_inDark]
  intro x d hd ho
  let I := {u // s.Inlet R (x, u)}
  let F : s.U →ₗ[ℝ] (I → ℝ) :=
    LinearMap.pi fun u => (s.C (x, u.val)).toLinearMap
  let N : X 4 →ₗ[ℝ] (I → ℝ) :=
    LinearMap.pi fun u => dotProductBilin ℝ ℝ (Port.q s.glass (x, u.val) (x 0))
  let b := s.orbit.retU f
  have h : F b ∈ N.range := by
    apply recover F N _ (fun n => (s.orbit.act ^ n) b)
      (fun n => v (x + X.cons (n * s.L) 0))
      (fun _ => hs.host.dynamics.observe _ _)
    exact tendsto_pi_nhds.mpr fun u => (hs.studio hl).potential hf hv hp hc hk he _ u.property
  obtain ⟨V, eV⟩ := h
  have hC := ((hs.system hl).C_smooth ho.1).comp d.d
    (f := fun u => (x, u)) (contDiffAt_const.prodMk contDiffAt_id)
  let eval : (s.U →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
  change eval (d.test _) = 0
  refine (test_map eval d hC).symm.trans ?_
  apply test_skyQ hd (CAt.clm hC eval) (s.glass x) V
  have near : ∀ᶠ u in 𝓝 d.d, s.Inlet R (x, u) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hl.inlet_near hs ho.1)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hi hu
  refine (congrFun eV.symm ⟨u, hi⟩).trans ?_
  change Sky.q s.glass x (ang u) (x 0) ⬝ᵥ V = _
  have ht := temporal_clear (hl.clear hs hi.rad.le)
  rw [ang_of_mem hu, Sky.q_self (p := x) (ht.of_le le_top) hu]

omit hl
open Aug

local notation "G" => s.orbit.g
local notation "BC(" u ")" => s.orbit.law.B s.orbit.g (s.orbit.law.linC s.orbit.g u)

lemma lab_mem (x : X 4) (I) : x ∈ s.orbit.lab I ↔ x ∈ tube 1 ∧ x 0 ∈ I := by
  rw [Play.Charts.lab, hs.domain]

omit hs in
lemma plenty : 201 ≤ (c.W : ℕ∞) := by
  budget c []

lemma run_reg {f x} (h : s.orbit.IsRun f x) :
    COn 201 x.g (tube 1) :=
  fun _ hy => (h.lin.reg.g _ ((lab_mem hs _ _).mpr ⟨hy, mem_univ _⟩)).lower plenty

lemma linC_reg {u : TenF} (h : COn 201 u (tube 1)) :
    COn 200 (s.orbit.law.linC G u) (tube 1) := by
  apply (hs.bg.studio (hs.bg.geometry.metric _) (hs.bg.reg _)).reg_linC _ h
  budget c []

lemma run_eq {f x} (h : s.orbit.IsRun f x) {z} (hz : z ∈ tube 1) {b}
    (he : f.force z = toAccel (G z) b) :
    s.orbit.law.linStress G x.g z = b := by
  have e := (hs.bg.accel_eq x.g hz).symm.trans
    ((h.lin.wave ((lab_mem hs _ _).mpr ⟨hz, mem_univ _⟩)).trans he)
  exact Function.LeftInverse.injective (unaccel_accel (hs.bg.desk.temporal _ hz)) e

lemma ret_past {f} (hf : Transient c f) :
    ∃ t, ∀ x ∈ tube 1, x 0 < t → (s.orbit.ret f).g x = 0 := by
  obtain ⟨t, ht⟩ := hf.start
  have h := hs.host.dynamics.ret_start hf.toRetarded ht
  exact ⟨t, fun _ hx hxt => h.g ((lab_mem hs _ _).mpr ⟨hx, hxt.le⟩)⟩

include hl

public lemma gauge (pb : s.inDark R = ⊥) {f : TenF} {a : VecF}
    (hf : Transient c f) (ha : COn 500 a (tube 1))
    (hp : ∃ t, ∀ x ∈ tube 1, x 0 ≤ t → a x = 0)
    (he : ∀ x ∈ tube 1, f x = toAccel (G x) (s.orbit.law.B G a x)) :
    s.orbit.retU f = 0 := by
  have h := hs.host.dynamics.ret hf.toRetarded
  obtain ⟨r, hr⟩ := ret_past hs hf
  obtain ⟨t, ht⟩ := hp
  obtain ⟨v, hv, h0, heq⟩ := hs.bg.gauge_ret
    ((run_reg hs h).lower (by decide)) (ha.lower (by decide))
    (fun x hx => run_eq hs h hx (he x hx))
    ⟨min r t, fun x hx hxt => ⟨hr x hx (lt_min_iff.mp hxt).1,
      ht x hx (lt_min_iff.mp hxt).2.le⟩⟩
  exact potential hs hl pb hf hv h0 isCompact_empty (empty_subset _) fun x hx => heq x hx.1

/-- The second orthogonality. With `w` the retarded solution for forcing
by the linearized Einstein output on `a`, `u := w - a` solves with a gauge
source, simply because the two operators (system, linearized Einstein)
differ by a gauge source (`BC`). So as in `gauge`, `u` is Lie; thus
`w` is Lie modulo a compact. -/
lemma ein_source (pb : s.inDark R = ⊥)
    {f a : TenF} {K} (hc : IsCompact K) (hk : K ⊆ s.clear)
    (hf : Transient c f) (ha : COn 201 a (tube 1))
    (hp : ∃ t, ∀ x ∈ tube 1, x 0 < t → a x = 0)
    (hoff : ∀ x ∈ tube 1 \ (s.orbit.phi '' K), a x = 0)
    (he : ∀ x ∈ tube 1, f x = toAccel (G x) (Lin G a x)) :
    s.orbit.retU f = 0 := by
  let w := (s.orbit.ret f).g
  let u := w - a
  have add : u + a = w := sub_add_cancel _ _
  have h := hs.host.dynamics.ret hf.toRetarded
  have hw : COn 201 w (tube 1) := run_reg hs h
  have hu : COn 201 u (tube 1) := fun x hx => (hw x hx).sub (ha x hx)
  have u2 := hu.lower (show (2 : ℕ∞) ≤ 201 from by decide)
  have cw := linC_reg hs hw
  have cu := linC_reg hs hu
  let b := s.orbit.law.linC G u - s.orbit.law.linC G w
  have cb : COn 200 b (tube 1) := fun x hx => (cu x hx).sub (cw x hx)
  obtain ⟨t, ht⟩ := hp
  obtain ⟨r, hr⟩ := ret_past hs hf
  have same (x) (hx : x ∈ tube 1) (hxt : x 0 < t) : u x = w x := by
    rw [← add, Pi.add_apply, ht x hx hxt, add_zero]
  have source (x) (hx : x ∈ tube 1) : s.orbit.law.linStress G u x = s.orbit.law.B G b x := by
    have e₁ : Lin G w x + BC(w) x = Lin G a x :=
      (hs.bg.lin_eq (hw.lower (by decide)) hx).symm.trans (run_eq hs h hx (he _ hx))
    have e₂ := lin_add G (u2 x hx) ((ha x hx).lower (by decide))
    rw [add] at e₂
    rw [e₂, add_right_comm, add_eq_right] at e₁
    calc
      _ = Lin G u x + BC(u) x := hs.bg.lin_eq u2 hx
      _ = BC(u) x - BC(w) x := by rw [add_comm, eq_neg_of_add_eq_zero_left e₁, sub_eq_add_neg]
      _ = _ := (hs.bg.desk.B_sub (cu.lower (by decide)) (cw.lower (by decide)) hx).symm
  have sameC := hs.bg.desk.linC_past (hu.lower (by decide)) (hw.lower (by decide)) same
  have zero (x) (hx : x ∈ tube 1) (hxt : x 0 < min r t) : u x = 0 ∧ b x = 0 :=
    ⟨(same _ hx (lt_min_iff.mp hxt).2).trans (hr _ hx (lt_min_iff.mp hxt).1),
      sub_eq_zero.mpr (sameC _ hx (lt_min_iff.mp hxt).2)⟩
  obtain ⟨v, hv, h0, hvac⟩ := hs.bg.gauge_ret u2 cb (fun _ => source _) ⟨_, zero⟩
  apply potential hs hl pb hf hv h0 hc hk
  intro x hx
  change w x = _
  rw [← add, Pi.add_apply, hoff x hx, add_zero]
  exact hvac _ hx.1

omit hl

/-! ## Transfer -/

local notation "φ" => s.orbit.phi
local notation "ψ" => s.orbit.psi
local notation "GG" => s.orbit.pull

variable {x : X 4}

omit hs in
lemma big : 202 ≤ (mid c : ℕ∞) := by
  budget c []

lemma regφ (x) : CAt 3 φ x :=
  (hs.solves.charts.phi_reg x).lower (le_trans (by decide) big)

lemma regψ (x) : CAt 202 ψ x :=
  (hs.solves.charts.psi_reg x).lower big

lemma detφ (x) : (jac φ x).det ≠ 0 :=
  (hs.solves.charts.phi_det (le_trans (by decide) big) _).ne'

omit [c.Ready] in
lemma φ_in (hx : x ∈ tube 1) : φ x ∈ tube 1 :=
  (hs.solves.charts.phi_tube (by norm_num)).mpr hx

lemma det_G (hx : x ∈ tube 1) : (tensor G x).det ≠ 0 :=
  (hs.bg.desk.temporal _ hx).lorentz.det

lemma det_GG (hx : x ∈ tube 1) : (tensor GG x).det ≠ 0 := by
  rw [Play.pull, tensor_pullTen, Mat.det_pull]
  exact mul_ne_zero (det_G hs (φ_in hs hx)) (pow_ne_zero _ (detφ hs _))

lemma reg_G (hx : x ∈ tube 1) : CAt 2 G x :=
  (hs.bg.desk.field _ hx).lower (by decide)

lemma reg_GG (hx : x ∈ tube 1) : CAt 2 GG x :=
  cAt_pullTen (regφ hs x) (reg_G hs (φ_in hs hx))

omit hs [c.Ready] in
lemma physical_φ (s : Station c) (a : TenF) :
    tensor (physical logScale (pullTen s.orbit.phi a)) =
      pullMetric s.orbit.phi (tensor (physical logScale a)) := by
  funext x
  have e := tensor_pullTen s.orbit.phi (physical logScale a) x
  rw [pullMetric, ← e]
  simp only [tensor, physical, pullTen_eq, map_smul, logScale, Play.phi_time]

lemma medium : Medium GG s.clear where
  op := isOpen_clear
  smooth _ hx := cAt_tensor_iff.mp (temporal_clear hx).smooth
  temp hx := (temporal_clear hx).temporal
  vac {x} hx := by
    have xt := clear_subset_tube hx
    have y := φ_in hs xt
    rw [← pack_unpack (einPhys _ _ x), unpack_einPhys (reg_GG hs xt) (det_GG hs xt)
      ((scale x).lower le_top), Play.pull, physical_φ,
      ein_pull (physical_metricAt (reg_G hs y) (det_G hs y) ((scale _).lower le_top))
        (regφ hs x) (detφ hs x),
      ← unpack_einPhys (reg_G hs y) (det_G hs y) ((scale _).lower le_top)]
    have hz : einPhys logScale G (φ x) = 0 := hs.bg.ein y
    rw [hz]
    rw [show unpack (0 : Ten ℝ) = (0 : Mat 4) from rfl, Mat.zero_pull]
    exact pack_unpack 0

lemma lin_pull (hx : x ∈ tube 1) {a} (ha : CAt 2 a (φ x)) :
    Lin GG (pullTen φ a) x = pullTen φ (Lin G a) x := by
  have y := φ_in hs hx
  suffices e : unpack (Lin GG (pullTen φ a) x) = unpack (pullTen φ (Lin G a) x) by
    simpa using congrArg pack e
  have hsym (z) : (tensor (physical logScale a) z).Symm := unpack_swap _
  have hreg : CAt 2 (tensor (physical logScale a)) (φ x) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      contDiffAt_pi.mp (physical_cAt ha ((scale _).lower le_top)) _
  rw [unpack_linEinPhys (reg_GG hs hx) (det_GG hs hx)
      ((scale x).lower le_top) (cAt_pullTen (regφ hs x) ha), Play.pull,
    physical_φ, physical_φ, pullTen_eq, unpack_pullSym,
    unpack_linEinPhys (reg_G hs y) (det_G hs y) ((scale _).lower le_top) ha]
  exact dEin_pullMetric
    (physical_metricAt (reg_G hs y) (det_G hs y) ((scale _).lower le_top))
    hreg (Eventually.of_forall hsym) (regφ hs x) (detφ hs x)

lemma accel_pull (f : TenF) :
    (fun x => toAccel (GG x) (pullTen φ f x)) =
      pullTen φ (fun y => toAccel (G y) (f y)) := by
  funext x
  have ht : jac φ x 0 = Pi.single 0 1 := by
    exact jac_time ((regφ hs x).diff (by decide)) s.orbit.phi_time
  simp only [Play.pull, pullTen_eq, toAccel]
  rw [normalizer_pull (detφ hs x) ht, map_smul, pullSym_rev (detφ hs x), invTen_pullSym]

/-- Both conversion (stress to acceleration) and linearized Einstein
commute with change of coordinates; compare after pulling to aligned. -/
lemma test_lab {a} (ha : Test s.clear a) {y} (hy : y ∈ tube 1) :
    s.labFromStress (Lin GG a) y = toAccel (G y) (Lin G (pullTen ψ a) y) := by
  let x := ψ y
  have hx : x ∈ tube 1 := (hs.solves.charts.psi_tube (by norm_num)).mpr hy
  have ex : φ x = y := hs.solves.charts.phi_psi y
  let rhs := fun z => toAccel (G z) (Lin G (pullTen ψ a) z)
  suffices h : pullTen φ (s.labFromStress (Lin GG a)) x = pullTen φ rhs x by
    rw [pullTen_eq, pullTen_eq, ex] at h
    exact pullSym_injective (detφ hs x) h
  dsimp only [rhs]
  have hr : CAt 2 (pullTen ψ a) (φ x) :=
    cAt_pullTen ((regψ hs _).lower (by decide)) (ha.smooth.contDiffAt.of_le (by norm_cast))
  have e := hs.solves.charts.pull_phi_psi (le_trans (by decide) big)
  rw [labFromStress, e, ← accel_pull hs]
  dsimp only
  rw [← lin_pull hs hx hr, e]

omit hs [c.Ready] in
lemma transient {D} {a} (ha : Test D a) : Transient c a := by
  obtain ⟨_, h⟩ := ha.cBd (c.r + 1000)
  have K := ha.compact.image (continuous_apply (0 : Fin 4))
  obtain ⟨r, hr⟩ := K.bddBelow
  obtain ⟨t, ht⟩ := K.bddAbove
  apply Transient.of_during (a := r) (b := t) h
  intro x hx
  by_contra hn
  exact hx ⟨hr ⟨x, subset_tsupport _ hn, rfl⟩, ht ⟨x, subset_tsupport _ hn, rfl⟩⟩

include hl in
public lemma backward_vac (pb : s.inDark R = ⊥) (v) (hx : x ∈ s.clear) :
    (s.backward v).Vac x := by
  have m := medium hs
  have adj := hs.adjoints
  refine ⟨(m.op.eventually_mem hx).mono fun _ => m.vac,
    m.weak_vac (adj.valid v).valid (fun a ha => ?_) hx⟩
  have hw := m.test ha
  refine (adj.pairing hw v).trans ?_
  have hv := transient (c := c) (adj.acceleration_test hw)
  refine (congrArg v (ein_source hs hl pb ha.compact ha.supp hv ?_ ?_ ?_
    (fun _ => test_lab hs ha))).trans (map_zero _)
  · exact fun _ _ => cAt_pullTen (regψ hs _) (ha.smooth.contDiffAt.of_le (by norm_cast))
  · obtain ⟨t, ht⟩ := (transient (c := c) ha).start
    refine ⟨t, fun x _ hx => ?_⟩
    rw [pullTen_eq, ht, map_zero]
    rw [Play.psi_time]
    exact hx.not_ge
  · intro x hx
    have e : a (ψ x) = 0 := by
      by_contra hn
      exact hx.2 ⟨_, subset_tsupport _ hn, hs.solves.charts.phi_psi x⟩
    rw [pullTen_eq, e, map_zero]

lemma forward_at (b : s.U) (hx : x ∈ s.clear) :
    Lin GG (s.unstableField b) x = 0 := by
  have xt := clear_subset_tube hx
  let u := s.orbit.continued b
  let v := s.orbit.linPhi u ∘ ψ
  have h := hs.host.dynamics.continued b
  have hv : COn 3 v (tube 1) := fun y _ =>
    ((hs.solves.linPhi_reg h.lin.reg _ (mem_univ _)).lower
      (le_trans (by decide) plenty)).comp y ((regψ hs _).lower (by decide))
  let j := s.orbit.law.J G v
  have hj : COn 2 j (tube 1) := hs.bg.desk.reg_J (by decide) hv
  have hw : COn 2 u.g (tube 1) := (run_reg hs h).lower (by decide)
  have he : s.unstableField b =ᶠ[𝓝 x] pullTen φ (u.g + j) := by
    filter_upwards [isOpen_clear.eventually_mem hx] with y hy
    have eq : j = JPhys logScale G v := hs.bg.desk.J_eq v
    rw [eq]
    exact hs.solves.linPull_eq h.lin.reg ⟨clear_subset_tube hy, mem_univ _⟩
  have y := φ_in hs xt
  have hz : Lin G j (φ x) = 0 := hs.bg.ein_J hv y
  rw [lin_congr GG he, lin_pull hs xt (a := u.g + j) ((hw _ y).add (hj _ y)), pullTen_eq,
    lin_add _ (hw _ y) (hj _ y), hz, add_zero]
  have hc := (linC_reg hs (run_reg hs h)).lower (show (1 : ℕ∞) ≤ 200 by decide)
  have h0 : BC(u.g) (φ x) = 0 := hs.bg.desk.B_zero hc (hs.continued_linC b) y
  have e : Lin G u.g (φ x) + BC(u.g) (φ x) = 0 :=
    (hs.bg.lin_eq hw y).symm.trans (run_eq hs h y (accel_linear _).map_zero.symm)
  rw [h0, add_zero] at e
  rw [e, map_zero]

public lemma forward_vac (b) (hx : x ∈ inside s) : (s.forward b).Vac x := by
  have xc := hs.clear_inside hx
  have m := medium hs
  refine ⟨(m.op.eventually_mem xc).mono fun _ => m.vac, WEq.symm (WAt.zero.eq ?_)⟩
  filter_upwards [m.op.eventually_mem xc] with y hy
  intro _
  exact (forward_at hs b hy).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.DarkVacuum

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Settings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.PulseJump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Patch.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.JPrice

/-!
# Incident lift

The incident boost carries the metric G, scale X and divided Weyl
(including the precise epsilon accuracy needed for Maxwell transport).
We lift these directly via Cartan manufacturing. Interior equations
become exact PEC; we control the lift through jets measured in tags.

Also the converse geometric readout from exact PEC in the interior;
used on both boosts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily
open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Sweep Cartan

/-! ## Interior dictionary -/

namespace Lift

variable {G : Rep} {x : V 4} {κ : ℝ} {k : ℕ∞ω} {Ω : V 4 → ℝ}

lemma weyl_defect (hg : Coord.IsMetricAt k G x)
    (hr : Coord.ricci G x = (-3*κ) • G x) : Coord.weyl G x = defect κ G x := by
  have hs : Coord.scalar G x = -3*κ*4 := by
    rw [Coord.scalar, hr, ← metricTrace_self hg.isSymm hg.det_ne, metricTrace]
    simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  funext i j k l
  simp only [Coord.weyl, Coord.schouten, hs, hr, Pi.sub_apply, kulkarni, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, defect]
  ring

lemma divided_eq [ConformalAPI] (hg : Sound Ω κ 2 G x)
    (hd : ContDiffAt ℝ 2 Ω x) (hp : 0 < Ω x) :
    Ω x • defect κ (physical Ω G) x = (Ω x)⁻¹ • Coord.weyl G x := by
  have h := hg.physical_metric hd hp
  rw [← weyl_defect h (hg.ric hp), h.conformal_weyl hg.metric (hd.inv hp.ne')
      (inv_ne_zero hp.ne') (Eventually.of_forall fun _ => rfl),
    smul_smul, sq, Pi.inv_apply, mul_inv_cancel_left₀ hp.ne']

section

variable [BridgeAPI] {u : V 4 → Raw}

lemma toSound (hk : 3 ≤ k)
    (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k u y)
    (he : ∀ᶠ y in 𝓝 x, Exact u κ y 0) :
    Sound (cap u).Ω κ k (cap u).g x where
  regular := hu.mono fun _ => cd_rawmetric
  lorentz := he.mono fun _ h => (lorentz_eta 4).pull h.det
  ricci := by
    filter_upwards [hu, he.eventually_nhds] with y hy hg hp
    exact (recover_vac (hy.of_le hk) hg hp.ne').2

lemma toDivided [ConformalAPI] (hu : ContDiffAt ℝ 3 u x)
    (he : ∀ᶠ y in 𝓝 x, Exact u κ y 0) (hp : 0 < (cap u).Ω x) :
    (cap u).d x = ((cap u).Ω x)⁻¹ • Coord.weyl (cap u).g x :=
  (recover_vac hu he hp.ne').1.trans (divided_eq
    ((toSound le_rfl (hu.eventually (by decide)) he).of_le (by decide))
    ((cd_rawIΩ hu).of_le (by decide)) hp)

lemma ofSound [ConformalAPI] {c : Cap} (h : Sound c.Ω κ 4 c.g x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (c.g y))
    (ho : ContDiffAt ℝ 4 c.Ω x) (hp : 0 < c.Ω x)
    (hd : ContDiffAt ℝ 2 c.d x)
    (he : ∀ᶠ y in 𝓝 x, c.d y = (c.Ω y)⁻¹ • Coord.weyl c.g y) :
    Made (makeVac c) c x ∧ Exact (makeVac c) κ x 0 := by
  refine makeVac_exact h.cd ho hd hs (subset_closure (mem_interior_iff_mem_nhds.mpr ?_))
  filter_upwards [h.eventually, ho.eventually (by decide), ho.continuousAt.eventually (lt_mem_nhds hp),
    he] with y hg ho hp he
  exact (physEq_zero_iff hg.lor.isSymm hg.lor.det_ne).mpr
    ⟨hp.ne', he.trans (divided_eq (hg.of_le (by decide)) (ho.of_le (by decide)) hp).symm,
      hg.ric hp⟩

end

/-! ## Lifting to PEC -/

/-- Unforced residual with unit coordinate speeds. -/
def op (x : ℝ × Gauge.JetOne TAlg × Gauge.JetOne State) :=
  principal (x.2.2.1.cof x.2.1.1) x.2.2.2 + lower x.1 x.2.1.1 x.2.1.2 x.2.2.1

def residual (c : ℝ) (a : V 4 → TAlg) (u : V 4 → State) (x : V 4) :=
  op (c, Gauge.jetOne a x, Gauge.jetOne u x)

lemma cd_op {x : ℝ × Gauge.JetOne TAlg × Gauge.JetOne State}
    (hd : (x.2.2.1.cof x.2.1.1).det ≠ 0) : ContDiffAt ℝ k op x := by poly_fam; exact hd

lemma slowOne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 → E) (x : V 4) : slowParts 1 f x = parts f x := by
  funext i
  rw [slowParts, show slow 1 i = 1 by fin_cases i <;> rfl, one_smul]

lemma resid_eq {P : Problem} (ha : P.α = 1) (u : V 4 → State) (x : V 4) :
    P.resid u x = residual P.c P.a u x - P.source u x := by
  rw [Problem.resid, ha, slowOne, slowOne]
  rfl

lemma residual_congr {c : ℝ} {a b : V 4 → TAlg} {u v : V 4 → State}
    (ha : a =ᶠ[𝓝 x] b) (hu : u =ᶠ[𝓝 x] v) :
    residual c a u x = residual c b v x := by
  rw [residual, Gauge.jetOne_congr ha, Gauge.jetOne_congr hu]; rfl

lemma cd_residual {c : ℝ} {a : V 4 → TAlg} {u : V 4 → State}
    (ha : ContDiffAt ℝ (k+1) a x) (hu : ContDiffAt ℝ (k+1) u x)
    (hd : ((u x).cof (a x)).det ≠ 0) :
    ContDiffAt ℝ k (residual c a u) x := by
  have h := (contDiffAt_const (c := c)).prodMk ((Gauge.cd_jetOne ha).prodMk (Gauge.cd_jetOne hu))
  exact (cd_op (by exact hd)).fun_comp x h

abbrev Kit := TAlg × State

def raw (s : Kit) : Raw := s.2.raw 1 s.1
def cof (s : Kit) := s.2.cof s.1
def scale (s : Kit) := s.2.I.Ω

lemma cd_raw : ContDiff ℝ k raw := by poly_fam
lemma cd_cof : ContDiff ℝ k cof := by poly_fam
lemma cd_scale : ContDiff ℝ k scale := by poly_fam

def time (f : V 4 → Kit) (x : V 4) := (f x).1
def state (f : V 4 → Kit) (x : V 4) := (f x).2
def error (f : V 4 → Kit) := residual 1 (time f) (state f)

def write (u : Raw) : Kit := (u.A 0, stateOf u.spatial)

lemma cof_write (u : Raw) : cof (write u) = u.cof := stateOf_spatial_cof u

lemma cd_write [StateAPI] {u : Raw} (h : TimeFrame u.cof) :
    ContDiffAt ℝ k write u := by
  rw [← stateOf_spatial_cof] at h
  exact ContDiffAt.prodMk (by poly_fam)
    ((cd_stateOf k h).comp u (f := Raw.spatial) (by poly_fam))

lemma h_vac {u : V 4 → Raw} (h : Exact u κ x 0) :
    hWedge (legs (u x).A) (u x).r = 0 := by
  have e : hWedge (legs (u x).A) (u x).r = hTarget (u x).I.Ω 0 :=
    sub_eq_zero.mp (show (unsplitAt u x 0).H = 0 by rw [h.eqn]; rfl)
  rw [e]
  funext i
  rw [hTarget, Pi.zero_apply, smul_zero]; rfl

lemma read_write [StateAPI] {u : V 4 → Raw}
    (h : Exact u κ x 0) (ht : TimeFrame (u x).cof) :
    raw (write (u x)) = u x :=
  recode_eq_self ht (h_vac h)

lemma error_write [DecodeAPI] {u : V 4 → Raw}
    (hu : ContDiffAt ℝ 2 u x) (he : ∀ᶠ y in 𝓝 x, Exact u κ y 0)
    (ht : TimeFrame (u x).cof) :
    error (write ∘ u) x = 0 := by
  obtain ⟨f, hf, h⟩ := decoded_residual
  let R := fun q => unsplitAt u q 0
  let P : Problem := { a := time (write ∘ u) }
  have hr : R =ᶠ[𝓝 x] 0 := he.mono fun _ h => h.eqn
  have hz : (R x, parts R x) = 0 :=
    Prod.ext hr.eq_of_nhds ((Gauge.parts_congr hr).trans (funext fun _ => pd_zero))
  have hp : P.resid (state (write ∘ u)) x = f ((u x, parts u x), R x, parts R x) :=
    h u x hu ht
  rw [hz, (hf _ ht).2, resid_eq (P := P) rfl, sub_eq_zero] at hp
  exact hp

/-- Canonical lift in our incident PEC gauges. -/
def makeKit (Ω : V 4 → ℝ) (G : Rep) (d : V 4 → T4 4) :=
  write ∘ makeVac ⟨G, Ω, d⟩

lemma scale_makeKit (Ω : V 4 → ℝ) (G : Rep) (d : V 4 → T4 4) (x : V 4) :
    scale (makeKit Ω G d x) = Ω x :=
  make_Ω ..

lemma makeKit_congr [BridgeAPI] {H : Rep} {d e : V 4 → T4 4}
    (hg : G =ᶠ[𝓝 x] H) (hd : d =ᶠ[𝓝 x] e) :
    makeKit Ω G d =ᶠ[𝓝 x] makeKit Ω H e := by
  filter_upwards [hg.eventually_nhds, hd] with y hg hd
  unfold makeKit makeVac
  exact congrArg write (make_congr hg (EventuallyEq.refl ..) hd
    (hg.mono fun _ => congrArg _) rfl)

lemma cd_makeKit [BridgeAPI] [StateAPI] {d : V 4 → T4 4}
    (hg : ContDiffAt ℝ (k+2) G x) (ho : ContDiffAt ℝ (k+2) Ω x)
    (hd : ContDiffAt ℝ k d x) (hs : ∀ᶠ y in 𝓝 x, Sliced (G y)) :
    ContDiffAt ℝ k (makeKit Ω G d) x :=
  (cd_write (makeVac_timeFrame (c := ⟨G, Ω, d⟩) hs.self_of_nhds)).comp x
    (cd_makeVac hg ho hd hs)

structure Realizes (b : Boost) (G : Rep) (f : V 4 → Kit) (x : V 4) : Prop where
  residual : error f x = 0
  full : Exact (raw ∘ f) b.κ x 0
  vanishes : (state f x).ψ = 0
  metric : (raw (f x)).metric = G x
  divided : (raw (f x)).d = b.divided G x

variable {b : Boost} {f : V 4 → Kit}

lemma Realizes.congr (h : Realizes b G f x) {g : V 4 → Kit} (e : g =ᶠ[𝓝 x] f) :
    Realizes b G g x where
  residual := (residual_congr (e.mono fun _ => congrArg Prod.fst)
    (e.mono fun _ => congrArg Prod.snd)).trans h.residual
  full := h.full.congr (e.mono fun _ => congrArg raw)
  vanishes := by rw [state, e.eq_of_nhds]; exact h.vanishes
  metric := by rw [e.eq_of_nhds]; exact h.metric
  divided := by rw [e.eq_of_nhds]; exact h.divided

lemma Realizes.toFull (h : Realizes b G f x) {P : Problem} {u : V 4 → State}
    (hc : P.c = 1) (ha : P.a =ᶠ[𝓝 x] time f) (hu : u =ᶠ[𝓝 x] state f) :
    P.Full u b.κ x := by
  refine ⟨h.full.congr ?_, by rw [hu.eq_of_nhds]; exact h.vanishes⟩
  filter_upwards [ha, hu] with y ha hu
  rw [Problem.raw, ha, hu, hc]; rfl

lemma realizes_makeKit [BridgeAPI] [StateAPI] [DecodeAPI] [ConformalAPI]
    {d : V 4 → T4 4}
    (hg : Sound b.Ω b.κ 4 G x) (hs : ∀ᶠ y in 𝓝 x, Sliced (G y))
    (ho : ContDiffAt ℝ 4 b.Ω x) (hp : 0 < b.Ω x)
    (hd : ContDiffAt ℝ 2 d x) (he : d =ᶠ[𝓝 x] b.divided G) :
    Realizes b G (makeKit b.Ω G d) x := by
  let c : Cap := ⟨G, b.Ω, d⟩
  let u := makeVac c
  have hv : ∀ᶠ y in 𝓝 x, Made u c y ∧ Exact u b.κ y 0 := by
    filter_upwards [hg.eventually, hs.eventually_nhds, ho.eventually (by decide),
      ho.continuousAt.eventually (lt_mem_nhds hp), hd.eventually (by decide), he.eventually_nhds]
      with y hg hs ho hp hd he
    exact ofSound hg hs ho hp hd he
  have e : (fun y => raw (makeKit b.Ω G d y)) =ᶠ[𝓝 x] u := by
    filter_upwards [hs, hv] with y hs hv using read_write hv.2 (makeVac_timeFrame hs)
  obtain ⟨hm, hx⟩ := hv.self_of_nhds
  refine ⟨?_, hx.congr e, rfl, by rw [e.eq_of_nhds]; exact hm.metric,
    by rw [e.eq_of_nhds, ← he.eq_of_nhds]; exact hm.divided⟩
  exact error_write (u := u) (cd_makeVac hg.cd ho hd hs) (hv.mono fun _ => And.right)
    (makeVac_timeFrame hs.self_of_nhds)

end Lift

/-! ## Edge jet calculus

Through any point t in tag space the limiting Cartesian vector
fields integrate to a local affine map from PEC space (angles frozen).
-/

namespace Rig
open Sweep.Gauge
variable (A : Rig) {t : V 4}

def line (t : V 4) (q : V 4) := t + A.pushCLM 0 t q
@[simp] lemma line_zero (t : V 4) : A.line t 0 = t := by simp [line]

lemma line_near (t : V 4) : Tendsto (A.line t) (𝓝 0) (𝓝 t) := by
  have h : Continuous (A.line t) := continuous_const.add (A.pushCLM _ _).continuous
  simpa only [line_zero] using h.tendsto 0

lemma line_eq (t q : V 4) :
    A.line t q = label (t 0 + A.dU (angle t) ⬝ᵥ q)
      (depth t + A.dD (angle t) ⬝ᵥ q) (angle t) := by
  rw [line, pushCLM_apply, push_zero, label, ← add_assoc, one_add_depth, add_smul,
    radius_smul_angle, tx_add, tx_sp]

lemma line_tags (ht : 0 < radius t) :
    ∀ᶠ q in 𝓝 0, angle (A.line t q) = angle t ∧
      depth (A.line t q) = depth t + A.dD (angle t) ⬝ᵥ q := by
  have hp : ∀ᶠ q in 𝓝 0, 0 < 1 + (depth t + A.dD (angle t) ⬝ᵥ q) :=
    (show Continuous _ from continuous_const.add
      (continuous_const.add (continuous_const.dotProduct continuous_id))).continuousAt.eventually
        (lt_mem_nhds (by simpa))
  filter_upwards [hp] with q h
  rw [line_eq]
  exact ⟨angle_label h (rad_angle ht), depth_label h (rad_angle ht)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V 4 → E} {k : ℕ∞ω}

def edgeOne (g : V 4 → E) (t : V 4) : JetOne E := (g t, A.edgeParts g t)
def edgeTwo (g : V 4 → E) := A.edgeOne (A.edgeOne g)
def edgeThree (g : V 4 → E) := A.edgeOne (A.edgeTwo g)

lemma cd_edgeOne (ht : 0 < radius t) (hg : ContDiffAt ℝ (k+1) g t) :
    ContDiffAt ℝ k (A.edgeOne g) t :=
  have h : ContDiffAt ℝ k (A.pushCLM 0) t :=
    (A.cd_pushCLM ht k).comp t (contDiffAt_const.prodMk contDiffAt_id)
  (hg.of_le le_self_add).prodMk (contDiffAt_pi.mpr fun _ =>
    (hg.fderiv_right le_rfl).clm_apply (h.clm_apply contDiffAt_const))

lemma edge_line (ht : 0 < radius t) (hg : ContDiffAt ℝ 1 g t) {f : V 4 → E}
    (h : g ∘ A.line t =ᶠ[𝓝 0] f) :
    A.edgeOne g ∘ A.line t =ᶠ[𝓝 0] jetOne f := by
  filter_upwards [h.eventually_nhds, A.line_tags ht,
    (A.line_near t).eventually (hg.eventually (by decide))] with q h hq hg
  rw [← jetOne_congr h]
  refine Prod.ext rfl (funext fun i => ?_)
  change A.edgeParts _ _ _ = parts _ _ _
  rw [edgeParts, edgeFDeriv_apply, push_zero, hq.1, ← push_zero,
    parts, pd, ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp q
      ((A.pushCLM 0 t).hasFDerivAt.const_add t)).fderiv]
  rfl

lemma two_line (ht : 0 < radius t) (hg : ContDiffAt ℝ 2 g t) {f : V 4 → E}
    (h : g ∘ A.line t =ᶠ[𝓝 0] f) :
    A.edgeTwo g t = jetTwo f 0 := by
  have e := A.edge_line ht (A.cd_edgeOne ht hg)
    (A.edge_line ht (hg.of_le (by decide)) h)
  simpa only [Function.comp_apply, line_zero, edgeTwo, jetTwo] using e.eq_of_nhds

lemma three_line (ht : 0 < radius t) (hg : ContDiffAt ℝ 3 g t) {f : V 4 → E}
    (h : g ∘ A.line t =ᶠ[𝓝 0] f) :
    A.edgeThree g t = jetThree f 0 :=
  A.two_line ht (A.cd_edgeOne ht hg) (A.edge_line ht (hg.of_le (by decide)) h)

variable {A} {a : Hy ℝ} {x : Hy (V 4)} {x₀ : V 4} {f : Hy (V 4 → E)} {n j : ℕ}

lemma Here.near_one (h : Here A a x x₀)
    (hf : NearJet n (f ∘ A.cast a) g x x₀) (hj : j+1 ≤ n) :
    NearJet j (jetOne f ∘ A.cast a) (A.edgeOne g) x x₀ :=
  (hf.of_le (by omega)).prodMk (h.near_parts hf hj)

end Rig

/-! ## Flat model -/

namespace Lift
variable {t : V 4} {k : ℕ∞ω}
open _root_.Matrix

def normal (A : Rig) (t : V 4) := eta 4 *ᵥ A.dD (angle t)
def basis : Frm TAlg := fun i => (0, Pi.single i 1, 0, 0)
def tractor (A : Rig) (t : V 4) : Tcr := (depth t, normal A t, 0)
def level (A : Rig) (t : V 4) : Raw := (tractor A t, basis, 0)
def levelKit (A : Rig) (t : V 4) := write (level A t)

lemma basis_cof : legsMat (legs basis) = 1 := by
  ext i j
  change (Pi.single j 1 : V 4) i = _
  simp [Pi.single_apply, one_apply]

variable (A : Rig)

lemma level_cof (t : V 4) : (level A t).cof = 1 := basis_cof

lemma levelKit_cof (t : V 4) : cof (levelKit A t) = 1 := (cof_write _).trans basis_cof

lemma levelKit_basis (t : V 4) : (raw (levelKit A t)).A = basis := recode_A _

lemma cd_tractor (ht : 0 < radius t) : ContDiffAt ℝ k (tractor A) t :=
  (cd_depth ht).prodMk ((contDiffAt_const.matrix_mulVec
    (A.cd_dD.contDiffAt.comp t (cd_angle ht))).prodMk contDiffAt_const)

lemma cd_levelKit [StateAPI] (ht : 0 < radius t) :
    ContDiffAt ℝ k (levelKit A) t :=
  (cd_write (u := level A t) (by rw [level_cof]; exact timeFrame_one)).comp t
    ((cd_tractor A ht).prodMk contDiffAt_const)

open Sweep.Gauge CEFE.Gauge

lemma slots [ManufacturingAPI] :
    ∃ f : Manufacturing → Raw,
      (∀ b : Manufacturing, Sliced b.1.1.1 → ContDiffAt ℝ ∞ f b) ∧
      (∀ (g : Rep) (Ω : V 4 → ℝ) (d : V 4 → T4 4) (x : V 4),
        ContDiffAt ℝ 2 g x → ContDiffAt ℝ 2 Ω x → Sliced (g x) →
        f (jetTwo g x, jetTwo Ω x, 0, d x) = makeVac ⟨g, Ω, d⟩ x) ∧
      (∀ t : V 4, 0 < radius t →
        f (A.edgeTwo (fun _ => eta 4) t, A.edgeTwo depth t, 0, 0) = level A t) := by
  obtain ⟨f, hf, he⟩ := make_slots
  refine ⟨f, fun b h => (hf b h).1,
    fun g Ω d x hg ho hs => (he ⟨g, Ω, d⟩ 0 x hg ho hs).symm, ?_⟩
  intro t ht
  let w := normal A t
  let Ω := fun q => depth t + bil (eta 4) q w
  have b (q) : bil (eta 4) q w = A.dD (angle t) ⬝ᵥ q := by
    unfold w normal
    rw [bil, mulVec_mulVec, eta_mul_eta, one_mulVec, dotProduct_comm]
  have h : depth ∘ A.line t =ᶠ[𝓝 0] Ω := by
    filter_upwards [A.line_tags ht] with q h
    unfold Ω
    rw [b]; exact h.2
  have cd : ContDiffAt ℝ 2 Ω 0 := by
    simp only [Ω, b]
    exact contDiffAt_const.add (contDiffAt_const.dotProduct contDiffAt_id)
  rw [A.two_line ht contDiffAt_const (g := fun _ => eta 4) (f := fun _ => eta 4) .rfl,
    A.two_line ht (cd_depth ht) h]
  refine (he ⟨fun _ => eta 4, Ω, 0⟩ 0 0 contDiffAt_const cd (sliced_eta 4)).symm.trans
    ((flatMakeVac (depth t) w 0).trans ?_)
  beta_reduce
  rw [b, dotProduct_zero, add_zero]
  rfl

end Lift

/-! ## Estimates in tags -/

open Sweep.Gauge
variable [Request] [Design] [Scene]
variable {L : Plan} {t : Hy (V 4)} {t₀ : V 4} {k j : ℕ}

namespace Jump
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : Hy (V 4 → E)} {m₀ : V 4 → E} {fast : Bool}

lemma cast_congr (h : Jump fast k (L.inc.atTag f) (L.inc.atTag g) m₀ t t₀)
    (ht : Home L t t₀) {f' g' : Hy (V 4 → E)}
    (hf : Ev (f =ᶠ[𝓝 (L.inc.cast t)] f'))
    (hg : Ev (g =ᶠ[𝓝 (L.inc.cast t)] g')) :
    Jump fast k (L.inc.atTag f') (L.inc.atTag g') m₀ t t₀ :=
  h.congr ((hf.and ht.site).mono (fun h => h.1.comp_tendsto h.2.continuous))
    ((hg.and ht.site).mono (fun h => h.1.comp_tendsto h.2.continuous)) .rfl

variable [Sparse]

lemma one (h : Jump fast k (L.inc.atTag f) (L.inc.atTag g) m₀ t t₀)
    (ht : Home L t t₀) (hj : j+1 ≤ k) :
    Jump fast j (L.inc.atTag (jetOne f)) (L.inc.atTag (jetOne g))
      (L.first.edgeOne m₀) t t₀ :=
  (h.of_le (by omega)).prodMk (h.gradient ht hj)

end Jump

omit [Request] [Design] [Scene] in
lemma sliced_near {G : Hy Rep} {x : Hy (V 4)} {Ω : Hy (V 4 → ℝ)}
    {κ : Hy ℝ} {k : ℕ∞ω} (hg : Ev (Sound Ω κ k G x))
    (h : Near (𝓝 (eta 4)) (G x)) :
    Ev (∀ᶠ y in 𝓝 x, Sliced (G y)) := by
  filter_upwards [hg, h.ev (sliced_eta 4).eventually_symm.eventually_nhds] with i hg h
  filter_upwards [hg.lorentz, hg.cd.continuousAt.eventually h] with y hg h using h hg.isSymm

namespace Lift

/-- Input for the canonical lift. Used also at depth 0. -/
structure Feed (b : Boost) (k : ℕ∞ω) (G : Rep) (d : V 4 → T4 4) (x : V 4) : Prop where
  sound : Sound b.Ω b.κ (k+2) G x
  sliced : ∀ᶠ y in 𝓝 x, Sliced (G y)
  divides : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k d y ∧ (0 < b.Ω y → d y = b.divided G y)

section
variable {b : Boost} {k : ℕ∞ω} {G : Rep} {d : V 4 → T4 4} {t : V 4}

omit [Request] [Design] [Scene]

lemma feed_divided (ht : b.Site t) (hp : 0 < depth t)
    (hg : b.Exact (k+2) G t) (hs : ∀ᶠ y in 𝓝 (b.cast t), Sliced (G y)) :
    Feed b k G (b.divided G) (b.cast t) where
  sound := hg
  sliced := hs
  divides := by
    apply ht.cast_iff.mpr
    filter_upwards [ht.eventually, ht.continuous.eventually (ht.omega_pos hp),
      ht.continuous.eventually (Sound.eventually hg)] with s hs hp hg
    exact ⟨(hs.cd_omega.inv hp.ne').smul (hg.metric.weyl_contDiffAt le_rfl), fun _ => rfl⟩

/-- Through-wall smoothness and exactness on the positive side. -/
structure Key (b : Boost) (k : ℕ∞ω) (G : Rep) (f : V 4 → Kit) (x : V 4) : Prop where
  regular : RegNear k f x
  scale : scale ∘ f =ᶠ[𝓝 x] b.Ω
  realizes : ∀ᶠ y in 𝓝 x, 0 < b.Ω y → Realizes b G f y

lemma Feed.key [StateAPI] [BridgeAPI] [ConformalAPI] [DecodeAPI] (hk : 2 ≤ k)
    (h : Feed b k G d (b.cast t)) (ht : b.Site t) :
    Key b k G (makeKit b.Ω G d) (b.cast t) where
  regular := by
    apply ht.cast_iff.mpr
    filter_upwards [ht.eventually, ht.continuous.eventually (h.sound.regular.and
      (h.sliced.eventually_nhds.and h.divides))] with _ hs ⟨hg, hs', hd⟩
    exact cd_makeKit hg hs.cd_omega hd.1 hs'
  scale := Eventually.of_forall (scale_makeKit _ _ _)
  realizes := by
    apply ht.cast_iff.mpr
    filter_upwards [ht.eventually, ht.continuous.eventually (h.sound.eventually.and
      (h.sliced.eventually_nhds.and h.divides.eventually_nhds))] with _ hs ⟨hg, hs', hd⟩ hp
    refine realizes_makeKit (hg.of_le (add_le_add_left hk 2)) hs' hs.cd_omega hp
      (hd.self_of_nhds.1.of_le hk) ?_
    filter_upwards [hd, (hs.cd_omega (n := 0)).continuousAt.eventually (lt_mem_nhds hp)]
      with y hd hp using hd.2 hp

end

abbrev Trace (L : Plan) (k : ℕ) (f : Hy (V 4 → Kit)) (t : Hy (V 4)) (t₀ : V 4) :=
  NearJet k (L.inc.atTag f) (levelKit L.first) t t₀

abbrev Together (L : Plan) (k : ℕ) (f g : Hy (V 4 → Kit)) (t : Hy (V 4)) (t₀ : V 4) :=
  Jump false k (L.inc.atTag f) (L.inc.atTag g) (levelKit L.first) t t₀

section
variable [ManufacturingAPI] [StateAPI] [Sparse]

lemma together {l m : ℕ∞ω} {A B : Hy Rep} {d e : Hy (V 4 → T4 4)}
    (ht : Home L t t₀) (hg : MetricJump L false (k+2) A B t t₀)
    (hd : Jump false k (L.inc.atTag d) (L.inc.atTag e) (fun _ => 0) t t₀)
    (ha : Ev (Feed L.inc l A d (L.inc.cast t)))
    (hb : Ev (Feed L.inc m B e (L.inc.cast t))) :
    Together L k (makeKit L.inc.Ω A d) (makeKit L.inc.Ω B e) t t₀ := by
  obtain ⟨f, hf, he, hz⟩ := slots L.first
  have hj := (((hg.one ht le_rfl).one ht le_rfl).prodMk
    (((Home.jump_omega (k := k+2) ht |>.one ht le_rfl).one ht le_rfl).prodMk
      ((Jump.fixed (0 : Mat 4 4) ht.near).prodMk hd))).post
      (q := f) (by apply ContDiffAt.of_le (n := ∞); apply hf; exact sliced_eta 4
                   exact (add_le_add_left (le_infOrder k) 1).trans (by decide))
  have conv {l : ℕ∞ω} {A : Hy Rep} {d : Hy (V 4 → T4 4)}
      (h : Ev (Feed L.inc l A d (L.inc.cast t))) :
      Ev ((fun y => f (jetTwo A (L.inc.cast y), jetTwo L.inc.Ω (L.inc.cast y), 0, d (L.inc.cast y)))
        =ᶠ[𝓝 t] L.inc.atTag (makeVac ⟨A, L.inc.Ω, d⟩)) := by
    filter_upwards [h, ht.site] with i h ht
    filter_upwards [ht.eventually, ht.continuous.eventually (h.sound.regular.and h.sliced)]
      with s hs ⟨hg, hs'⟩
    exact he _ _ _ _ (hg.of_le (by simp)) hs.cd_omega hs'
  have ji := hj.congr (conv ha) (conv hb) (m' := level L.first)
    (by filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds ht.radius_pos)]
        with y hy using hz y hy)
  exact ji.post (cd_write (by rw [level_cof]; exact timeFrame_one))

variable [BridgeAPI] [DecodeAPI] [ConformalAPI]
variable {l : ℕ} {B A : Hy Rep} {e : Hy (V 4 → T4 4)}

lemma background (ho : L.Ok l) (hb : L.IncRef B) (he : L.Divides B e)
    (ht : IncidentTag t t₀) :
    Ev (Key L.inc ∞ B (makeKit L.inc.Ω B e) (L.inc.cast t)) ∧
    Trace L k (makeKit L.inc.Ω B e) t t₀ := by
  have h := ht.home ho
  have hg : MetricJump L false (k+2) B B t t₀ :=
    hb.metric.metricJump ht (by simp only [sub_self]; exact JetAt.zero)
  have hf : Ev (Feed L.inc ∞ B e (L.inc.cast t)) := by
    have hs := hb.sound _ _ ht
    filter_upwards [hs, he.divides _ _ ht, sliced_near hs hg.left.near]
      with i h d s using ⟨h, s, d⟩
  refine ⟨?_, (together h hg ?_ hf hf).left⟩
  · filter_upwards [hf, h.site] with i f h using f.key (by decide) h
  · exact .refl (near_of_diff (.fixed ht.near)
      (by simpa only [sub_zero] using he.jets _ _ ht k) tiny_r0)

omit [Request] [Design] [Scene] [ManufacturingAPI] [StateAPI] [Sparse]
  [BridgeAPI] [DecodeAPI] [ConformalAPI] in
def positive (b : Boost) (G : Rep) := makeKit b.Ω G (b.divided G)

lemma ledge {s : Bool} (ho : L.Ok l) (hb : L.IncRef B)
    (ht : IncidentTag t t₀) (hp : Ev (0 < depth t))
    (hs : L.Tracks s j B A t) (hk : 2 ≤ k) (hj : k+2 ≤ j) :
    Ev (Key L.inc (grade s k) A (positive L.inc A) (L.inc.cast t)) ∧
    Together L k (positive L.inc A) (positive L.inc B) t t₀ := by
  have h := ht.home ho
  have hg := hb.metric.metricJump (fast := false) ht hs.metric
  have hf : Ev (Feed L.inc (grade s k) A (L.inc.divided A) (L.inc.cast t)) := by
    filter_upwards [h.site, hp, hs.sound, sliced_near hs.sound hg.left.near] with i h p g sl
    refine feed_divided h p (Sound.of_le g ?_) sl
    refine le_trans ?_ (grade_mono s hj)
    cases s <;> simp [grade]
  have hf' : Ev (Feed L.inc ∞ B (L.inc.divided B) (L.inc.cast t)) := by
    have b := hb.sound _ _ ht
    filter_upwards [h.site, hp, b, sliced_near b hg.right.near] with i h p g sl
      using feed_divided h p g sl
  refine ⟨?_, together h (hg.of_le hj)
    ((hs.jump_divided hb ho ht hp).of_le (by omega)) hf hf'⟩
  filter_upwards [h.site, hf] with i h f using f.key (by exact le_grade _ hk) h

end

lemma background_positive [BridgeAPI] [Sparse] {l : ℕ} {B : Hy Rep} {e : Hy (V 4 → T4 4)}
    (ho : L.Ok l) (he : L.Divides B e) (ht : IncidentTag t t₀) (hp : Ev (0 < depth t))
    : Ev (makeKit L.inc.Ω B e =ᶠ[𝓝 (L.inc.cast t)] positive L.inc B) :=
  (he.eq ho ht hp).mono (fun h => makeKit_congr .rfl h)

omit [Request] [Design] [Scene] in
lemma positive_congr [BridgeAPI] {b : Boost} {A B : Rep} {x : V 4}
    (h : A =ᶠ[𝓝 x] B) :
    positive b A =ᶠ[𝓝 x] positive b B :=
  makeKit_congr h (h.eventually_nhds.mono fun y e =>
    congrArg (fun z => (b.Ω y)⁻¹ • z) (Coord.weyl_congr e))

variable {f g : Hy (V 4 → Kit)}

lemma Trace.eye (h : Trace L k f t t₀) : Near (𝓝 1) (cof (f (L.inc.cast t))) := by
  rw [← levelKit_cof L.first t₀]
  exact (h.post cd_cof.contDiffAt).near

lemma Together.error [Sparse] (h : Together L k f g t t₀) (ht : Home L t t₀)
    (hj : j+1 ≤ k) :
    JetAt P j eps (L.inc.atTag fun x => error f x - error g x) t := by
  have ha := Jump.one (f := time f) (g := time g) (h.post contDiffAt_fst) ht hj
  have hu := Jump.one (f := state f) (g := state g) (h.post contDiffAt_snd) ht hj
  refine (((Jump.fixed (1:ℝ) ht.near).prodMk (ha.prodMk hu)).post (q := op) (cd_op ?_)).diff
  change (cof (levelKit L.first t₀)).det ≠ 0
  rw [levelKit_cof, Matrix.det_one]
  exact one_ne_zero

def levelError (L : Plan) (t : V 4) :=
  op (1, L.first.edgeOne (time (levelKit L.first)) t, L.first.edgeOne (state (levelKit L.first)) t)

lemma Trace.error_near (h : Trace L k f t t₀) (ht : Home L t t₀) (hj : j+1 ≤ k) :
    NearJet j (L.inc.atTag (error f)) (levelError L) t t₀ := by
  have ha := ht.near_one (f := time f) (h.post contDiffAt_fst) hj
  have hu := ht.near_one (f := state f) (h.post contDiffAt_snd) hj
  refine ((NearJet.fixed (c := (1:ℝ)) ht.near).prodMk (ha.prodMk hu)).post (g := op) (cd_op ?_)
  change (cof (levelKit L.first t₀)).det ≠ 0
  rw [levelKit_cof, Matrix.det_one]
  exact one_ne_zero

end Lift

/-! ## Extension of the reference kit

For the PDE step we need to use a reference defined on a fixed
collar on the negative side of X=0, smooth and still with the
same limit. We don't need geometric equations there.
-/

namespace Rise
open Lift

/-- Insert a new depth at fixed U and angle. -/
def resetX (x : V 4 × ℝ) := label (x.1 0) x.2 (angle x.1)

omit [Request] [Design] [Scene] in
lemma cd_resetX {x : V 4 × ℝ} {k : ℕ∞ω} (h : 0 < radius x.1) :
    ContDiffAt ℝ k resetX x := by
  unfold resetX
  exact ((contDiffAt_pi.mp contDiffAt_fst) _).tx ((contDiffAt_const.add contDiffAt_snd).smul
    ((cd_angle h).comp x contDiffAt_fst))

def half : ExtCollar ((univ : Set (V 4)) ×ˢ Ici (0 : ℝ)) where
  dep := Prod.snd
  step x := (x.1.1, x.2)
  uniq := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)
  mem := by simp
  cont := continuous_snd
  cd_dep _ := contDiffAt_snd
  cd_step _ _ := contDiffAt_fst.fst.prodMk contDiffAt_snd
  step_id _ := rfl
  dep_step _ _ := rfl

section
omit [Request] [Design] [Scene]

def stamp (x : ℝ × Kit) : Kit :=
  let f := x.2
  (f.1, (((x.1, f.2.1.1.2), f.2.1.2), f.2.2))

lemma cd_stamp {k : ℕ∞ω} : ContDiff ℝ k stamp := by poly_fam

lemma stamp_scale {s : Kit} {x : ℝ} (h : scale s = x) : stamp (x, s) = s :=
  h ▸ (show stamp (scale s, s) = s from rfl)

def defectTag (b : Boost) (f : V 4 → Kit) :=
  (b.atTag f - levelKit b.rig) ∘ resetX

def extendTag (b : Boost) (f : V 4 → Kit) (t : V 4) :=
  stamp (depth t, half.extend (defectTag b f) (t, depth t) + levelKit b.rig t)

/-- Through-wall extension in PEC. -/
def extend (b : Boost) (f : V 4 → Kit) := extendTag b f ∘ b.tag

variable {b : Boost} {t : V 4} {f : V 4 → Kit}

lemma extend_tag (h : b.Site t) : b.atTag (extend b f) =ᶠ[𝓝 t] extendTag b f :=
  h.eventually.mono fun _ hs => congrArg (extendTag b f) hs.source.tag_cast

lemma extend_scale (h : b.Site t) :
    scale ∘ extend b f =ᶠ[𝓝 (b.cast t)] b.Ω := by
  apply h.cast_iff.mpr
  filter_upwards [extend_tag (f := f) h, h.omega_germ] with _ e p
  exact (congrArg scale e).trans p.symm

lemma extend_eq (h : b.Site t)
    (hf : scale ∘ f =ᶠ[𝓝 (b.cast t)] b.Ω) :
    ∀ᶠ x in 𝓝 (b.cast t), 0 ≤ b.Ω x → extend b f x = f x := by
  apply h.cast_iff.mpr
  filter_upwards [extend_tag (f := f) h, h.eventually, h.continuous.eventually hf]
    with s e hs hf hp
  refine e.trans ?_
  rw [extendTag, half.extend_eq ⟨mem_univ _, hs.omega ▸ hp⟩, defectTag, Function.comp_apply,
    resetX, label_depth, Pi.sub_apply, sub_add_cancel]
  exact stamp_scale (hf.trans hs.omega)

lemma extend_positive (h : b.Site t) (hp : 0 < depth t)
    (hf : scale ∘ f =ᶠ[𝓝 (b.cast t)] b.Ω) :
    extend b f =ᶠ[𝓝 (b.cast t)] f := by
  filter_upwards [extend_eq h hf, h.omega_pos hp] with x e h using e h.le

lemma smooth_depth (ht : 0 < radius t) : SmoothNear depth t :=
  (continuous_radius.continuousAt.eventually (lt_mem_nhds ht)).mono fun _ => cd_depth

lemma smooth_levelKit [StateAPI] (A : Rig) (ht : 0 < radius t) :
    SmoothNear (levelKit A) t :=
  (continuous_radius.continuousAt.eventually (lt_mem_nhds ht)).mono fun _ => cd_levelKit A

lemma smooth_extend [StateAPI] (h : b.Site t)
    (he : SmoothNear (half.extend (defectTag b f)) (t, depth t)) :
    SmoothNear (extend b f) (b.cast t) := by
  have hm : SmoothNear (extendTag b f) t :=
    SmoothNear.comp (g := stamp) (Eventually.of_forall fun _ => cd_stamp.contDiffAt)
      ((smooth_depth h.source.pos).prodMk ((he.comp (f := fun y => (y, depth y))
        (SmoothNear.prodMk (f := id) (Eventually.of_forall fun _ => contDiffAt_id)
          (smooth_depth h.source.pos))).add (smooth_levelKit _ h.source.pos)))
  exact SmoothNear.comp (f := b.tag) (g := extendTag b f)
    ((show b.tag (b.cast t) = t from h.source.tag_cast).symm ▸ hm)
    (h.source.target.eventually.mono fun _ hx => b.rig.cd_tag hx.pos)

lemma key_extend {G : Rep} (h : b.Site t) (he : SmoothNear (extend b f) (b.cast t))
    (hf : 0 ≤ depth t → Key b ∞ G f (b.cast t)) :
    Key b ∞ G (extend b f) (b.cast t) := by
  refine ⟨he, extend_scale h, ?_⟩
  rcases lt_or_ge (depth t) 0 with ht | ht
  · rw [← h.omega] at ht
    filter_upwards [(h.cd_omega (n := 0)).continuousAt.eventually (gt_mem_nhds ht)]
      with x h hp using False.elim (lt_asymm h hp)
  · apply h.cast_iff.mpr
    filter_upwards [h.eventually, h.continuous.eventually (hf ht).realizes,
      h.continuous.eventually (hf ht).scale.eventually_nhds] with s hs hr hsc hp
    exact (hr hp).congr (extend_positive hs (hs.omega ▸ hp) hsc)

end

/-- Regime on which the incident guide is available. -/
structure Zone (L : Plan) (t : Hy (V 4)) (t₀ : V 4) : Prop
    extends L.first.Here √eps t t₀ where
  bound : depth t₀ < 0.506

lemma Zone.home (h : Zone L t t₀) : Home L t t₀ := h.toHere

lemma Zone.inc (h : Zone L t t₀) (hd : Ev (0 ≤ depth t)) :
    IncidentTag t t₀ :=
  ⟨⟨h.near, hd⟩, h.near.ev (continuous_depth.continuousAt.eventually (ge_mem_nhds h.bound))⟩

structure Guide (L : Plan) (B : Hy Rep) (g : Hy (V 4 → Kit)) : Prop where
  key {t : Hy (V 4)} {t₀} (h : Zone L t t₀) :
    Ev (Key L.inc ∞ B g (L.inc.cast t))
  trace {t : Hy (V 4)} {t₀} (h : Zone L t t₀) (k : ℕ) : Trace L k g t t₀
  positive {t : Hy (V 4)} {t₀} (h : Zone L t t₀) (hp : Ev (0 < depth t)) :
    Ev (g =ᶠ[𝓝 (L.inc.cast t)] positive L.inc B)

section
open Ultra.NearJet.Extensions

variable [Sparse] [BridgeAPI] [ManufacturingAPI] [DecodeAPI] [StateAPI] [ConformalAPI]
variable {l : ℕ} {B : Hy Rep} {e : Hy (V 4 → T4 4)}

lemma touch (ho : L.Ok l) (hb : L.IncRef B) (he : L.Divides B e)
    (h : Zone L t t₀) {a : V 4 × ℝ} (ha : a ∈ half.touch (t₀, depth t₀))
    {y : Hy (V 4 × ℝ)} (hy : Near (𝓝[univ ×ˢ Ici 0] a) y) :
    Ev (SmoothNear (defectTag L.inc (makeKit L.inc.Ω B e)) y) ∧
    NearJet k (defectTag L.inc (makeKit L.inc.Ω B e)) 0 y a := by
  rw [half.touch_collar (by exact h.bound.trans (by norm_num))] at ha
  obtain ⟨s, hs, rfl⟩ := ha
  change s ∈ Seeley.touch (depth t₀) at hs
  have hs0 := Seeley.nonneg_of_mem hs
  have hs1 : s < 0.506 := by
    rcases lt_or_ge (depth t₀) 0 with hd | hd
    · exact (Seeley.touch_bounds hd hs).2.1.trans_lt (by norm_num)
    · rw [Seeley.touch_nonneg hd, mem_singleton_iff] at hs
      exact hs.symm ▸ h.bound
  have hn : Near (𝓝 (t₀, s)) y := hy.mono_right nhdsWithin_le_nhds
  have hr := (cd_resetX (k := k) (x := (t₀, s)) h.radius_pos).nearJet hn
  have hp : Ev (0 < radius y.1) := hn.ev
    ((continuous_radius.comp continuous_fst).continuousAt.eventually (lt_mem_nhds h.radius_pos))
  have hi : IncidentTag (resetX y) (resetX (t₀, s)) := by
    refine ⟨⟨hr.near, ?_⟩, hr.near.ev (continuous_depth.continuousAt.eventually (ge_mem_nhds ?_))⟩
    · filter_upwards [hp, hy.ev self_mem_nhdsWithin] with i hp hm
      have hh : 0 ≤ y.2 := hm.2
      rw [resetX, depth_label (by linarith) (rad_angle hp)]
      exact hh
    · exact (depth_label (by linarith) (rad_angle h.radius_pos)).trans_lt hs1
  obtain ⟨hk, ht⟩ := background (k := k) ho hb he hi
  have hz := hi.home ho
  constructor
  · filter_upwards [hk, hp, hz.site] with i hk hp hs
    have g : SmoothNear (L.inc.atTag (makeKit L.inc.Ω B e)) (resetX y) :=
      SmoothNear.comp (f := L.inc.cast) hk.regular
        (hs.eventually.mono fun _ h => h.cd_cast)
    exact SmoothNear.comp (f := resetX)
      (g.sub (smooth_levelKit _ hs.source.pos))
      (((continuous_radius.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hp)).mono
        fun _ => cd_resetX)
  · exact (hr.andThen (ht.sub ((cd_levelKit _ hi.pos₀).nearJet hr.near))).congr
      (.of_forall .rfl) (Eventually.of_forall fun _ => sub_self _)

lemma guide [Seeley.Theory] (ho : L.Ok l) (hb : L.IncRef B) :
    ∃ g : Hy (V 4 → Kit), Guide L B g := by
  obtain ⟨e, he⟩ := hb.divisor
  let f : Hy (V 4 → Kit) := makeKit L.inc.Ω B e
  refine ⟨extend L.inc f, ?_, ?_, ?_⟩
  · intro t t₀ h
    have hn := ((NearJet.id (n := 0) h.near).prodMk ((cd_depth h.radius_pos).nearJet h.near)).near
    have hs : Ev (SmoothNear (half.extend (defectTag L.inc f)) (t, depth t)) := by
      refine half.smooth_hy_extend fun y hy => ?_
      obtain ⟨a, ha, hn⟩ := half.near_touch hn hy
      exact (touch (k := 0) ho hb he h ha hn).1
    have hp : Ev (0 ≤ depth t → Key L.inc ∞ B f (L.inc.cast t)) :=
      ev_imp.mpr fun hd => (background (k := 0) ho hb he (h.inc hd)).1
    filter_upwards [h.home.site, hs, hp] with i ht hs hp
      using key_extend ht (smooth_extend ht hs) hp
  · intro t t₀ h k
    have hd := (cd_depth (k := k) h.radius_pos).nearJet h.near
    have hn := (NearJet.id h.near).prodMk hd
    have hj : NearJet k (half.extend (defectTag L.inc f)) 0 (t, depth t) (t₀, depth t₀) := by
      rw [← half.extend_zero]
      exact half.nearJet_extend hn.near (fun _ ha _ hy => (touch ho hb he h ha hy).2)
    refine ((hd.prodMk ((hn.andThen hj).add ((cd_levelKit L.first h.radius_pos).nearJet h.near))).post
      cd_stamp.contDiffAt).congr (h.home.site.mono (fun h => (extend_tag h).symm)) ?_
    refine Eventually.of_forall fun y => ?_
    beta_reduce
    rw [Pi.zero_apply, zero_add]
    exact stamp_scale rfl
  · intro t t₀ h hp
    have hi := h.inc (hp.mono (fun h => h.le))
    filter_upwards [h.home.site, hp, background_positive ho he hi hp] with i h hp hq
    exact (extend_positive h hp (Eventually.of_forall (scale_makeKit _ _ _))).trans hq

end

end Rise

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

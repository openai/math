module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Booth.Fly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Seeds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.CurvatureFn

/-!
# Jacobi columns

First, deterministic geometry. We work on a thickened window.
Pull the approximate Jacobi field to the yard gauge; it's still
approximately Jacobi. Near the wall this uses an exact pullback
relation; away from the wall, compare Ricci as a function of jets.
Here we establish exact equations; estimates next.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Clout

set_option autoImplicit false

@[expose] public section
noncomputable section

open Geo.Extensions SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set
open _root_.Filter hiding map₂
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open Recipe Reflection Years Ultra WGeo
set_option linter.unusedSectionVars false
open scoped Real
open scoped FastInstances.Euclidean ComplexConjugate
open ADS.Wave CEFE.Wave Wave.WStable Booth
attribute [local instance] stage

abbrev J2 := Skin.J2
open Skin (jet)
open scoped Skin

variable {x : V 4} {f v : Rep} {r : ℝ → Rep}

section Exterior
open Coord.CurvatureFn hiding J2

def lowerD (j : J2) : Coord.CurvatureFn.J2 4 :=
  (j.1, fun i => j.2.1 (Pi.single i 1),
    fun i k => j.2.2 (Pi.single i 1) (Pi.single k 1))

def ric (j : J2) := ricci (lowerD j) + (3:ℝ) • j.1

lemma cd_ric {j : J2} (d : j.1.det ≠ 0) :
    ContDiffAt ℝ ∞ ric j :=
  ((cd_ricci d).comp j (show ContDiffAt ℝ ∞ lowerD j from
    contDiffAt_fst.prodMk ((contDiffAt_pi.mpr fun _ =>
      contDiffAt_snd.fst.clm_apply contDiffAt_const).prodMk
        (contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
          (contDiffAt_snd.snd.clm_apply contDiffAt_const).clm_apply contDiffAt_const)))).add
    ((contDiffAt_const (c := (3:ℝ))).smul (contDiffAt_fst (p := j)))

lemma lower_eq (h : ContDiffAt ℝ 2 f x) : lowerD (jet f x) = j2 f x := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i j
  let u : V 4 := Pi.single j (1:ℝ)
  let L : Skin.Grad →L[ℝ] MM := ContinuousLinearMap.apply ℝ _ u
  have q := ((h.fderiv_right (show 1+1 ≤ (2:ℕ∞ω) by decide)).differentiableAt
    (by decide)).hasFDerivAt
  exact (DFunLike.congr_fun (L.hasFDerivAt.comp x q).fderiv.symm (Pi.single i 1))

abbrev z := disc.z
def invZ (x : V 4) := (z x ^ 2)⁻¹
abbrev body := disc.physical
def speak (f v : Rep) (t : ℝ) (x : V 4) :=
  invZ x • ric (jet (body f) x + t • jet (body v) x)

lemma body_add (t : ℝ) : body (f + t • v) = body f + t • body v :=
  funext fun x => by simp [body, Skin.physical, smul_add, smul_comm _ t]

lemma body_det (d : (f x).det ≠ 0) (a : z x ≠ 0) : (body f x).det ≠ 0 := by
  rw [body, Skin.physical, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ a))) d

lemma speak_euler (hf : ContDiffAt ℝ 2 (body f) x) (hv : ContDiffAt ℝ 2 (body v) x)
    (a : z x ≠ 0) {t : ℝ} (d : (body (f + t • v) x).det ≠ 0) :
    disc.Euler (f + t • v) (speak f v t) x := by
  have cv : ContDiffAt ℝ 2 (t • body v) x := contDiffAt_const.smul hv
  have c : ContDiffAt ℝ 2 (body (f + t • v)) x := by rw [body_add]; exact hf.add cv
  rw [Skin.Euler, speak, invZ, smul_inv_smul₀ (pow_ne_zero _ a),
    ← Skin.jet_smul, ← Skin.jet_add hf cv, ← body_add, ric, lower_eq c, ricci_j2 c d]
  rfl

def slopeOp (j : J2) := fderiv ℝ ric j

lemma sense {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (a : ℝ) (p q : E)
    (h : ContDiffAt ℝ ∞ g p) :
    deriv (fun t : ℝ => a • g (p+t • q)) 0 = a • fderiv ℝ g p q := by
  have k : HasDerivAt (fun t : ℝ => p+t • q) q 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const q).const_add p
  exact (((h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 k
    (by simp)).const_smul _).deriv

lemma speak_deriv (d : (body f x).det ≠ 0) :
    delta (speak f v) x =
      invZ x • slopeOp (jet (body f) x) (jet (body v) x) := by
  exact sense _ _ _ (cd_ric d)

end Exterior

lemma cd_invZ (a : z x ≠ 0) : ContDiffAt ℝ ∞ invZ x :=
  (disc.contDiff_z.contDiffAt.pow _).inv (pow_ne_zero _ a)

lemma cd_body (a : z x ≠ 0) (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (body f) x :=
  (cd_invZ a).smul h

structure Says (f v : Rep) (r : ℝ → Rep) (x : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ (Function.uncurry r) (0, x)
  law : ∀ᶠ q : ℝ × V 4 in 𝓝 (0, x), 0 < z q.2 → disc.Euler (f + q.1 • v) (r q.1) q.2

lemma cd_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : V 4 → ℝ}
    {u w : V 4 → E} {g : E → MM} (ha : ContDiffAt ℝ ∞ a x) (h : ContDiffAt ℝ ∞ u x)
    (k : ContDiffAt ℝ ∞ w x) (hg : ContDiffAt ℝ ∞ g (u x)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × V 4 => a q.2 • g (u q.2 + q.1 • w q.2)) (0, x) :=
  Skin.cdLine (p := fun p => a p.1 • g p.2) contDiffAt_snd
    (contDiffAt_snd.then_geo h) (contDiffAt_snd.then_geo k) contDiffAt_fst rfl
    (((contDiffAt_fst (p := (x, u x))).then_geo ha).smul
      ((contDiffAt_snd (p := (x, u x))).then_geo hg))

lemma speak_says (a : z x ≠ 0) (d : (f x).det ≠ 0)
    (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x) :
    Says f v (speak f v) x := by
  have u := cd_body a hf
  have w := cd_body a hv
  have k := body_det d a
  constructor
  · exact cd_line (cd_invZ a) (Skin.cd_jet u) (Skin.cd_jet w) (cd_ric k)
  · have b : ContinuousAt (fun q : ℝ × V 4 => body (f + q.1 • v) q.2) (0, x) := by
      simp only [body_add]
      exact (Skin.cd_pencil u w 0).continuousAt
    filter_upwards [continuousAt_snd.eventually
      ((u.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)),
      continuousAt_snd.eventually ((w.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)),
      b.matrix_det.eventually_ne (by simpa using k)] with q u w d h
    exact speak_euler u w h.ne' d

lemma Says.delta_eq (a : 0 < z x) (d : (f x).det ≠ 0) (hf : ContDiffAt ℝ ∞ f x)
    (hv : ContDiffAt ℝ ∞ v x) (h : Says f v r x) :
    delta r x = invZ x • slopeOp (jet (body f) x) (jet (body v) x) := by
  rw [← speak_deriv (body_det d a.ne')]
  apply EventuallyEq.deriv_eq
  filter_upwards [(continuousAt_id.prodMk_nhds (continuousAt_const (y := x))).eventually
    (h.law.and (speak_says a.ne' d hf hv).law)] with t b
  exact smul_right_injective _ (pow_ne_zero 2 a.ne') ((b.1 a).symm.trans (b.2 a))

section Gauge
variable [CurvatureAPI]
variable [Request] [Design] [Scene] [Yard] [UIdx]

abbrev push (x) := jacmat Yard.psi x
abbrev wt (x) := Yard.scale x ^ 2
def ship (r : ℝ → Rep) (t) (x) := (wt x)⁻¹ • Coord.pullback Yard.psi (r t) x

lemma pull_lin (A : MM) : IsLinearMap ℝ (fun g => SmoothBranching.pull g A) :=
  ⟨fun _ _ => add_pull .., fun _ _ => smul_pull ..⟩

lemma act_lin : IsLinearMap ℝ Yard.act := by
  constructor
  · intros; funext y; simp only [Yard.act, Pi.add_apply, add_pull, smul_add]
  · intros t f; funext y
    simp only [Yard.act, Pi.smul_apply, smul_pull]
    exact smul_comm _ t _

lemma delta_ship (h : ContDiffAt ℝ ∞ (Function.uncurry r) (0, Yard.psi x)) :
    delta (ship r) x = (wt x)⁻¹ • SmoothBranching.pull (delta r (Yard.psi x)) (push x) := by
  let L := (pull_lin (push x)).mk'.toContinuousLinearMap
  exact ((L.hasFDerivAt.comp_hasDerivAt _
    (((h.comp (f := fun t => (t, Yard.psi x)) 0 (contDiffAt_id.prodMk contDiffAt_const)
      ).differentiableAt (by decide)).hasDerivAt)).const_smul ((wt x)⁻¹)).deriv

variable (G : Yard.Gauge)
include G
lemma wt_pos (y) : 0 < wt y := pow_pos (G.scale_pos y) _
lemma ratio (y) : z y = Yard.scale y * z (Yard.psi y) := G.ratio y
lemma psi_phys (a : 0 ≤ z x) : 0 ≤ z (Yard.psi x) := by
  rwa [ratio G x, mul_nonneg_iff_of_pos_left (G.scale_pos x)] at a
lemma psi_pos (a : 0 < z x) : 0 < z (Yard.psi x) := by
  rwa [ratio G x, mul_pos_iff_of_pos_left (G.scale_pos x)] at a
lemma push_cd : ContDiffAt ℝ ∞ push x := G.smooth.contDiffAt.jacmat le_rfl

lemma wt_cd : ContDiffAt ℝ ∞ wt x := G.smooth_scale.contDiffAt.pow _
lemma cd_act (h : ContDiffAt ℝ ∞ f (Yard.psi x)) :
    ContDiffAt ℝ ∞ (Yard.act f) x :=
  (wt_cd G (x := x)).smul ((G.smooth.contDiffAt.then_geo h).pull (push_cd G))

lemma body_act (f) : body (Yard.act f) = Coord.pullback Yard.psi (body f) := by
  funext y
  change invZ y • (wt y • _) = SmoothBranching.pull (invZ _ • _) _
  have e : invZ y * wt y = invZ (Yard.psi y) := by
    rw [invZ, ratio G y, mul_pow, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (wt_pos G y).ne', mul_one]
    rfl
  rw [smul_smul, e, smul_pull]

lemma ship_pos (d : ((Yard.act f) x).det ≠ 0) (a : 0 < z x)
    (hm : ContDiffAt ℝ 2 f (Yard.psi x))
    (hs : ∀ᶠ y in 𝓝 (Yard.psi x), (f y).IsSymm)
    {t} (law : disc.Euler f (r t) (Yard.psi x)) :
    disc.Euler (Yard.act f) (ship r t) x := by
  rw [Yard.act, SmoothBranching.pull, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, mul_ne_zero_iff,
    mul_ne_zero_iff, mul_ne_zero_iff] at d

  refine law.change (G.smooth.contDiffAt.of_le (by decide)) d.2.2
    (disc.physical_metric ⟨hm, hs, d.2.1.2⟩ (psi_pos G a).ne')
    (Eventually.of_forall (congrFun (body_act G f))) ?_
  change z x ^ 2 • _ = _
  rw [ratio G x, mul_pow, mul_comm, ship, smul_smul, mul_assoc, mul_inv_cancel₀ (wt_pos G x).ne', mul_one]

lemma shipped (w : Writes f v r (Yard.psi x)) (d : (Yard.act f x).det ≠ 0) :
    Says (Yard.act f) (Yard.act v) (ship r) x := by
  let H (q : ℝ × V 4) := (q.1, Yard.psi q.2)
  have s : ContDiffAt ℝ ∞ Prod.snd ((0:ℝ), x) := contDiffAt_snd
  have h : ContDiffAt ℝ ∞ H (0, x) := contDiffAt_fst.prodMk (s.then_geo G.smooth.contDiffAt)
  have P := Skin.cd_pencil (cd_act G w.smooth) (cd_act G w.var.self_of_nhds) 0
  constructor
  · exact (s.then_geo ((wt_cd G).inv (wt_pos G x).ne')).smul
      ((h.then_geo w.resid).pull (s.then_geo (push_cd G)))
  · have b : ContinuousAt (fun q : ℝ × V 4 => Yard.psi q.2) (0, x) :=
      (s.then_geo G.smooth.contDiffAt).continuousAt

    filter_upwards [P.continuousAt.matrix_det.eventually_ne (by simpa using d),
      b.eventually ((w.smooth.of_le (show 2 ≤ (∞:ℕ∞ω) by decide)).eventually (by decide)),
      b.eventually w.var, b.eventually w.symm.eventually_nhds, h.continuousAt.eventually w.euler]
      with q d f v s e a
    rw [← act_lin.map_smul, ← act_lin.map_add] at d ⊢
    refine ship_pos G d a (f.add (contDiffAt_const.smul (v.of_le (by decide)))) ?_ (e (psi_pos G a))
    filter_upwards [s, Skin.positive_eventually (psi_pos G a)] with y s w
    exact (s w.le).1.add ((s w.le).2.smul q.1)
end Gauge

lemma Says.localize {g} (h : Says f v r x) (e : ∀ᶠ y in 𝓝 x, 0 ≤ z y → g y = f y) :
    Says g v r x := by
  refine ⟨h.cd, ?_⟩
  filter_upwards [h.law, continuousAt_snd.eventually e.eventually_nhds] with q a b w
  have t : disc.physical (g + q.1 • v) =ᶠ[𝓝 q.2] disc.physical (f + q.1 • v) := by
    filter_upwards [b, Skin.positive_eventually w] with y e w
    simp only [Skin.physical, Pi.add_apply, e w.le]
  rw [Skin.Euler, Coord.ricci_congr t, t.self_of_nhds]
  exact a w

variable [GeoExterior] [ReflectionAPI] [CovarianceAPI] [PairingAPI] [Atlas] [Theory]
  [Quantitative] [ConformalAPI] [Adapter.RawAPI] [InitialAPI] [CurvatureAPI]

def port (q : V 4 × MM) := fderiv ℝ (disc.sourceAt q.1 q.2) 0

lemma cd_port {g} (n : disc.Near x g) : ContDiffAt ℝ ∞ port (x, g) := by
  apply ContDiffAt.fderiv _ contDiffAt_const (le_refl (∞ : ℕ∞ω))
  exact ((contDiffAt_fst (p := ((x, g), (0:MM)))).fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)).then_geo
    (disc.cd_source (disc_dom _) n 0)

lemma port_eq (g r) : port (foot x, g) r = disc.sourceAt x g r := by
  simp only [port, foot, (disc.stationary (disc_dom x)).2.2.2]
  let L := (disc.source_linear x g).mk'.toContinuousLinearMap
  exact DFunLike.congr_fun (L.hasFDerivAt (x := 0)).fderiv r

/-- Slope of the source term, given both defect jets. -/
def send (f v : Rep) (x) (a b) :=
  fderiv ℝ port (foot x, f x) (0, v x) a + port (foot x, f x) b

lemma sent (h : disc.Pencil f v r x) :
    deriv (fun t : ℝ => disc.sourceAt x (f x + t • v x) (r t x)) 0 =
      send f v x (r 0 x) (delta r x) := by
  have e : HasDerivAt (fun t : ℝ => (foot x, f x + t • v x)) (0, v x) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) (foot x)).prodMk
      (((hasDerivAt_id' _).smul_const (v x)).const_add (f x))

  have c : disc.Near (foot x) (f x) := by rw [foot, (disc.stationary (disc_dom x)).1]; exact h.near
  have a := ((cd_port c).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 e (by simp)
  have b : HasDerivAt (fun t => r t x) (delta r x) 0 :=
    ((h.resid.comp (f := fun t => (t, x)) _ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by decide)).hasDerivAt
  simpa only [send, Function.comp_apply, port_eq, zero_smul, add_zero] using (a.clm_apply b).deriv

lemma Says.base (h : Says f v r x) (a : 0 ≤ z x)
    {r₀} (s : disc.Fits f r₀ x) : r 0 x = r₀ x := by
  have t : ContDiffAt ℝ ∞ (fun y => ((0:ℝ), y)) x := contDiffAt_const.prodMk contDiffAt_id
  refine Skin.extend_at (disc_dom x) a (t.then_geo h.cd).continuousAt s.resid.continuousAt ?_
  filter_upwards [t.continuousAt.eventually h.law, s.euler] with y e k z
  specialize e z
  simp only [zero_smul, add_zero] at e
  exact smul_right_injective _ (pow_ne_zero _ z.ne') (e.symm.trans (k z))

/-! ### Local window setup -/

variable [SecMetric] [Request] [Design] [Scene] [Dial] [Rack] [Puffer] [Yard] [Lumen] [Sparse] [YardOK]
variable [UIdx]
variable {s : ℝ} {i : Cal} {c : ℂ}

def Slot (s : ℝ) (i : Cal) := center s ∧ i.vol ≤ mid/2

abbrev width := d ^ (-2.5 : ℝ)

def Look (s : ℝ) (x : V 4) := |x 0 - s| < 2*width ∧ 0 ≤ z x
def Here (s : ℝ) (x : V 4) := |x 0 - s| ≤ width ∧ 0 ≤ z x

abbrev turned := Yard.act Yard.past
abbrev lab (s i c) := castHue c (loupe.J s i)
abbrev bare (i : Cal) (c) := castHue c (canon i)
abbrev post (s i c) := loupe.jade s i c

def tax (x : V 4) (v : Rep) :=
  if z x < 0.1 then 0
  else invZ x • ((slopeOp (jet (body Yard.g) x) - slopeOp (jet (body turned) x))
    (jet (body v) x))

def record (x : V 4) (v : Rep) (r : ℝ → Rep) :=
  (wt x)⁻¹ • SmoothBranching.pull (delta r (Yard.psi x)) (push x) + tax x v

lemma Slot.flip (h : Slot s i) : Slot s i.flip := ⟨h.1, h.2⟩

lemma window_here (p) (hp : p ∈ window s) : Here s (disc.back p) :=
  ⟨by rw [(disc.chart_half hp.1).time]; exact hp.2, disc.positive_half hp.1⟩

lemma Here.look (l : Here s x) : Look s x := by
  have t : 0 < width := Real.rpow_pos_of_pos d_pos _
  exact ⟨l.1.trans_lt (by linarith), l.2⟩

lemma Here.check (l : Here s x) {y} (a : y ∈ disc.checks x) : Here s y :=
  ⟨by rw [atTime a]; exact l.1, (disc.checks_half (disc_dom x) l.2 a).2.2⟩

lemma Look.localize (l : Look s x) : ∀ᶠ y in 𝓝 x, 0 ≤ z y → Look s y :=
  (((continuous_apply 0).sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds l.1)).mono
    fun _ a b => ⟨a, b⟩

/-- Basic inequalities and gauge. -/
structure Tape : Prop extends Run where
  focuses : loupe.Focuses spool Yard.past
  gauge : Yard.Gauge
  collar (x : V 4) : |x 0| ≤ Yard.reach → 0 ≤ z x → z x ≤ 0.1 →
    Yard.g x = turned x
  active {s : ℝ} : center s → Active s
  early {s : ℝ} {x : V 4} : center s → Look s x → |x 0| ≤ margin
  slack : 2*width + 10 < d ^ (-3 : ℝ)
  close (y) : ‖Yard.psi y - y‖ ≤ 1
  long_step : |hop| < width

namespace Tape
variable (h : Tape)
include h

lemma within (l : Look s x) : Within s x :=
  ⟨by linarith [l.1, h.slack], l.2⟩

lemma belt (l : Look s x) {y} (n : ‖y - x‖ ≤ 1) (w : 0 ≤ z y) : Within s y := by
  have a : |y 0 - x 0| ≤ 1 := (norm_le_pi_norm (y-x) 0).trans n
  exact ⟨(abs_sub_le _ (x 0) _).trans (by linarith [a, l.1, h.slack]), w⟩

lemma lab_range (l : Look s x) : Within s (Yard.psi x) :=
  h.belt l (h.close x) (psi_phys h.gauge l.2)

lemma shift (l : Here s x) : Look s (x + tx hop 0) := by
  refine ⟨?_, by rw [z, disc.z_shift]; exact l.2⟩
  change |x 0 + hop - s| < _
  rw [add_sub_right_comm]
  exact (abs_add_le ..).trans_lt (by linarith [l.1, h.long_step])

lemma sharp (k : Slot s i) (l : Within s x) : loupe.Sharp spool s i x :=
  h.focuses.sharp (h.active k.1) k.2 l

lemma writes (k : Slot s i) (l : Look s x) (c) :
    ∃ r, Writes Yard.past (lab s i c) r (Yard.psi x) := by
  obtain ⟨r, w⟩ := h.focuses.jacobi (h.active k.1) k.2 c
  exact ⟨r, (w _ (h.lab_range l)).1⟩

lemma post_phys (k : Slot s i) (l : Look s x) (c) :
    (post s i c x).IsSymm ∧ (z x = 0 → post s i c x = 0) := by
  obtain ⟨_, w⟩ := h.writes k l c
  refine ⟨((w.symm.self_of_nhds (h.lab_range l).2).2.pull _).smul _, fun a => ?_⟩
  rw [ratio h.gauge] at a
  have e := w.wall ((mul_eq_zero.mp a).resolve_left (h.gauge.scale_pos x).ne')
  change _ • SmoothBranching.pull (lab s i c (Yard.psi x)) _ = _
  rw [e, (pull_lin _).map_zero, smul_zero]

lemma post_near (k : Slot s i) (l : Look s x) (c) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (post s i c) y := by
  obtain ⟨_, w⟩ := h.writes k l c
  exact (h.gauge.smooth.continuous.continuousAt.eventually w.var).mono fun _ => cd_act h.gauge

lemma turned_cd (k : Slot s i) (l : Look s x) :
    ContDiffAt ℝ ∞ turned x := cd_act h.gauge (h.writes k l 0).choose_spec.smooth
end Tape

/-- Also with the nondegeneracy needed for physical pullback. -/
structure Board : Prop extends Tape where
  det {s : ℝ} {i : Cal} {x : V 4} : Slot s i → Look s x → (turned x).det ≠ 0

namespace Board
variable (h : Board)
include h

lemma adjust (k : Slot s i) (l : Look s x)
    (w : Writes Yard.past (lab s i c) r (Yard.psi x)) :
    ∃ r', Says Yard.g (post s i c) r' x ∧
      delta r' x = record x (post s i c) r := by
  have d := h.det k l
  have e : Says turned (post s i c) (ship r) x := shipped h.gauge w d
  have b := delta_ship w.resid
  unfold record tax
  split
  · rename_i a
    refine ⟨_, e.localize ?_, ?_⟩
    · filter_upwards [l.localize,
        disc.cd_z.continuous.continuousAt.eventually (gt_mem_nhds a)] with y l a t
      exact h.collar y (h.ok (margin4 (h.early k.1 (l t)))) t (le_of_lt a)
    rw [b, add_zero]
  · rename_i a
    have z : 0 < z x := by linarith
    have c := (h.post_near k l c).self_of_nhds
    have d' := (h.mild.near x).det (disc_dom _) (h.long.sliced x).isSymm
    refine ⟨_, speak_says z.ne' d' h.long.smooth.contDiffAt c, ?_⟩
    rw [← b, e.delta_eq z d (h.turned_cd k l) c, sub_apply, smul_sub,
      add_sub_cancel, speak_deriv (body_det d' z.ne')]

lemma speaks (k : Slot s i) (l : Look s x)
    (w : Writes Yard.past (lab s i c) r (Yard.psi x)) :
    ∃ r', disc.Pencil Yard.g (post s i c) r' x ∧
      r' 0 x = Yard.resid x ∧ delta r' x = record x (post s i c) r := by
  obtain ⟨r', t, d⟩ := h.adjust k l w
  have f := h.fits (margin4 (h.early k.1 l)) l.2
  refine ⟨r', ⟨disc_dom _, f.smooth, (h.post_near k l c).self_of_nhds, t.cd, f.near,
    ?_, t.law⟩, t.base l.2 f, d⟩
  filter_upwards [l.localize, f.symm] with _ a b z
  exact ⟨b z, (h.post_phys k (a z) c).1⟩

lemma pencil (k : Slot s i) (l : Look s x) (c) :
    ∃ r, disc.Pencil Yard.g (post s i c) r x :=
  (h.speaks k l (h.writes k l c).choose_spec).imp fun _ => And.left

lemma smooth (k : Slot s i) (c) (p) (a : p ∈ window s) :
    ∀ᶠ q in 𝓝 p, CmAt ESU ∞ (column s i c) q := by
  have l := (window_here _ a).look
  rw [← (disc.chart_half a.1).showP, disc.eventually_showP (disc_dom _)]
  filter_upwards [l.localize, h.post_near k l c] with y b d
  rcases le_or_gt 0 (z y) with z|z
  · exact (h.pencil k (b z) c).choose_spec.cmAt_lin
  exact (Skin.pencil_neg (disc_dom _) z h.long.smooth.contDiffAt d (h.mild.near _)).cmAt_lin

lemma linear (k : Slot s i) (p) (a : p ∈ window s) :
    IsLinearMap ℝ (fun c => column s i c p) := by
  rw [← (disc.chart_half a.1).showP]
  exact disc.linear (h.pencil k (window_here _ a).look)
    (act_lin.comp (linear_castHue _))

lemma flip (k : Slot s i) (c) (p) (a : p ∈ window s) :
    column s i.flip c p = column s i (conj c) p := by
  rw [← (disc.chart_half a.1).showP]
  have l := (window_here _ a).look
  refine (h.pencil k.flip l c).choose_spec.lin_eq_half (h.pencil k l _).choose_spec l.2 ?_
  filter_upwards [l.localize] with y b z
  unfold post Loupe.jade Yard.act
  rw [
    cast_conjugateM (h.sharp k (h.lab_range (b z))).conj]

lemma shows (k : Slot s i) (c) (p) (a : p ∈ window s) :
    solderVar (pump p).solder (legPart (column s i c p).a) = framed (post s i c) p := by
  have l := (window_here _ a).look
  have t := disc.chart_half a.1
  rw [framed_eq _ t.off, ← t.showP, (h.mixer_germ (margin2 (h.early k.1 l))).self_of_nhds]
  exact (h.pencil k l c).choose_spec.solderVar_eq l.2
end Board

def path (s i c) (t : ℝ) := disc.rep (Yard.g + t • post s i c)

def receipt (s i c r x) :=
  send Yard.g (post s i c) x (Yard.resid x) (record x (post s i c) r)

lemma Board.receive (h : Board) (k : Slot s i) (l : Look s x)
    (w : Writes Yard.past (lab s i c) r (Yard.psi x)) :
    Variation pump (path s i c) (column s i c) (disc.showP x) (receipt s i c r x) := by
  obtain ⟨r', u, t, d⟩ := h.speaks k l w
  have b := h.mixer_germ (margin2 (h.early k.1 l))
  have a := u.variation l.2 (l.localize.mono fun _ f z => (h.post_phys k (f z.ge) c).2 z)
  rw [sent u, t, d] at a
  exact ⟨a.smooth, a.zero.trans b.symm, a.derives, a.good,
    (a.wall.and (continuousAt_snd.eventually b)).mono fun _ j z => by rw [j.2]; exact j.1 z,
    a.slope⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Clout

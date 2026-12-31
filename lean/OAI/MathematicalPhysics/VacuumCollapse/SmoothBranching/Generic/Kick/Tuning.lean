module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Range
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Privacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.GenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Entrance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Still
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Court
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR.Field
import Mathlib.Combinatorics.Pigeonhole
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI

/-!
# Tuning a finite menu of probes

Cd, Cf. Complete the kicking range via the two-probe slab action theorems.

* From a good passage/course, we have a Hall: a supply of poses with
  privacy and sky and width control to test at a common private event.
  Site and actual metrics agree in the passage, which is strictly inside
  (giving all-order smoothness by Still).
* Tuning (single probe): use the phase gauge freedom in the wave construction
  to specify phase zero, exact sky (and thus frequency) and rate slope
  along the test ray at that event. Specify a test screen, which we slide to
  all probes.
* Concert (menu): many such orders. The slopes are made distinct; pass to
  short window so that differences are resonant exactly when the frequencies
  match, with a Morse phase in the time variable.
  Narrow probes and realize via `GenAPI`. Outside even that short window
  all probes are quiet on our test ray.
* Duet (pair): different directions give compatible poses, a pair signal
  and a strike. This is a verification of the hypotheses of `Act`:
  the trusted window, carrier frequencies, interaction covectors,
  phase behavior, resonance data and exact portrait of the cube.
* Rank: pitch reuse across directions, with sufficiently many pitches to
  find one common quiet resonant answer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Tuning

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open Ultra Bichar Stab Waves EAlg EAlg.Reduced EAlg.Reduced.Interaction
open _root_.Set Function _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

variable [Tracks] [Stadium]

/-- A cap and privacy data. -/
structure Hall where
  u : Arena
  p : Page
  c : Course
  t : ℝ
  U : Set (V 3)
  l : V 3 → Pose

variable (r : Hall)
abbrev Hall.shot := r.u.star r.p
abbrev Hall.s := r.shot.site
abbrev Hall.g := r.shot.I
abbrev Hall.m (v : Choir) := v.metric r.shot.toTake

def Hall.d : Passage := ⟨r.g, r.c.A, r.c.B, r.c.z, r.t⟩
def Hall.times := uIcc r.c.A r.c.B
def Hall.path := ray r.g r.c.A r.c.z
def Hall.x (t) := tx t (r.path t).1
def Hall.state : Act.State := (encode (r.g (r.x r.t)), (r.path r.t).2)
abbrev Hall.atPose (l : Pose) := l.q r.s.shell r.d.event

structure Fine : Prop where
  good : r.u.Good
  has : r.u.Has r.p
  through : Through r.g keyhole r.c.A r.c.z r.c.B
  cap : r.c.Cap r.s r.u.gallery r.t r.U
  between : r.t ∈ uIoo r.c.A r.c.B
  pos : ∀ q ∈ r.U, 0 < r.d.rate q
  husk : ∀ q ∈ r.U, Husk r.u.env r.s r.u.gallery r.c r.t q (r.l q)
  both : ∀ q ∈ r.U, ∀ q' ∈ r.U, dir q ≠ dir q' →
    Pose.Pair r.s.shell (r.l q) (r.l q') ∧
      Pose.SingleHit (Cal.cap true) r.s.shell (r.l q) (r.l q')
  point {t} : t ∈ r.times → r.c.point r.s.i t = r.x t
  eq_metric : r.s.i r.d.event = r.g r.d.event
  gap : r.s.shell.sheet.gap r.d.event < 0
  smooth {t} : t ∈ r.times → ∀ᶠ z in 𝓝 (r.x t),
    ContDiffAt ℝ ∞ r.g z ∧ ∀ (v : Choir), v.OK r.shot.toTake →
      ContDiffAt ℝ ∞ (r.m v) z ∧ ((r.m v) z).IsSymm

namespace Fine

variable {r} (h : Fine r)
include h

lemma mem : r.t ∈ r.times := uIoo_subset_uIcc_self h.between

lemma lives : Lives r.g r.c.A r.c.z r.t := h.through.lives.sub h.mem

lemma sliced : Sliced (r.g r.d.event) := h.lives.finish.1.sliced

lemma test : Test r.state := ⟨good_encode h.sliced, h.lives.finish.2⟩

lemma decode_lab : decode r.state.1 = r.g r.d.event :=
  decode_encode_sliced h.sliced

lemma T_eq : T r.state = tang (r.g r.d.event) r.state.2 := by
  rw [← h.decode_lab]
  exact (tang_scale (Real.exp_pos _)).symm

lemma freq_wav (q) : freq r.state (wav (r.g r.d.event) q) = r.d.rate q := by
  rw [freq, h.T_eq]
  have e : r.d.hit.2 = dir r.state.2 := rfl
  rw [Passage.rate, e, dir, skyRate, tang_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr h.test.ne))]
  rfl

lemma screen (k) : ∃ e, IsScreen (body r.state.1) k e :=
  exists_screen h.test.good.sliced.toLorentz _

lemma x_cd : ContDiffAt ℝ ∞ r.x r.t := by
  refine contDiffAt_id.tx ((h.lives.cd (by simp) (by simp) ?_).comp r.t
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).fst
  intro t ht
  exact (h.smooth (uIcc_subset_uIcc_left h.mem ht)).self_of_nhds.1

lemma deriv_x : HasDerivAt r.x (T r.state) r.t := by
  rw [h.T_eq]
  exact (hasDerivAt_id _).tx h.lives.deriv.fst

end Fine

omit [Tracks] [Stadium] in
/-- Re-gauge a phase through zero to prescribe its second derivative. -/
lemma shift {φ : ℝ → ℝ} {t a} (hc : ContDiffAt ℝ ∞ φ t)
    (hp : φ t = 0) (hd : HasDerivAt φ a t) (ha : a ≠ 0)
    (m b : ℝ) :
    ∃ f, ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ deriv f 0 = m ∧
      HasDerivAt (deriv (f ∘ φ)) b t := by
  let w := deriv (deriv φ) t
  let n := (b - m * w) / a ^ 2
  let f (x : ℝ) := m * x + n / 2 * (x * x)
  have df (x) : HasDerivAt f (m + n * x) x :=
    (((hasDerivAt_id' x).const_mul m).add
      (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (n/2))).congr_deriv (by ring)
  have dw : HasDerivAt (deriv φ) w t :=
    ((hc.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  refine ⟨f, by unfold f; fun_prop, by simp [f], by simp [(df 0).deriv], ?_⟩
  refine HasDerivAt.congr_of_eventuallyEq
    ((((hd.const_mul n).const_add m).mul dw).congr_deriv ?_) ?_
  · rw [hp, hd.deriv]
    unfold n
    field_simp
    ring
  · filter_upwards [(hc.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with x hx
    exact ((df _).comp x (hx.differentiableAt one_ne_zero).hasDerivAt).deriv

def Hall.pose (q) (f) := { r.l q with f }

def Hall.slideFrame (e : Act.FramePair) (l : Pose) := slide r.state (r.atPose l) e
def Hall.reading (w : Window) := deriv (w.phase ∘ r.x)

namespace Fine

variable {r} (h : Fine r) {q : V 3} (hq : q ∈ r.U)
include h hq

lemma event (f) : (r.pose q f).e = r.d.event :=
  (h.husk q hq).event.trans (h.point h.mem)

lemma eligible {f fr} (hc : ContDiff ℝ ∞ f) (hd : 0 < deriv f 0)
    (hs : IsScreen (body r.state.1) (r.atPose (r.pose q f)) fr) :
    Eligible r.u r.p r.d.event (r.pose q f) fr := by
  have k := h.husk q hq
  refine ⟨h.event hq f, k.later, ?_, k.gallery, hs, ?_⟩
  · exact { k.valid with cd := hc, pos := hd }
  · obtain ⟨ε, hp, hr, -⟩ := k.width univ univ_mem
    exact ⟨ε, hp, fun n hn t _ => (interior_subset (hr.bridge n hn t)).2⟩

lemma at_pose (f) :
    r.atPose (r.pose q f) = (deriv f 0 / (r.l q).rate r.s.shell) • wav (r.g r.d.event) q := by
  have k := (h.husk q hq).sky
  rw [h.point h.mem] at k
  change (deriv f 0 / _) • (((r.l q).source.atTime r.s.i r.t).cov r.s.i) = _
  rw [k, ← h.eq_metric]
  rfl

lemma look (f) : r.d.event ∈ (r.pose q f).look r.s.shell 2 :=
  (h.event hq f) ▸ (r.pose q f).event_mem_look ..

lemma trace_deriv {f w}
    (hw : Window.Ready r.s.shell (r.pose q f) 2 w) :
    HasDerivAt (w.phase ∘ r.x) (freq r.state (r.atPose (r.pose q f))) r.t := by
  have k := h.look hq f
  have hc := (hw.cd (hw.cloud k)).differentiableAt (by simp)
  refine (hc.hasFDerivAt.comp_hasDerivAt r.t h.deriv_x).congr_deriv ?_
  change (fderiv ℝ w.phase r.d.event) _ = _
  rw [← grad_dot, hw.grad k]
  rfl

end Fine

/-- Tuning order. The direction representative q is normalized via d.normalize. -/
structure Tuned (q : V 3) (a b : ℝ) (e : Act.FramePair) (f : ℝ → ℝ) : Prop where
  sky : r.atPose (r.pose q f) = wav (r.g r.d.event) (a • r.d.normalize q)
  freq : freq r.state (r.atPose (r.pose q f)) = a
  zero : f 0 = 0
  eligible : Eligible r.u r.p r.d.event (r.pose q f) (r.slideFrame e (r.pose q f))
  deriv {w} : Window.Ready r.s.shell (r.pose q f) 2 w →
    HasDerivAt (r.reading w) b r.t

/-- Use generation once to get a reference phase germ (with identity gauge);
then prescribe a re-gauging. Any window for the new pose will do: its phase is
the re-gauged one as a germ, by uniqueness of the emitted phase. -/
lemma Fine.tune [GenAPI] {r} (h : Fine r)
    {v : Choir} (hv : v.OK r.shot.toTake)
    {e} (he : IsScreen (body r.state.1) (testCov r.state) e)
    {q} (hq : q ∈ r.U) {a} (ha : 0 < a) (b) : ∃ f, Tuned r q a b e f := by
  obtain ⟨fr, hfr⟩ := h.screen (r.atPose (r.pose q id))
  obtain ⟨_, w, hz, -⟩ := GenAPI.generate h.good h.has hv h.gap
    (l := fun _ => _) (fr := fun _ => fr)
    (fun _ : Unit => h.eligible hq contDiff_id (by simp) hfr)
  have k := h.look hq id
  have hw := hz.ready ()
  have hq' := h.pos q hq
  let c := (r.l q).rate r.s.shell
  have hc : 0 < c := hw.rate
  have hn : freq r.state (r.atPose (r.pose q id)) ≠ 0 := by
    rw [h.at_pose hq, freq, smul_dotProduct, smul_eq_mul, ← freq, h.freq_wav, deriv_id]
    exact mul_ne_zero (div_ne_zero one_ne_zero hc.ne') hq'.ne'
  let m := (a * (r.d.rate q)⁻¹) * c
  obtain ⟨f, hf, hf0, df, ddf⟩ := shift ((hw.cd (hw.cloud k)).comp (f := r.x) r.t h.x_cd)
    (hw.value k) (h.trace_deriv hq hw) hn m b
  have hd : 0 < deriv f 0 := df.symm ▸ (mul_pos (mul_pos ha (inv_pos.mpr hq')) hc)
  have sky : r.atPose (r.pose q f) = wav (r.g r.d.event) (a • r.d.normalize q) := by
    change _ = wav _ (a • (r.d.rate q)⁻¹ • q)
    rw [smul_smul, wav_smul _ _ (mul_pos ha (inv_pos.mpr hq')).le,
      h.at_pose hq, df, show m / c = _ from mul_div_cancel_right₀ _ hc.ne']
  have rate : freq r.state (r.atPose (r.pose q f)) = a := by
    rw [sky, h.freq_wav, Passage.rate, skyRate_smul _ _ _ ha.le, Passage.normalize,
      skyRate_sky hq', mul_one]
  refine ⟨f, sky, rate, hf0, h.eligible hq hf hd (h.test.screen he (rate ▸ ha.ne')), ?_⟩
  intro w' hw'
  exact ddf.congr_of_eventuallyEq (((hw'.emits (h.look hq f)).unique
    ((hw.emits k).comp f)).comp_tendsto h.deriv_x.continuousAt).deriv

omit [Tracks] [Stadium] in
lemma abridge {a b t : ℝ} {S : Set ℝ} (ht : t ∈ uIoo a b) (hs : S ∈ 𝓝 t) :
    ∃ c d χ, Act.Inset a b c d χ ∧ χ =ᶠ[𝓝 t] (fun _ => 1) ∧
      uIcc c d ∈ 𝓝 t ∧ uIcc c d ⊆ S := by
  wlog hab : a ≤ b
  · rw [uIoo_comm] at ht
    obtain ⟨c, d, χ, h, he, hs⟩ := this ht hs (le_of_not_ge hab)
    refine ⟨d, c, χ, ⟨?_, ?_, h.cd, fun hx => h.late ?_, fun hx => h.early ?_⟩,
      he, (uIcc_comm d c).symm ▸ hs⟩
    · rw [uIcc_comm]; exact h.right
    · rw [uIcc_comm]; exact h.left
    · rwa [uIcc_comm]
    · rwa [uIcc_comm]
  rw [uIoo_of_le hab] at ht
  obtain ⟨c, d, hcd, hv, hs⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (inter_mem (Icc_mem_nhds_iff.mpr ht) hs)
  have hcd := hcd.1.trans hcd.2
  have hc := (hs (left_mem_Icc.mpr hcd)).1
  have hd := (hs (right_mem_Icc.mpr hcd)).1
  obtain ⟨ρ, hρ, hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_Ioo.mem_nhds (Icc_mem_nhds_iff.mp hv))
  let χ : ContDiffBump t := ⟨ρ/2, ρ, half_pos hρ, half_lt_self hρ⟩
  refine ⟨c, d, χ, ⟨?_, ?_, χ.contDiff, ?_, ?_⟩, χ.eventuallyEq_one, ?_⟩
  · rwa [uIcc_of_le hab]
  · rwa [uIcc_of_le hab]
  · intro u hu
    rw [uIcc_of_le hc.1] at hu
    rw [← notMem_tsupport_iff_eventuallyEq, χ.tsupport_eq]
    exact fun hx => (hs' hx).1.not_ge hu.2
  · intro u hu
    rw [uIcc_of_le hd.2] at hu
    rw [← notMem_tsupport_iff_eventuallyEq, χ.tsupport_eq]
    exact fun hx => (hs' hx).2.not_ge hu.1
  · rw [uIcc_of_le hcd]; exact ⟨hv, hs.trans inter_subset_right⟩

/-- Menu orders: direction (before normalization), frequency and second derivative. -/
structure Pitch where
  q : V 3
  a : ℝ
  b : ℝ

def Hall.face (p : Pitch) := r.d.normalize p.q
def Hall.pitch (p : Pitch) := p.a • r.face p

variable {ι : Type}

structure Band where
  e : Act.FramePair
  f : ι → ℝ → ℝ
  Ω : Set (V 4)
  w : ι → Window
  c : ℝ
  d : ℝ
  χ : ℝ → ℝ
  ε : ℝ
  axis : ι → Axis r.u

namespace Band

variable {r} (b : Band (ι := ι) r) (p : ι → Pitch)

def l (i) := r.pose (p i).q (b.f i)
def shadeAt (i) := shade r.s (b.l p i) b.ε
def read (i) := r.reading (b.w i)
def span := uIcc b.c b.d
def test (t) := b.χ =ᶠ[𝓝 t] fun _ => 1

structure Concert (v : Choir) : Prop extends Fine r where
  choir : v.OK r.shot.toTake
  cap_q : ∀ i, (p i).q ∈ r.U
  pitches : Injective (fun i => (p i).b)
  screen : IsScreen (body r.state.1) (testCov r.state) b.e
  tuned : ∀ i, Tuned r (p i).q (p i).a (p i).b b.e (b.f i)
  zone : Zone r.u r.p r.d.event (b.l p) b.Ω b.w
  inset : Act.Inset r.c.A r.c.B b.c b.d b.χ
  focus : b.span ∈ 𝓝 r.t
  hear : b.test r.t
  inside {t} : t ∈ b.span → r.x t ∈ b.Ω
  positive (i) {t} : t ∈ b.span → 0 < b.read i t
  nodal {i j} (ne : i ≠ j) {t} :
    t ∈ b.span → b.read i t = b.read j t → t = r.t
  rest (i) : r.c.Rest r.u.env r.s (b.shadeAt p i)
  shaded (i) {t} : t ∈ r.times → ¬(t ∈ b.span ∧ b.test t) →
    r.x t ∈ interior (b.shadeAt p i)
  sound : Sound r.u r.p v r.d.event (b.l p)
    (fun i => r.slideFrame b.e (b.l p i)) b.Ω b.w b.ε b.axis

end Band

section
variable {r} [Finite ι]

lemma Fine.close_shade (h : Fine r) (q : ι → V 3) (hq : ∀ i, q i ∈ r.U)
    (I : Set ℝ) (hI : I ∈ 𝓝 r.t) :
    ∃ ε > 0, ∀ i, r.c.Rest r.u.env r.s (shade r.s (r.l (q i)) ε) ∧
      ∀ t ∈ r.times, t ∉ I → r.x t ∈ interior (shade r.s (r.l (q i)) ε) := by
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  refine (eventually_mem_nhdsWithin.and (eventually_all.mpr fun i => ?_))
  obtain ⟨ε, hε, hr, he⟩ := (h.husk _ (hq i)).width I hI
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hε)] with δ hδ
  have hs : shade r.s (r.l (q i)) ε ⊆ shade r.s (r.l (q i)) δ :=
    fun _ hy => ⟨hy.1, fun hx => hy.2 (Pose.tube_mono _ _ hδ hx)⟩
  exact ⟨⟨fun j hj => (hr.fibers j hj).trans hs, fun t => hs (hr.red t),
    fun n hn t => interior_mono hs (hr.bridge n hn t)⟩,
    fun t ht ht' => interior_mono hs (h.point ht ▸ he t ht ht')⟩

lemma Fine.concert [GenAPI] (h : Fine r) {v} (hv : Choir.OK v r.shot.toTake)
    (p : ι → Pitch) (hq : ∀ i, (p i).q ∈ r.U) (ha : ∀ i, 0 < (p i).a)
    (hj : Injective fun i => (p i).b) :
    ∃ b, Band.Concert (r := r) b p v := by
  obtain ⟨e, he⟩ := h.screen (testCov r.state)
  choose f hf using fun i => h.tune hv he (hq i) (ha i) (p i).b
  obtain ⟨Ω, w, hz, hg⟩ := GenAPI.generate h.good h.has hv h.gap (fun i => (hf i).eligible)
  let g i := r.reading (w i)
  have pos (i) : 0 < g i r.t :=
    (ha i).trans_eq ((h.trace_deriv (hq i) (hz.ready i)).deriv.trans (hf i).freq).symm
  have der (i) : HasDerivAt (g i) (p i).b r.t := (hf i).deriv (hz.ready i)
  have nodal : ∀ᶠ t in 𝓝 r.t, ∀ i j, i ≠ j → g i t = g j t → t = r.t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
    have k := ((der i).sub (der j)).eventually_ne (c := 0) (sub_ne_zero.mpr (hj.ne hij))
    exact (eventually_nhdsWithin_iff.mp k).mono fun t ht ht' => by
      by_contra hne
      exact ht hne (sub_eq_zero.mpr ht')
  have pg : ∀ᶠ t in 𝓝 r.t, ∀ i, 0 < g i t :=
    eventually_all.mpr fun i => (der i).continuousAt.eventually (lt_mem_nhds (pos i))
  obtain ⟨c, d, χ, hi, hχ, hs, hspan⟩ := abridge h.between
    (show {t | _} ∈ _ from ((h.deriv_x.continuousAt.eventually
      (hz.isOpen.mem_nhds hz.event)).and (pg.and nodal)))
  let I := {t | t ∈ uIcc c d ∧ χ =ᶠ[𝓝 t] (fun _ => 1)}
  obtain ⟨ε, hε, hs'⟩ := h.close_shade _ hq I (inter_mem hs hχ.eventuallyEq_nhds)
  obtain ⟨a, ha⟩ := hg ε hε
  exact ⟨⟨e, f, Ω, w, c, d, χ, ε, a⟩,
    h, hv, hq, hj, he, hf, hz, hi, hs, hχ, fun ht => (hspan ht).1,
    fun i _ ht => (hspan ht).2.1 i, fun hij _ ht => (hspan ht).2.2 _ _ hij,
    fun i => (hs' i).1, fun i => (hs' i).2 _, ha⟩

end

/-! ## Verifying chords -/

omit [Tracks] [Stadium] in
lemma difference {s : Act.State} (hs : Test s) {ξ η : V 4}
    (hx : Wav (mat (body s.1)) ξ) (hy : Wav (mat (body s.1)) η)
    (hn : ξ ≠ η) (hf : freq s ξ ≠ 0) (he : freq s ξ = freq s η) :
    Interaction.Resonance s ξ (-η) := by
  let G := (mat (body s.1))⁻¹
  have L : Lorentz G := hs.good.sliced.toLorentz.inv
  refine ⟨hs, hx.null, (bil_neg_neg G η η).trans hy.null, ?_, hf, ?_⟩
  · rw [← sub_eq_add_neg]
    intro hz
    change bil G (ξ - η) (ξ - η) = 0 at hz
    rw [bil_sub_left, bil_sub_right, bil_sub_right, hx.null, hy.null,
      bil_comm L.isSymm η ξ] at hz
    obtain ⟨c, rfl⟩ := L.collinear hx.null.le hx.ne hy.null.le (by linarith only [hz])
    unfold freq at he
    rw [smul_dotProduct, smul_eq_mul] at he
    have e : c = 1 := mul_right_cancel₀ hf (by rw [one_mul]; exact he.symm)
    exact hn (by rw [e, one_smul])
  · rw [he, freq, freq, neg_dotProduct, add_neg_cancel]

namespace Band

variable {r} {p : ι → Pitch} {b : Band (ι := ι) r} {v : Choir}

abbrev wave (b : Band (ι := ι) r) (i) := (b.axis i).carrier

def key (b : Band (ι := ι) r) (p : ι → Pitch) (i) := r.atPose (b.l p i)

namespace Concert

variable (h : b.Concert p v)
include h

lemma time : r.t ∈ b.span := mem_of_mem_nhds h.focus

lemma sub : b.span ⊆ r.times := uIcc_subset_uIcc h.inset.left h.inset.right

lemma cloud (i) {t} (ht : t ∈ b.span) : r.x t ∈ (b.w i).cloud :=
  (h.zone.cloud i).symm ▸ h.inside ht

lemma phase (i) {t} (ht : t ∈ b.span) :
    (fun z => (b.wave i).phase (0, z)) =ᶠ[𝓝 (r.x t)] (b.w i).phase :=
  Eventually.mono ((h.zone.ready i).isOpen.mem_nhds (h.cloud i ht)) (h.sound.tone i).phase

lemma in_look (i) : r.d.event ∈ (b.l p i).look r.s.shell 2 :=
  h.toFine.look (h.cap_q i) _

lemma zero (i) : (b.wave i).phase (0, r.d.event) = 0 :=
  (h.phase i h.time).self_of_nhds.trans
    (((h.zone.ready i).value (h.in_look i)).trans (h.tuned i).zero)

lemma k (i) : (b.wave i).k (0, r.d.event) = b.key p i :=
  (grad_congr (h.phase i h.time)).trans ((h.zone.ready i).grad (h.in_look i))

lemma sp_eq (i) : sp (b.key p i) = r.pitch (p i) :=
  (congrArg sp (h.tuned i).sky).trans (sp_wav ..)

lemma deriv (i) : HasDerivAt (b.read i) (p i).b r.t := (h.tuned i).deriv (h.zone.ready i)

lemma value (i) : b.read i r.t = (p i).a :=
  (h.toFine.trace_deriv (h.cap_q i) (h.zone.ready i)).deriv.trans (h.tuned i).freq

lemma a_pos (i) : 0 < (p i).a := (h.positive i h.time).trans_eq (h.value i)

lemma high (i) : Wav (mat (body r.state.1)) (b.key p i) := by
  have hw : Wav (r.s.i r.d.event) (b.key p i) := (h.zone.ready i).wav_q (h.in_look i)
  rw [h.eq_metric, ← h.toFine.decode_lab, decode] at hw
  simpa only [inv_smul_smul₀ (Real.exp_pos _).ne'] using
    hw.scale (inv_pos.mpr (Real.exp_pos (2 * size r.state.1)))

lemma resonance {i j} (hne : r.face (p i) ≠ r.face (p j)) (he : (p i).a = (p j).a) :
    Interaction.Resonance r.state (b.key p i) (-b.key p j) := by
  have hf (i) : freq r.state (b.key p i) = (p i).a := (h.tuned i).freq
  refine difference h.toFine.test (h.high i) (h.high j) ?_ (by rw [hf]; exact (h.a_pos i).ne')
    (by rw [hf, hf, he])
  intro eq
  have k := congrArg sp eq
  rw [h.sp_eq, h.sp_eq, Hall.pitch, Hall.pitch, he] at k
  exact hne (smul_right_injective _ (h.a_pos j).ne' k)

lemma dir_ne {i j} (hne : r.face (p i) ≠ r.face (p j)) :
    dir (p i).q ≠ dir (p j).q := by
  have same (k) : r.d.normalize (dir (p k).q) = r.face (p k) :=
    sky_smul _ _ _ (inv_pos.mpr (rad_pos_iff.mpr (skyRate_ne (h.pos _ (h.cap_q k)))))
  exact fun e => hne (by rw [← same, ← same, e])

end Concert

structure Duet (ι : Type) where
  i : ι
  j : ι
  beat : PairSignal

def Duet.atSide (y : Duet ι) : Bool → ι | false => y.i | true => y.j

def rig (b : Band (ι := ι) r) (v : Choir) (y : Duet ι) : Act.Rig :=
  ⟨r.d, r.m v, v.r, b.c, b.d, b.χ, b.wave y.i, b.wave y.j, y.beat⟩

structure Performance (b : Band (ι := ι) r) (p : ι → Pitch) (v : Choir) (y : Duet ι) :
    Prop extends b.Concert p v where
  ne : r.face (p y.i) ≠ r.face (p y.j)
  chord : Waves.Chord r.u r.p v r.d.event (b.l p y.i) (b.l p y.j) b.Ω b.ε
    (b.axis y.i) (b.axis y.j) y.beat

lemma Concert.duet (h : b.Concert p v) {i j} (hne : r.face (p i) ≠ r.face (p j)) :
    ∃ beat, b.Performance p v ⟨i, j, beat⟩ := by
  obtain ⟨a, c⟩ := h.both _ (h.cap_q i) _ (h.cap_q j) (h.dir_ne hne)
  obtain ⟨beat, hc⟩ := h.sound.pair (i := i) (j := j)
    ⟨a.labels, a.left, a.right⟩ ⟨c.eq, c.only⟩
  exact ⟨_, h, hne, hc⟩

namespace Performance

variable {y : Duet ι}
local notation "R" => b.rig v y

omit [Stadium] in
lemma side (s) : (R).side s = b.wave (y.atSide s) := by cases s <;> rfl

variable (h : b.Performance p v y)
include h

lemma ij : y.i ≠ y.j := fun e => h.ne (by rw [e])

lemma ready : (R).Ready where
  window := h.inset
  lives := h.through.lives
  smooth ht := (h.smooth ht).mono fun _ k => ⟨k.1, k.2 _ h.choir⟩
  active ht := ⟨(h.sound.tone _).active _ (h.toConcert.cloud _ ht),
    (h.sound.tone _).active _ (h.toConcert.cloud _ ht), h.chord.active _ (h.inside ht)⟩
  mute ht hn := by
    have m i := (interior_subset (h.shaded i (h.toConcert.sub ht) (fun e => hn e.2))).2
    exact ⟨(h.sound.tone _).muted _ (h.toConcert.cloud _ ht) (m _),
      (h.sound.tone _).muted _ (h.toConcert.cloud _ ht) (m _),
      h.chord.muted _ (h.inside ht) (not_or.mpr ⟨m _, m _⟩)⟩

lemma rate (s) {t} (ht : t ∈ b.span) :
    (R).rate s ((R).shell t) = b.read (y.atSide s) t := by
  have hc : ContinuousAt r.x t := (continuousAt_id.tx
    (h.through.lives.sub (h.toConcert.sub ht)).deriv.continuousAt.fst)
  have hh := (h.ready.notes ht s).self_of_nhds.2
  refine (HasDerivAt.deriv (hh.congr_of_eventuallyEq
    (f₁ := (b.w (y.atSide s)).phase ∘ r.x) ?_)).symm
  filter_upwards [hc.eventually (h.toConcert.phase (y.atSide s) ht)] with t ht
  change _ = (R).note s ((R).shell t)
  rw [Act.Rig.note, side, comp_apply, comp_apply, Act.Rig.view_here]
  exact ht.symm

lemma audible : (R).Audible := by
  intro s t ht
  rw [h.rate _ ht]
  exact (h.positive _ ht).ne'

lemma key_eq (s) : (R).key s ((R).shell (R).t) = b.key p (y.atSide s) := by
  rw [Act.Rig.key, comp_apply, Act.Rig.view_here, side]
  exact h.toConcert.k _

lemma sky (s) : (R).sky s = r.pitch (p (y.atSide s)) := by
  rw [Act.Rig.sky, h.key_eq, h.toConcert.sp_eq]

lemma note (s) : (R).note s ((R).shell (R).t) = 0 := by
  rw [Act.Rig.note, comp_apply, Act.Rig.view_here, side]
  exact h.toConcert.zero _

omit [Stadium] h in
lemma state_eq : (R).state ((R).shell (R).t) = r.state := by
  rw [Act.Rig.state, Act.Rig.view_here]
  simp [background, Act.Rig.roll, Act.Rig.shell, Act.Rig.base]
  rfl

lemma clash (he : (p y.i).a = (p y.j).a) : (R).Clash b.e where
  toReady := h.ready
  audible := h.audible
  time := h.toConcert.time
  test := h.hear
  resonance := by
    rw [state_eq, h.key_eq, h.key_eq]
    exact h.toConcert.resonance h.ne he
  screen := by rw [state_eq]; exact h.screen
  flash s := by
    rw [side, Act.Rig.curtain, state_eq, h.key_eq]
    exact (h.sound.tone _).flash
  cross := h.chord.flash

lemma plus : (R).Clear .plus := by
  intro t ht
  rw [Act.Rig.pairRate, h.rate _ ht, h.rate _ ht]
  exact (add_pos (h.positive _ ht) (h.positive _ ht)).ne'

lemma minus {t} (ht : t ∈ b.span) :
    (R).pairRate .minus ((R).shell t) = b.read y.i t - b.read y.j t := by
  rw [Act.Rig.pairRate, h.rate _ ht, h.rate _ ht]
  rfl

lemma clear (hne : (p y.i).a ≠ (p y.j).a) : ∀ s, (R).Clear s
  | .plus => h.plus
  | .minus => by
    intro t ht
    rw [h.minus ht]
    refine sub_ne_zero.mpr (fun eq => ?_)
    rw [h.nodal h.ij ht eq, h.toConcert.value, h.toConcert.value] at eq
    exact hne eq

lemma accent (he : (p y.i).a = (p y.j).a) : (R).Accent b.e where
  toClash := h.clash he
  clear := h.plus
  phase := by rw [Act.Rig.pairNote, h.note, h.note]; exact sub_self _
  simple := by
    have hd := ((h.toConcert.deriv y.i).sub (h.toConcert.deriv y.j)).congr_of_eventuallyEq
      (f₁ := fun t => (R).pairRate .minus ((R).shell t)) (Eventually.mono h.focus fun _ => h.minus)
    exact hd.deriv.trans_ne (sub_ne_zero.mpr (h.pitches.ne h.ij))
  unique t ht := by
    rw [h.minus ht]
    exact fun e => h.nodal h.ij ht (sub_eq_zero.mp e)

end Performance
end Band

/-! ## Responses

For a row step and column step:
* Miss: there *exists* a trial with "small" outcome.
* Quiet: *all* trials get a "small" outcome.

Given the setup of `Volley`:

1. (`Concert.miss`) Any crossing of probes differing in both
   direction and frequency gives a miss (by the off-resonance strike).
2. (`Concert.resonates`) Any crossing of probes differing in direction
   but with common frequency yields the desired action signal, and if
   the crossing is quiet for each choice of polarizations then we realize
   that signal *with* a "small" outcome as required.

Finally, if we have an array (indexed by frequencies for instance)
with a miss everywhere off the diagonal of sufficiently large size, the
rank rule guarantees some quiet entry on the diagonal. This also works
for any finite list of arrays, giving us a common frequency.
-/

abbrev Hall.Step := Hy (Params r.u.panel.B)
abbrev Hall.Shot := Kick.Chord r.u

def Hall.privateBy (c : Backdrop) := ∀ S, r.c.Rest r.u.env r.s S → c S

def Hall.trial (v : Choir) (a b : r.Step) (x : r.Shot) : Prop :=
  ∃ q : HC (Params r.u.panel.B), Path (r.p, 0) q ∧
    (∀ [UIdx], vertex {0} q = a) ∧ (∀ [UIdx], vertex {1} q = b) ∧
    r.u.panel.Extra r.u.G (r.u.choir v) r.p q x

def Hall.Miss (v : Choir) (small : r.Shot → Prop) (a b : r.Step) :=
  ∃ x, r.trial v a b x ∧ small x

def Hall.Quiet (v : Choir) (small : r.Shot → Prop) (a b : r.Step) :=
  ∀ x, r.trial v a b x → small x

def Hall.Dim (c : Backdrop) (v : Choir) (small : r.Shot → Prop) :=
  ∀ x : r.Shot, ∀ y, Ready r.u r.p v c x →
    Strike r.d v.r (r.u.panel.metric x.1) (unmask x.2) y 0 → small x

namespace Band

variable {r} {p : ι → Pitch} {b : Band (ι := ι) r} {v : Choir} {c : Backdrop}

abbrev axisStep (b : Band (ι := ι) r) (i : ι) (m : Fin 2) : r.Step := (b.axis i).vertex m
abbrev transfer (b : Band (ι := ι) r) (i) := (b.axis i).T

lemma Performance.record {y} (h : b.Performance p v y) (hc : r.privateBy c) (m n) :
    ∃ x : r.Shot, r.trial v (b.axisStep y.i m) (b.axisStep y.j n) x ∧
      Ready r.u r.p v c x ∧
      (b.rig v y).Traces (m, n) (r.u.panel.metric x.1) (unmask x.2) := by
  obtain ⟨q, x, hq, hm, hn, he, hfix, hg, hu, hin⟩ := h.chord.realize m n
  let S := hush r.s.shell b.ε (b.l p y.i) (b.l p y.j)
  have sub : b.shadeAt p y.i ∩ b.shadeAt p y.j ⊆ S :=
    fun _ k => .inl ⟨k.1.1, not_or.mpr ⟨k.1.2, k.2.2⟩⟩
  have hs := (h.rest y.i).inter (h.rest y.j)
  have hc' : c S := hc S ⟨fun f hf => (hs.fibers f hf).trans sub, fun t => sub (hs.red t),
    fun n hn t => interior_mono sub (hs.bridge n hn t)⟩
  refine ⟨x, ⟨q, hq, hm, hn, he⟩, ⟨⟨q, hq, he⟩, hfix, S, hc', hg, hu⟩,
    hg.root.and hu.root, ?_, ?_⟩
  · intro t ht z hz
    filter_upwards [hz (h.zone.isOpen.mem_nhds (h.inside ht)), hin] with _ hz hin
    exact fun {_} k => hin k z hz
  · intro t ht ht' z hz
    have k (i) := h.shaded i ht (fun k => ht' k.1)
    have mem : S ∈ 𝓝 (r.x t) := mem_of_superset (inter_mem
      (mem_interior_iff_mem_nhds.mp (k _)) (mem_interior_iff_mem_nhds.mp (k _))) sub
    filter_upwards [hz mem, hg.agrees, hu.agrees] with _ hz hg hu
    exact fun {_} k => ⟨(hg k z hz).self_of_nhds, (hu k z hz).self_of_nhds⟩

namespace Concert

variable (h : b.Concert p v) (hc : r.privateBy c)
variable {small : r.Shot → Prop} {i j : ι} (hne : r.face (p i) ≠ r.face (p j))
include h

lemma stretch (k) : Stretch (b.transfer k) := (h.sound.tone k).stretch

lemma tag (k) :
    (b.wave k).B = send (b.transfer k) (r.u.tag r.p v r.d.event (r.pitch (p k))) := by
  rw [← h.sp_eq]
  exact (h.sound.tone k).tag

include hc hne

lemma miss (hd : r.Dim c v small) (hij : (p i).a ≠ (p j).a) (m n) :
    r.Miss v small (b.axisStep i m) (b.axisStep j n) := by
  obtain ⟨beat, hy⟩ := h.duet hne
  obtain ⟨x, hx, hr, ht⟩ := hy.record hc m n
  exact ⟨_, hx, hd x _ hr (Act.Rig.strike_zero hy.ready hy.audible (hy.clear hij) ht)⟩

lemma resonates [Cd4API] (hij : (p i).a = (p j).a)
    (hq : ∀ m n, r.Quiet v small (b.axisStep i m) (b.axisStep j n)) :
    Kick.Resonance r.d (goal r.u r.p v c r.d.event small)
      (r.pitch (p i)) (r.pitch (p j)) (b.transfer i) (b.transfer j) := by
  obtain ⟨beat, hy⟩ := h.duet hne
  obtain ⟨l, hl, hs, ht⟩ := Act.Rig.strike_accent (hy.accent hij)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro n
    have k : l.Glow n v.r r.d.z ((b.wave i).Bᵀ + (-1 : ℝ) ^ v.r • (b.wave j).B) := hl n
    rw [h.tag, h.tag] at k
    exact k
  · rw [hy.sky, hy.sky] at hs
    exact hs
  · intro m n
    obtain ⟨x, hx, hr, htrace⟩ := hy.record hc m n
    exact ⟨x, _, hr, ht _ _ _ htrace, hq m n x hx⟩

end Concert
end Band

/-! ## Rank -/

def Hall.Rank (v : Choir) (small : r.Shot → Prop) (n : ℕ) :=
  ∀ a b : Fin n → r.Step, (∀ i j, i ≠ j → r.Miss v small (a i) (b j)) →
    ∃ i, r.Quiet v small (a i) (b i)

omit [Stadium] in
lemma Hall.rank {v : Choir} {small}
    (h : Rule (r.p, 0) (r.u.panel.Extra r.u.G (r.u.choir v) r.p) small) :
    ∃ n, r.Rank v small n := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun a b hab => ?_⟩
  by_contra! k
  have get (i j) : ∃ x, r.trial v (a i) (b j) x ∧ (small x ↔ i ≠ j) := by
    by_cases e : i = j
    · subst j
      have hk := k i
      unfold Quiet at hk
      push Not at hk
      obtain ⟨x, hx, hs⟩ := hk
      exact ⟨x, hx, iff_of_false hs (not_not.mpr rfl)⟩
    · obtain ⟨x, hx, hs⟩ := hab i j e
      exact ⟨x, hx, iff_of_true hs e⟩
  choose x hx hs using get
  choose q hp ha hb he using hx
  have hg : Grid (r.p, 0) q := ⟨hp, fun i j k => Eventually.of_forall
    (fun _ => (ha i j).trans (ha i k).symm),
    fun i j k => Eventually.of_forall (fun _ => (hb i j).trans (hb k j).symm)⟩
  obtain ⟨i, hi⟩ := hn q x hg he (fun i j => (hs i j).mpr)
  exact (hs i i).mp hi rfl

omit [Stadium] in
/-- Uniform quiet diagonal at all requested colors. -/
lemma Hall.Rank.pick {r : Hall} {v : Choir} {small} {n : ℕ} (h : r.Rank v small n)
    {C D : Type} [Fintype C] [Fintype D] (a b : C → D → r.Step)
    (size : Fintype.card C * n < Fintype.card D)
    (off : ∀ c i j, i ≠ j → r.Miss v small (a c i) (b c j)) :
    ∃ i, ∀ c, r.Quiet v small (a c i) (b c i) := by
  classical
  by_contra! k
  choose f hf using k
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f size
  obtain ⟨g⟩ : Nonempty (Fin n ↪ {i // f i = c}) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hc.le)
  obtain ⟨i, hi⟩ := h (fun i => a c (g i).1) (fun i => b c (g i).1)
    (fun i j hij => off c _ _ (fun e => hij (g.injective (Subtype.ext e))))
  exact hf (g i).1 (by rw [(g i).2]; exact hi)

lemma Fine.volley [GenAPI] [Cd4API] {r} (h : Fine r) {c} (hc : r.privateBy c) :
    SkyVolley r.u r.p c r.d r.U := by
  classical
  refine ⟨h.between, h.through, h.cap.op, h.cap.ne, h.pos, ?_⟩
  intro v small hv hr hd Q hQ
  obtain ⟨n, hn⟩ := r.rank hr
  let C := {x : Q × Q // x.1 ≠ x.2} × Fin 2 × Fin 2
  let D := Fin (Fintype.card C * n + 1)
  have size : Fintype.card C * n < Fintype.card D := by simp [D]
  choose q hq he using fun z : Q => hQ z.2
  let a (d : D) : ℝ := (d.val : ℝ) + 1
  have ha (d) : 0 < a d := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have hi : Injective a := fun _ _ e => Fin.ext (Nat.cast_injective (add_right_cancel e))
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat (Q × D)
  let p (i : Q × D) : Pitch := ⟨q i.1, a i.2, j i⟩
  have ne {x y : Q} (hne : x ≠ y) (d d') : r.face (p (x, d)) ≠ r.face (p (y, d')) :=
    fun eq => hne (Subtype.ext ((he x).symm.trans (eq.trans (he y))))
  obtain ⟨b, hb⟩ := h.concert hv p (fun i => hq i.1) (fun i => ha i.2)
    (fun _ _ e => hj (Nat.cast_injective e))
  obtain ⟨d, quiet⟩ := hn.pick (C := C)
    (fun z d => b.axisStep (z.1.1.1, d) z.2.1) (fun z d => b.axisStep (z.1.1.2, d) z.2.2)
    size (fun z d d' e => hb.miss hc (ne z.1.2 _ _) hd (hi.ne e) _ _)
  let T (x) := if hx : x ∈ Q then b.transfer (⟨x, hx⟩, d) else 0
  have move (x) (hx : x ∈ Q) : T x = b.transfer (⟨x, hx⟩, d) := dite_eq_left hx
  have fit (x) (hx : x ∈ Q) : a d • x = r.pitch (p (⟨x, hx⟩, d)) :=
    congrArg (a d • ·) (he ⟨x, hx⟩).symm
  refine ⟨a d, T, ha d, fun x hx => (move x hx).symm ▸ hb.stretch _, ?_⟩
  intro x hx y hy hne
  have hxy : (⟨x, hx⟩ : Q) ≠ ⟨y, hy⟩ := fun e => hne (congrArg Subtype.val e)
  rw [move _ hx, move _ hy, fit _ hx, fit _ hy]
  exact hb.resonates hc (ne hxy _ _) rfl (fun i j => quiet ⟨⟨(_, _), hxy⟩, i, j⟩)

/-- Kicking range. -/
theorem rangeAPI [Cal.SiteCore] [Cal.SiteData] [Cal.SiteAssets] [Cal.HeaderFace] [Cal.BeamAPI]
    [Entrance] [PrivacyAPI] [StillAPI] [GenAPI] [Cd4API] : RangeAPI where
  volley {u p c} hu hp hc := by
    let l := Court.ofSite (hu.site hp) (hu.grand hp) (hu.eqOn hp)
    obtain ⟨t, U, hU, f, hf, hf'⟩ := PrivacyAPI.fire (hu.site hp) (hu.grand hp) hc
    let r : Hall := ⟨u, p, c, t, U, f⟩
    have hb := hc.sub hU.mem
    have ht := uIoo_subset_uIcc_self hb
    have path {s} (hs : s ∈ r.times) : c.path r.s.i s = c.path r.g s :=
      (Court.course (l := l) hc hs).pRay
    have point {s} (hs : s ∈ r.times) : c.point r.s.i s = r.x s :=
      by rw [Course.point, path hs]; rfl
    have gap {s} (hs : s ∈ r.times) : r.s.shell.sheet.gap (r.x s) < 0 := by
      rw [← point hs]; exact hc.gap s hs
    have eq : r.s.i (r.x t) = r.g (r.x t) := l.eqOn (l.key (gap ht).le)
    refine ⟨t, U, hU, fun _ k => Fine.volley (r := r)
      ⟨hu, hp, (Court.course (l := l) hc right_mem_uIcc).dst, hU, hb,
        ?_, hf, hf', point, eq, gap ht, ?_⟩ k⟩
    · intro q hq
      change 0 < skyRate (r.g (r.x t)) (c.path r.g t).2 q
      rw [← eq, ← point ht, ← path ht]
      exact hU.rate _ hq
    · intro s hs
      filter_upwards [l.dag.setting.valid.radGraph_reg.eventually_neg trivial (gap hs)] with z hz
      exact ⟨StillAPI.metric hu hp hz, fun _ hv =>
        ⟨StillAPI.choir hu hp hv hz, MR.symm_dmet ..⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Kick.Tuning.rangeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Tuning

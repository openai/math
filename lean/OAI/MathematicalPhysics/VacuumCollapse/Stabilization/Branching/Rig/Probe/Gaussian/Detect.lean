module
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Launch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Carrier
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Detecting gauged errors; packet conclusion

Complexified Bianchi identity and its conjugation by a carrier;
axial detection of a single beam. Time cutoff, then transverse cutoff;
`PacketAPI`.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow BJ
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Carrier

def divC (g : Fabric) (s : CField) (x : V 4) : Vec :=
  cx (chr (rj1 g x)) *ᵥ s x + ∑ i, cx (q i) *ᵥ (D i s x - (2 * dir x i) • s x)

section
variable {x : V 4} {g h : Fabric} {s v : CField}

lemma local_bianchi [GeometryAPI] (hx : x ∈ X)
    (hg : ContDiffAt ℝ 3 g x) (hh : ContDiffAt ℝ 3 h x) (d : (mat (g x)).det ≠ 0) :
    divert g (gravLin g h) x + divertLin g h (grav g) x = 0 := by
  let s : Fabric := fun y => fderiv ℝ (ein 0) (j2 g y) (j2 h y)
  have e : gravLin g h =ᶠ[𝓝 x] fun y => rad y ^ 2 • s y := by
    filter_upwards [isOpen_X.mem_nhds hx,
      (mat.continuous.matrix_det.continuousAt.comp hg.continuousAt).eventually_ne d] with y hy d
    exact gravLin_physical hy d _
  have k : grav g =ᶠ[𝓝 x] fun y => rad y ^ 2 • ein 0 (j2 g y) :=
    by filter_upwards [isOpen_X.mem_nhds hx] with y hy using grav_physical hy _
  have h₁ : ContDiffAt ℝ 1 s x :=
    (Gravity.ein_fderiv_cd (j2_cd hg le_rfl) d).clm_apply (j2_cd hh le_rfl)
  rw [divert_congr .rfl e, divertLin_congr .rfl .rfl k,
    divert_physical hx _ (h₁.differentiableAt (by decide)), divertLin_physical hx d, ← smul_add]
  unfold s
  rw [dvg_fderiv_ein hg hh d, smul_zero]

lemma divert_eq (hx : x ∈ X) (s : Fabric) :
    divert g s x = chr (rj1 g x) *ᵥ s x + ∑ i, q i *ᵥ (D i s x - (2 * dir x i) • s x) := by
  rw [divert, puncture_eq _ hx, Gravity.dJet_eq]
  rfl

lemma real_div (hx : x ∈ X) (a : DifferentiableAt ℝ s x) :
    realPart (divC g s x) = divert g (fun y => realPart (s y)) x := by
  simp only [divert_eq hx, D_map _ a, divC, map_add, map_sum, realPart_mulVec, map_sub, map_smul]

lemma imag_div (hx : x ∈ X) (a : DifferentiableAt ℝ s x) :
    imagPart (divC g s x) = divert g (fun y => imagPart (s y)) x := by
  simp only [divert_eq hx, D_map _ a, divC, map_add, map_sum, imagPart_mulVec, map_sub, map_smul]

lemma div_grav [GeometryAPI] (hx : x ∈ X) (hg : ContDiffAt ℝ 3 g x)
    (d : (mat (g x)).det ≠ 0) (vac : grav g x = 0)
    (hs : ContDiffAt ℝ 3 s x) (k : DifferentiableAt ℝ (gravC g s) x) :
    divC g (gravC g s) x = 0 := by
  have f {u : Fabric} (h : ContDiffAt ℝ 3 u x) : divert g (gravLin g u) x = 0 := by
    simpa only [divertLin, puncture_eq _ hx, vac, mulVec_zero,
      add_zero] using local_bianchi hx hg h d
  apply parts_ext
  · simp only [real_div hx k, real_grav, map_zero]; exact f
      ((realPart (ι := Fin 10)).contDiff.contDiffAt.comp x hs)
  · simp only [imag_div hx k, imag_grav, map_zero]; exact f
      ((imagPart (ι := Fin 10)).contDiff.contDiffAt.comp x hs)

variable {r : ℝ} {φ : V 4 → ℂ}

def detectScale (r : ℝ) : ℂ := -2 * Complex.I * r

/-- Scaled conjugated divergence. -/
def detect (r : ℝ) (g : Fabric) (φ : V 4 → ℂ) (s : CField) (x : V 4) : Vec :=
  (gauge (zeta φ x))ᵀ *ᵥ s x + detectScale r • divC g s x

lemma div_wave (p : DifferentiableAt ℝ φ x) (a : DifferentiableAt ℝ s x) :
    divC g (wave r φ s) x = cis r (φ x) •
      (slope r • ((∑ i, zeta φ x i • cx (q i)) *ᵥ s x) + divC g s x) := by
  have e i : cx (q i) *ᵥ (D i (wave r φ s) x - (2 * dir x i) • wave r φ s x) =
    cis r (φ x) • (slope r • ((zeta φ x i • cx (q i)) *ᵥ s x) +
      cx (q i) *ᵥ (D i s x - (2 * dir x i) • s x)) := by
      rw [D_wave p a, wave_apply, smul_comm (2 * dir x i), ← smul_sub, add_sub_assoc,
        mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul, smul_mulVec]
      rfl
  simp only [divC, e, ← Finset.smul_sum, Finset.sum_add_distrib, sum_mulVec]
  rw [wave_apply, mulVec_smul, ← smul_add, add_left_comm]

lemma detect_eq (hr : r ≠ 0) (p : DifferentiableAt ℝ φ x) (a : DifferentiableAt ℝ s x) :
    detect r g φ s x = detectScale r • (cis r (-φ x) • divC g (wave r φ s) x) := by
  have e : detectScale r * slope r * 2⁻¹ = 1 := by
    unfold detectScale slope
    have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    field_simp
    simp
  have h : cis r (-φ x) * cis r (φ x) = 1 := by simp [cis, ← Complex.exp_add, neg_div]
  rw [detect, div_wave p a, sum_div, smul_smul (cis ..), h, one_smul, smul_add, smul_mulVec,
    smul_smul (detectScale r) (slope _), smul_smul, e, one_smul]
end

lemma wave_flip (r : ℝ) (φ : V 4 → ℂ) (s : CField) : wave r φ (wave r (-φ) s) = s := by
  rw [← wave_add_wave, add_neg_cancel]
  ext; simp [wave]

variable [Zoom] {x : Hy (V 4)} {g : Hy Fabric} {φ : Hy (V 4 → ℂ)} {s : Hy CField}
section
variable [Early] {δ A B : Hy ℝ}

lemma Background.grade_chr (hg : Background g) (u : Scale δ x) :
    Grade δ 1 (fun y => chr (rj1 g y)) x :=
  (hg.grade₁ u).post_kept (hg.kept₁ u.mem) fun _ h => chr_cd contDiffAt_id h.det_ne

lemma Grade.divC (u : Scale δ x) (hg : Background g) (a : Grade δ A s x) :
    Grade δ (A / δ) (divC g s) x := by
  unfold Gaussian.divC
  refine Grade.add ?_ (Grade.sum fun i => ?_)
  · bjet [hg.grade_chr u, a, u.pos, u.bound]
  bjet [a.D u i, u.dir_grade.apply i, a, u.pos, u.bound]

lemma detect_gain [Depth] (u : Scale δ x) (hg : Background g)
    (a : Grade δ A s x) (c : Grade δ B (detect r g φ s) x)
    (le : r * A ≲[subp] B * δ) :
    Grade δ B (fun y => (gauge (zeta φ y))ᵀ *ᵥ s y) x := by
  have h : Grade δ B (fun y => detectScale r • Gaussian.divC g s y) x := by
    unfold detectScale
    bjet [a.divC u hg, u.pos, le]
  simpa only [detect, add_sub_cancel_right] using c.sub h
end

section
variable (r : ℝ) (d : BeamPath) (φ : V 4 → ℂ) (A : CField)

def charge (x : V 4) : Vec := (r ^ 2)⁻¹ • (cx (axial (d.L x)) *ᵥ A x)
def source := wave r (-φ) (gravC d.g (wave r φ A))
def leak := wave r (-φ) (aug r d.g d.L (wave r φ A))

omit [Zoom] in
lemma balance :
    source r d φ A = fun y => leak r d φ A y - (cx (axial (d.L y)))ᵀ *ᵥ charge r d A y := by
  funext y
  simp only [source, leak, wave_apply, aug, smul_add, mulVec_smul, charge]
  rw [smul_comm (cis ..) ((r ^ 2)⁻¹), smul_smul (cis ..), ← cis_add, Pi.neg_apply,
    neg_add_cancel]
  simp [cis, mulVec_mulVec]

def pinned (d : BeamPath) (φ : V 4 → ℂ) (A : CField) (y : V 4) : Ten ℂ :=
  project (d.L y) (zeta φ y) *ᵥ A y
end

variable [Depth] [Early] [Slow] {d : Hy BeamPath} {A : Hy CField}

lemma PhaseSpec.pair_ne (h : PhaseSpec d φ) (t : OnTube d x) :
    Ev (∀ᶠ y in 𝓝 x, pairing (d.L y) (zeta φ y) ≠ 0) := by
  have a : Grade 1 1 (fun y => pairing (d.L y) (zeta φ y)) x :=
    jet_pairing (t.data.axis t.tube) (grade_zeta t.one (h.slow t.tube))
  have b : Ev (0 < ‖pairing (d.L x) (zeta φ x)‖) := by ugrow [h.paired t]
  filter_upwards [a.diff t.one, b] with j a b
  exact a.continuousAt.eventually_ne (norm_pos_iff.mp b)

lemma OnTube.amp_jet (t : OnTube d x) (a : AmplitudeSpec d A) : Grade 1 1 A x :=
  (a.slow t.tube).mono (by ugrow [t.radius])

namespace BeamSpec

variable (h : BeamSpec d φ A) (t : OnTube d x)
include h t

lemma charge_init : Grade 1 (r ^ 2)⁻¹ (charge r d A) x := by
  unfold charge
  bjet [(t.data.axis t.tube).axial, t.amp_jet h.amp]

lemma leak_jet (n : ℕ) : Grade 1 (r ^ n / r ^ 2) (leak r d φ A) x :=
  (h.augmented t.tube n).mono (by ugrow [pitch])

lemma source_jet {n : ℕ} (a : Grade 1 (r ^ n / r ^ 2) (charge r d A) x) :
    Grade 1 (r ^ n / r ^ 2) (source r d φ A) x := by
  simp_rw [balance]
  bjet [h.leak_jet t n, (t.data.axis t.tube).axial, a]

variable [GeometryAPI] (vac : Ev (grav d.g =ᶠ[𝓝 x] 0))
include vac

lemma detects : Ev (detect r d.g φ (source r d φ A) =ᶠ[𝓝 x] 0) := by
  have a := h.source_jet t (n := 0) (by simpa using h.charge_init t)
  filter_upwards [vac, pitch.1, t.data.bg.near_det t.mem, (t.data.bg.grade t.one).cd t.one 3,
    (h.phase.slow t.tube).cd t.one 3, (h.amp.slow t.tube).cd t.one 3, a.cd t.one 1]
    with j v r₀ k g p m s
  filter_upwards [v, k, g.eventually (by decide), p.eventually (by decide),
    m.eventually (by decide), s.eventually (by decide)] with y v k g p m s
  have w : wave r φ (source r d φ A) = gravC d.g (wave r φ A) := wave_flip ..
  have dz : ContDiffAt ℝ 1 (gravC d.g (wave r φ A)) y :=
    w ▸ wave_cd (p.of_le (by decide)) s
  rw [detect_eq r₀.ne' (p.differentiableAt (by decide)) (s.differentiableAt (by decide)), w,
    div_grav k.1 g k.2 v (wave_cd p m) (dz.differentiableAt (by decide))]
  simp

lemma charge_improve (n : ℕ) : Grade 1 (r ^ n / r ^ 2) (charge r d A) x := by
  induction n with
  | zero => simpa using h.charge_init t
  | succ n ih =>
    let S : Hy ℝ := r ^ (n + 1) / r ^ 2
    have g := detect_gain t.one t.data.bg (h.source_jet t ih) (B := S) (.of_zero (h.detects t vac))
      (by unfold S; simp only [pow_succ]; ugrow [])
    have z := grade_zeta t.one (h.phase.slow t.tube)
    have k : Grade 1 1 (fun y => gauge (zeta φ y)) x := jet_gauge z
    have p : Grade 1 S (leak r d φ A) x := h.leak_jet t _
    have m : Grade 1 S (fun y =>
      (axInverse (d.L y) (zeta φ y))ᵀ *ᵥ
      ((gauge (zeta φ y))ᵀ *ᵥ leak r d φ A y - (gauge (zeta φ y))ᵀ *ᵥ source r d φ A y)) x := by
      bjet [k, p, g, grade_axInverse (t.data.axis t.tube) z (h.phase.paired t).2]
    refine m.congr ((h.phase.pair_ne t).mono fun a => a.mono fun y e => ?_)
    simp only [balance]; rw [← mulVec_sub, sub_sub_cancel, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, ← transpose_mul, ← transpose_mul,
      ← coupling, coupling_axInverse e, transpose_one, one_mulVec]

lemma raw_residual : TinyJet (gravC d.g (wave r φ A)) x := by
  have g : TinyJet (source r d φ A) x := fun n =>
    (h.source_jet t (h.charge_improve t vac (n + 2))).mono (by simp only [pow_add]; ugrow [])
  simpa only [source, wave_flip] using g.wave (h.phase.slow t.tube) t.mem (h.phase.im_pos t)

lemma pin_diff : TinyJet (fun y => pinned d φ A y - A y) x := by
  intro n
  have z := grade_zeta t.one (h.phase.slow t.tube)
  have m : Grade 1 (r ^ n)
    (fun y => -(repair (d.L y) (zeta φ y) *ᵥ (r ^ 2 • charge r d A y))) x := by
    bjet [h.charge_improve t vac n, grade_repair (t.data.axis t.tube) z (h.phase.paired t).2]
  apply m.congr
  filter_upwards [pitch.1] with j p
  refine .of_forall fun y => ?_
  simp [pinned, project, sub_mulVec, charge, smul_smul, p.ne', mulVec_mulVec]

end BeamSpec

omit [Slow] in
lemma TinyJet.grav [Gravity.API] (hx : Ev (x ∈ X)) (hg : Background g) (h : TinyJet s x) :
    TinyJet (gravC g s) x := fun n => by simpa using grade_grav (.one hx) hg (h n)

namespace BeamSpec

variable (h : BeamSpec d φ A)
include h

lemma project_jet (t : OnTube d x) :
    Grade 1 1 (fun y => project (d.L y) (zeta φ y)) x :=
  grade_project (t.data.axis t.tube) (grade_zeta t.one (h.phase.slow t.tube)) (h.phase.paired t).2

lemma pin_amp (a : Input d) : AmplitudeSpec d (pinned d φ A) where
  slow t := by
    unfold pinned; bjet [h.project_jet ⟨a, t⟩, h.amp.slow t]
  event := by
    have t : OnTube d d.x := by
      simpa only [BeamPath.center, Flight.pos_start] using a.ctr (ev_and.mp a.event).2
    have k : Grade 1 r (fun y => project (d.L y) (zeta φ y) *ᵥ (A d.x - d.H)) d.x := by
      bjet [h.project_jet t, h.amp.event]
    have e : Ev (project (d.L d.x) (zeta φ d.x) *ᵥ (A d.x - d.H) = pinned d φ A d.x - d.H) :=
      a.pol.mono fun g => by
        rw [mulVec_sub]
        simp [project, pinned, sub_mulVec, ← mulVec_mulVec, g.2]
    vgrow [e, k.val]

lemma pin_axial (t : OnTube d x) : Ev (cx (axial (d.L x)) *ᵥ pinned d φ A x = 0) :=
  (h.phase.pair_ne t).mono fun k => by rw [pinned, mulVec_mulVec,
    axial_project k.self_of_nhds, zero_mulVec]

lemma pin_residual [GeometryAPI] [Gravity.API] (t : OnTube d x)
    (vac : Ev (grav d.g =ᶠ[𝓝 x] 0)) :
    TinyJet (gravC d.g (wave r φ (pinned d φ A))) x := by
  have b := (h.pin_diff t vac).wave (h.phase.slow t.tube) t.mem (h.phase.im_pos t)
  refine ((b.grav t.mem t.data.bg).add (h.raw_residual t vac)).congr ?_
  filter_upwards [(b 0).cd t.one 2, (h.phase.slow t.tube).cd t.one 2,
    (h.amp.slow t.tube).cd t.one 2] with j k p a
  filter_upwards [k.eventually (by decide),
    (wave_cd (r := r) p a).eventually (by decide)] with y k w
  rw [← gravC_add _ k w]
  congr 2
  ext
  simp [wave, mul_sub]
end BeamSpec

/-! ## Cutting off -/
namespace Stop

section
variable (d : BeamPath) (ε r : ℝ)

def left (y : V 4) : ℝ := 4 * ((y 0 - d.lo) / (-d.lo)) - 1
def right (y : V 4) : ℝ := 4 * ((d.hi - y 0) / ε) - 1
def times (y : V 4) : ℝ := Real.smoothTransition (left d y) * Real.smoothTransition (right d ε y)

def belt (r : ℝ) := r ^ (0.499955 : ℝ)

def radialCut (y : V 4) : ℝ :=
  2 - rad (y - d.center (y 0)) ^ 2 / rad (d.center (y 0)) ^ 2 / (belt r) ^ 2

def across (y : V 4) : ℝ := Real.smoothTransition (radialCut d r y)

def mask (y : V 4) : ℝ := times d ε y * across d r y

end

variable {α ε : Hy ℝ}

/-- Choose the margin to stop at future times. -/
structure Schedule (α : Hy ℝ) (d : Hy BeamPath) (ε : Hy ℝ) : Prop extends PacketInput α d where
  margin : ε ≐[subp] 1 + |d.hi|
  gap : Ev (0 < ε ∧ ε ≤ d.hi - d.x 0)
  quiet : (∀ n : ℕ, ε⁻¹ ≲[subp] r^n) ∨
    Ev (∀ y ∈ d.tube (width r), y ∈ region α → ε ≤ d.hi - y 0)

omit [Early] [Slow] in
lemma base_time (a : Input d) : d.x 0 ≲[subp] 1 := by
  have e : Ev (|d.x 0| ≤ rad d.x) := .of_forall ((norm_le_pi_norm _ _).trans (norm_le_rad _))
  ugrow [e, a.size]

lemma schedule (a : PacketInput α d) : ∃ ε : Hy ℝ, Schedule α d ε := by
  have t := base_time a.toInput
  rcases a.future with f | ⟨e, u, h, k⟩
  · refine ⟨d.hi - d.x 0, a, by ugrow [t, pitch, f 1],
      a.event.mono fun h => ⟨sub_pos.mpr h.2.2, le_rfl⟩, Or.inl (fun n => ?_)⟩
    ugrow [t, pitch, f 1, f n]
  refine ⟨min u (d.hi - d.x 0), a, ?_, ?_, .inr ?_⟩
  · have c : Ev (min u (d.hi - d.x 0) = u ∨ min u (d.hi - d.x 0) = d.hi - d.x 0)
      := .of_forall (min_choice ..)
    rcases ev_or.mp c with c|c
    · ugrow [h, c, e, t]
    · ugrow [e, c, t]
  · filter_upwards [k, a.event] with j h e using
      ⟨lt_min h.1 (sub_pos.mpr e.2.2), min_le_right ..⟩
  · exact k.mono fun h y s e => (min_le_left ..).trans
      (le_sub_comm.mp (not_lt.mp fun hy => h.2 y s hy e))

section
omit [Zoom] [Depth] [Early] [Slow]
variable {y : V 4} {f : V 4 → ℝ}

lemma z_germ (c : ContinuousAt f y) (h : f y < 0) :
    (fun x => Real.smoothTransition (f x)) =ᶠ[𝓝 y] 0 :=
  (c.eventually (gt_mem_nhds h)).mono fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le

lemma o_germ (c : ContinuousAt f y) (h : 1 < f y) :
    (fun x => Real.smoothTransition (f x)) =ᶠ[𝓝 y] fun _ => 1 :=
  (c.eventually (lt_mem_nhds h)).mono fun _ hy => Real.smoothTransition.one_of_one_le hy.le

lemma nonneg (c : ContinuousAt f y) (h : y ∈ tsupport (fun x => Real.smoothTransition (f x))) :
    0 ≤ f y := not_lt.mp fun hy => notMem_tsupport_iff_eventuallyEq.mpr (z_germ c hy) h

lemma left_continuous (d : BeamPath) : Continuous (left d) := by unfold left; fun_prop

lemma right_continuous (d : BeamPath) (e : ℝ) : Continuous (right d e) := by unfold right; fun_prop
end

omit [Depth] [Slow] in
lemma transition {δ : Hy ℝ} {f : Hy (V 4 → ℝ)}
    (c : Ev (ContinuousAt f x))
    (h : Ev (f x ∈ Set.Icc 0 1) → Grade δ 1 f x) :
    Grade δ 1 (fun y => Real.smoothTransition (f y)) x := by
  by_cases z : Ev (f x < 0)
  · exact .of_zero ((c.and z).mono fun k => z_germ k.1 k.2)
  by_cases o : Ev (1 < f x)
  · exact (Grade.const (by ugrow [])).congr ((c.and o).mono fun k => o_germ k.1 k.2)
  have p : Ev (f x ∈ Set.Icc 0 1) := ev_and.mpr ⟨(ev_not.mpr z).mono not_lt.mp,
    (ev_not.mpr o).mono not_lt.mp⟩
  exact (h p).post_kept (.of_compact isCompact_Icc p)
    fun _ _ => Real.smoothTransition.contDiff.contDiffAt

namespace Schedule

variable (a : Schedule α d ε)
include a

omit [Early] [Slow] in
lemma x₀ : d.x 0 ≲[subp] 1 := base_time a.toInput

lemma lo : Ev (0 < -d.lo) ∧ 1 ≺[subp] (-d.lo) := by
  ugrow [pitch, a.past 1, a.x₀, show Ev (d.lo < d.x 0) from a.event.mono fun h => h.2.1]

lemma time_jet (t : OnTube d x) : Grade 1 1 (times d ε) x := by
  have lj : Grade 1 1 (fun y => Real.smoothTransition (left d y)) x := by
    apply transition (x := x) (f := left d)
      (.of_forall fun [_] => (left_continuous d).continuousAt)
    intro h
    change Ev (0 ≤ left d x ∧ left d x ≤ 1) at h
    unfold left at h
    unfold left
    simp only [div_eq_mul_inv]
    bjet [a.lo, h, t.radius, t.one.grade_id.apply 0]
  have rj : Grade 1 1 (fun y => Real.smoothTransition (Stop.right d ε y)) x := by
    apply transition (x := x) (f := Stop.right d ε)
      (.of_forall fun [_] => (right_continuous d ε).continuousAt)
    intro h
    change Ev (0 ≤ 4 * ((d.hi - x 0) / ε) - 1 ∧ 4 * ((d.hi - x 0) / ε) - 1 ≤ 1) at h
    unfold Stop.right
    simp only [div_eq_mul_inv]
    bjet [t.one.grade_id.apply 0, t.radius, h, a.margin]
  unfold times
  bjet [lj, rj]

lemma flat_times (l : x 0 ≺[subp] -d.lo)
    (p : Ev (3 * ε / 4 ≤ d.hi - x 0)) : Ev (times d ε =ᶠ[𝓝 x] (fun _ => 1)) := by
  have i : Ev (d.lo < 2 * x 0) := by ugrow [a.lo, l]
  filter_upwards [a.lo.1, i, p, a.gap] with j u i p g
  have ll : 1 < left d x := by
    unfold left; rw [← mul_div_assoc, lt_sub_iff_add_lt, lt_div_iff₀ u]; linarith
  have rr : 1 < right d ε x := by
    unfold right; rw [← mul_div_assoc, lt_sub_iff_add_lt, lt_div_iff₀ g.1]; linarith [g.1]
  filter_upwards [o_germ (left_continuous d).continuousAt ll,
    o_germ (right_continuous d ε).continuousAt rr] with y l r
  rw [times, l, r, mul_one]

lemma near_times (h : Ev (|x 0 - d.x 0| < width r)) : Ev (times d ε =ᶠ[𝓝 x] (fun _ => 1)) := by
  refine a.flat_times (by ugrow [h, a.lo, width_pitch, a.x₀]) ?_
  have e : Ev (x 0 - d.x 0 ≤ ε / 4) := by ugrow [a.margin, a.gap, h, width_pitch]
  filter_upwards [e, a.gap] with j e g
  linarith [g.2]

lemma interior (t : OnTube d x) (v : Ev (x ∈ region α)) :
    Ev (times d ε =ᶠ[𝓝 x] (fun _ => 1)) ∨ ∀ n : ℕ, (rad x)⁻¹ ≲[subp] r^n := by
  by_cases l : x 0 ≺[subp] -d.lo
  swap
  · exact Or.inr (fun n => by ugrow [a.past n, t.radius, a.lo, l])
  rcases a.quiet with f|q
  · by_cases u : x 0 ≺[subp] ε
    · refine .inl (a.flat_times l ?_)
      have e : Ev (x 0 - d.x 0 ≤ ε / 4) := by ugrow [a.x₀, pitch, a.gap, u, f 1]
      filter_upwards [e, a.gap] with j e g
      linarith [g.2]
    exact Or.inr (fun n => by ugrow [t.radius, f n, a.gap, u])
  · refine .inl (a.flat_times l ?_)
    filter_upwards [t.tube, v, q, a.gap] with j t v q g
    linarith [q _ t v, g.1]

lemma interval (h : Ev (x ∈ tsupport (mask d ε r))) : Ev (x 0 ∈ d.interval) := by
  filter_upwards [h, a.gap, a.lo.1] with j h g u
  have k : x ∈ tsupport (times d ε) := tsupport_mul_subset_left h
  have l := nonneg (left_continuous d).continuousAt (tsupport_mul_subset_left k)
  have b := nonneg (right_continuous d ε).continuousAt (tsupport_mul_subset_right k)
  rw [left, ← mul_div_assoc, le_sub_iff_add_le, le_div_iff₀ u] at l
  rw [right, ← mul_div_assoc, le_sub_iff_add_le, le_div_iff₀ g.1] at b
  exact ⟨by linarith, by linarith [g.1]⟩
end Schedule

omit [Early] [Slow] in
lemma cut_cont (a : Input d) (t : Ev (x 0 ∈ d.interval)) : Ev (ContinuousAt (radialCut d r) x) := by
  filter_upwards [t, a.ctr_mem t, a.through] with j t k h
  have c : ContinuousAt d.center (x 0) := (h _ t).lives.base_deriv.continuousAt
  have z : ContinuousAt (fun y => d.center (y 0)) x := c.comp (f := fun y : V 4 => y 0)
    (continuous_apply 0).continuousAt
  exact continuousAt_const.sub
    ((((continuous_rad.continuousAt.comp (continuousAt_id.sub z)).pow 2).div
    ((continuous_rad.continuousAt.comp z).pow 2)
    (pow_ne_zero _ (rad_pos_iff.mpr k).ne')).div_const _)

omit [Zoom] [Depth] [Early] [Slow] in
lemma rad_dist (x y : Hy (V 4)) : Ev
    (0 ≤ dist x y ∧ dist x y ≤ rad (x - y) ∧ rad (x - y) ≤ Real.sqrt (4 : ℕ) * dist x y) :=
  .of_forall (by intro; rw [dist_eq_norm]; exact ⟨norm_nonneg _, norm_le_rad _, rad_le _⟩)

def rim (r : ℝ) := r ^ (0.49995 : ℝ)

lemma Schedule.support (a : Schedule α d ε) (h : Ev (x ∈ tsupport (mask d ε r))) :
    Ev (x ∈ d.tube (rim r)) := by
  let t := a.interval h
  have b : Ev (rad (x - d.center (x 0)) ^ 2 / rad (d.center (x 0)) ^ 2 / (belt r) ^ 2 ≤ 2) := by
    filter_upwards [cut_cont a.toInput t, h] with j c h
    exact sub_nonneg.mp (nonneg c (tsupport_mul_subset_right h))
  unfold belt at b
  refine ev_and.mpr ⟨t, ?_⟩
  unfold rim; ugrow [b, pitch, rad_dist x (d.center (x 0)), (a.toInput.ctr t).pos]

def heart (r : ℝ) := r ^ (0.49996 : ℝ)

abbrev Core (d : Hy BeamPath) (x : Hy (V 4)) := Ev (x ∈ d.tube (heart r))

omit [Early] [Slow] in
lemma onTube (a : Input d) {w : Hy ℝ} (t : Ev (x ∈ d.tube w))
    (le : Ev (w ≤ width r)) : OnTube d x :=
  ⟨a, (t.and le).mono fun h => tube_mono d h.2 h.1⟩

lemma Core.tube (a : Input d) (k : Core d x) : OnTube d x :=
  onTube a k (by unfold heart width; ugrow [pitch])

lemma Schedule.tube (a : Schedule α d ε) (h : Ev (x ∈ tsupport (mask d ε r))) : OnTube d x :=
  onTube a.toInput (a.support h) (by unfold rim width; ugrow [pitch])

omit [Early] [Slow] in
lemma Core.edge (k : Core d x) :
    Ev (dist x (d.center (x 0)) < r ^ (0.49996 : ℝ) * rad (d.center (x 0))) :=
  k.mono fun h => h.2

lemma Core.germ (a : Input d) (k : Core d x) :
    Ev (across d r =ᶠ[𝓝 x] fun _ => 1) := by
  let t := k.tube a
  have l : Ev (rad (x - d.center (x 0)) ^ 2 / rad (d.center (x 0)) ^ 2 / (belt r) ^ 2 < 1) := by
    unfold belt; ugrow [k.edge, pitch, rad_dist x (d.center (x 0))]
  filter_upwards [cut_cont a t.time, l] with j c l
  exact o_germ c (by unfold radialCut; linarith)

lemma tail (p : PhaseSpec d φ) (t : OnTube d x) (k : ¬Core d x) :
    TinyJet (fun y => cis r (φ y)) x := by
  have b : Ev (r ^ (0.49996 : ℝ) * rad (d.center (x 0)) ≤ dist x (d.center (x 0))) :=
    ((ev_not.mpr k).and t.time).mono fun h => not_lt.mp fun e => h.1 ⟨h.2, e⟩
  exact p.tail t (by ugrow [b, pitch, t.near_rad.2, (t.data.ctr t.time).pos])

lemma across_jet [Flight.TrailTheory] (t : OnTube d x) : Grade r 1 (across d r) x := by
  apply transition (cut_cont t.data t.time)
  intro h
  have g : Grade 1 ((belt r) ^ 2)⁻¹ (radialCut d r) x := by
    have e : Ev ((d.center ((x + (1 * rad x) • (0 : V 4)) 0) ⬝ᵥ d.center ((x + (1 * rad x) •
      (0 : V 4)) 0)) = rad (d.center (x 0)) ^ 2) := .of_forall (by simp [rad_sq])
    unfold radialCut
    simp only [rad_sq, div_eq_mul_inv, belt]
    bjet [e, t.local_jets.1, t.one.grade_id, t.near_rad.2, t.pos, pitch]
  apply g.gain t.one (.r_small t.mem)
  · ugrow [pitch]
  · unfold belt; ugrow [pitch]
  · change Ev (0 ≤ radialCut d r x ∧ radialCut d r x ≤ 1) at h
    ugrow [h]

/-- Beam after pinning and cutting off at time endpoints, still viewed
only on its tube. -/
structure PrePacket (α : Hy ℝ) (d : Hy BeamPath) (φ : Hy (V 4 → ℂ)) (A : Hy CField) : Prop where
  phase : PhaseSpec d φ
  amp : AmplitudeSpec d A
  eikonal {x : Hy (V 4)} : OnTube d x → TinyJet (eik d.g φ) x
  axial {x : Hy (V 4)} : OnTube d x → Ev (cx (axial (d.L x)) *ᵥ A x = 0)
  residual {x : Hy (V 4)} : OnTube d x → Ev (x ∈ region α) →
    TinyJet (gravC d.g (wave r φ A)) x

namespace Schedule

variable (a : Schedule α d ε) (h : BeamSpec d φ A)

def start (d : BeamPath) (ε : ℝ) (φ : V 4 → ℂ) (A : CField) : CField :=
  fun y => times d ε y • pinned d φ A y

include a h

lemma amp : AmplitudeSpec d (start d ε φ A) where
  slow t := by
    unfold start
    bjet [a.time_jet ⟨a.toInput, t⟩, (h.pin_amp a.toInput).slow t]
  event := by
    have l := a.near_times (x := d.x) (by simpa using width_pitch.1)
    have e : Ev (start d ε φ A d.x = pinned d φ A d.x) :=
      l.mono fun k => by rw [start, k.eq_of_nhds, one_smul]
    have b : Ev (start d ε φ A d.x - d.H = pinned d φ A d.x - d.H) := e.mono fun k => by rw [k]
    vgrow [b, (h.pin_amp a.toInput).event]

lemma pre [GeometryAPI] [Gravity.API] : PrePacket α d φ (start d ε φ A) where
  phase := h.phase
  amp := a.amp h
  eikonal t := h.eikonal t.tube
  axial t := (h.pin_axial t).mono fun k => by rw [start, mulVec_smul, k, smul_zero]
  residual {x} t v := by
    rcases a.interior t v with l|l
    · have vac : Ev (grav d.g =ᶠ[𝓝 x] 0) := by
        filter_upwards [v, a.vac] with j v h
        filter_upwards [isOpen_region.mem_nhds v] with y hy using h y hy
      refine (h.pin_residual t vac).congr ?_
      filter_upwards [l] with j k
      filter_upwards [k.eventuallyEq_nhds] with y e
      apply gravC_congr
      filter_upwards [e] with z ez
      simp [wave, start, ez]
    · have i : TinyJet (start d ε φ A) x := fun n => ((a.amp h).slow t.tube).mono (l n)
      exact (i.wave (h.phase.slow t.tube) t.mem (h.phase.im_pos t)).grav t.mem t.data.bg

end Schedule

def meso (r : ℝ) := r ^ (0.5001 : ℝ)

lemma meso_scale (hx : Ev (x ∈ X)) : Scale (meso r) x :=
  ⟨by unfold meso; ugrow [pitch], by unfold meso; ugrow [pitch], hx⟩

lemma wave_meso {B : Hy ℝ} (p : PhaseSpec d φ) (t : OnTube d x)
    (k : Core d x) (ha : Grade 1 B A x) :
    Grade (meso r) B (demod r φ (wave r φ A)) x := by
  have u := meso_scale t.mem
  have g := p.gaussian t u (η := r ^ (0.49996 : ℝ)) (by unfold meso; ugrow [pitch])
    (by unfold meso; ugrow [pitch]) (by ugrow [k.edge, rad_dist x (d.center (x 0)), t.near_rad.2])
  simp only [demod, ← wave_add_wave]
  change Grade _ _ (fun y => cis r (- ((φ y).re : ℂ) + φ y) • A y) x
  simp_rw [← sub_eq_neg_add]
  bjet [g, ha.shrink t.one u.bound]

def clip (r : ℝ) (d : BeamPath) (φ : V 4 → ℂ) (A : CField) : CField :=
  fun y => across d r y • wave r φ A y

namespace PrePacket

variable (p : PrePacket α d φ A)

lemma on_core (a : Input d) (k : Core d x) :
    Ev (clip r d φ A =ᶠ[𝓝 x] wave r φ A) :=
  (k.germ a).mono fun e => e.mono fun _ h => by rw [clip, h, one_smul]

include p

lemma wave_tiny (t : OnTube d x) (k : ¬Core d x) : TinyJet (wave r φ A) x := by
  intro n
  change Grade _ _ (fun y => cis r (φ y) • A y) x
  bjet [tail p.phase t k n, t.amp_jet p.amp]

variable [Flight.TrailTheory]

lemma clip_tiny (t : OnTube d x) (k : ¬Core d x) : TinyJet (clip r d φ A) x := by
  refine TinyJet.of_r t.mem fun j => ?_
  unfold clip
  bjet [(p.wave_tiny t k).small (.r_small t.mem) j, across_jet t]

lemma full (t : OnTube d x) : TinyJet (clip r d φ A - wave r φ A) x := by
  by_cases k : Core d x
  · apply TinyJet.of_zero
    exact (on_core (φ := φ) (A := A) t.data k).mono fun h => h.mono fun y e => by simp [e]
  exact (p.clip_tiny t k).sub (p.wave_tiny t k)

omit p [Flight.TrailTheory] in
lemma demod_tiny {v : Hy CField} (t : OnTube d x) (h : Grade 1 1 φ x) (k : TinyJet v x) :
    TinyJet (demod r φ v) x :=
  k.wave (by bjet [h]) t.mem (.of_forall (by simp))

lemma profile (t : OnTube d x) : Grade (meso r) 1 (demod r φ (clip r d φ A)) x := by
  by_cases k : Core d x
  · apply (wave_meso p.phase t k (t.amp_jet p.amp)).congr
    exact (on_core (φ := φ) (A := A) t.data k).mono fun h => h.mono fun y e => by simp [demod,
      wave, e]
  simpa using (demod_tiny t (p.phase.slow t.tube) (p.clip_tiny t k)).small (meso_scale t.mem) 0

lemma box_profile (t : OnTube d x) :
    Grade (meso r) r⁻¹ (demod r φ (box d.g (clip r d φ A))) x := by
  have h := p.phase.slow t.tube
  have a := t.amp_jet p.amp
  by_cases k : Core d x
  · let w : Hy CField :=
      fun y => slope r ^ 2 • eik d.g φ y • A y + slope r • boxTransport d.g φ A y + box d.g A y
    have e := p.eikonal t 1
    simp only [pow_one] at e
    have g : Grade 1 r⁻¹ w x := by
      simp only [w, slope, div_eq_mul_inv, ← Complex.ofReal_inv]
      bjet [grade_boxTransport t.one t.data.bg h a, grade_box t.one t.data.bg a, e, a, pitch]
    apply (wave_meso p.phase t k g).congr
    filter_upwards [t.mem, h.cd t.one 2, a.cd t.one 2, on_core (φ := φ)
      (A := A) t.data k] with j m h a e
    filter_upwards [isOpen_X.mem_nhds m, h.eventually (by decide),
      a.eventually (by decide), e.eventuallyEq_nhds] with y m h a e
    simp only [demod, wave_apply, box_congr _ e, box_wave m h a, w]
  have b : TinyJet (box d.g (clip r d φ A)) x :=
    fun n => by simpa using grade_box t.one t.data.bg (p.clip_tiny t k n)
  exact ((demod_tiny t h b).small (meso_scale t.mem) 0).mono (by ugrow [pitch])

lemma clip_jet (t : OnTube d x) : Grade r 1 (clip r d φ A) x := by
  have a : Grade r 1 A x := (t.amp_jet p.amp).shrink t.one (by ugrow [pitch])
  unfold clip
  bjet [across_jet t, grade_wave (p.phase.slow t.tube) t.mem (p.phase.im_pos t) a]

lemma clip_residual [Gravity.API] (t : OnTube d x) (v : Ev (x ∈ region α)) :
    TinyJet (gravC d.g (clip r d φ A)) x := by
  by_cases k : Core d x
  · exact (p.residual t v).congr ((on_core (φ := φ) (A := A) t.data k).mono fun e =>
      e.eventuallyEq_nhds.mono fun y h => gravC_congr _ h)
  exact (p.clip_tiny t k).grav t.mem t.data.bg
end PrePacket
end Stop

section
omit [Zoom] [Depth] [Early] [Slow]
variable {x : V 4} {g : Fabric} {v : CField} {φ : V 4 → ℂ} {r : ℝ}

lemma wave_off (e : v =ᶠ[𝓝 x] 0) : wave r φ v =ᶠ[𝓝 x] 0 :=
  e.mono fun y h => by simp [wave, h]

lemma box_off (e : v =ᶠ[𝓝 x] 0) : box g v =ᶠ[𝓝 x] 0 :=
  e.eventuallyEq_nhds.mono fun y h => by
    have m : rj2 (0 : CField) y = 0 := by
      have s : ContDiffAt ℝ 2 (0 : CField) y := contDiffAt_const
      have e : rj2 (0 + 0 : CField) y = rj2 (0 : CField) y + rj2 0 y := rj2_add s s
      simpa using e.symm
    rw [box_congr g h]
    simp [box_expand, D2, m]

lemma gravC_off (e : v =ᶠ[𝓝 x] 0) : gravC g v =ᶠ[𝓝 x] 0 :=
  e.eventuallyEq_nhds.mono fun y h => by rw [gravC_congr g h, gravC_zero]

end

namespace Stop

variable {α ε : Hy ℝ}

lemma PrePacket.packet [Gravity.API] [Flight.TrailTheory] (a : Input d) (p : PrePacket α d φ A)
    (b : Ev (tsupport (clip r d φ A) ⊆ d.tube (rim r))) :
    PacketSpec α d φ A (clip r d φ A) := by
  have cases (x : Hy (V 4)) : OnTube d x ∨ Ev (clip r d φ A =ᶠ[𝓝 x] 0) := by
    by_cases k : Ev (x ∈ tsupport (clip r d φ A))
    · exact .inl (onTube a ((b.and k).mono fun h => h.1 h.2) (by unfold width rim; ugrow [pitch]))
    exact .inr ((ev_not.mpr k).mono notMem_tsupport_iff_eventuallyEq.mp)
  refine ⟨p.phase, p.amp, ?_, fun h => p.full ⟨a, (ev_and.mp h).1⟩, b, ?_, ?_, ?_, ?_, ?_⟩
  · exact ev_forall.mpr fun _ => ev_imp.mpr fun h =>
      (on_core a (ev_and.mp h).1).mono EventuallyEq.eq_of_nhds
  · refine ev_forall.mpr fun x => ?_
    rcases cases x with k|k
    · exact (p.axial k).mono fun h => by rw [clip, mulVec_smul,
        wave, mulVec_smul, h, smul_zero, smul_zero]
    · exact k.mono fun e => by rw [e.eq_of_nhds, Pi.zero_apply, mulVec_zero]
  · exact fun {x} _ => (cases x).elim p.profile fun e => .of_zero (e.mono wave_off)
  · exact fun {x} _ => (cases x).elim p.box_profile fun e => .of_zero
      (e.mono fun h => wave_off (box_off h))
  · exact fun {x} _ => (cases x).elim p.clip_jet Grade.of_zero
  · exact fun {x} v => (cases x).elim (fun k => p.clip_residual k v)
      fun e => .of_zero (e.mono gravC_off)

lemma Schedule.clip_support (a : Schedule α d ε) :
    Ev (tsupport (clip r d φ (Schedule.start d ε φ A)) ⊆ d.tube (rim r)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun h => a.support (h.mono fun h => ?_)
  have e : clip r d φ (Schedule.start d ε φ A) =
    fun y => mask d ε r y • wave r φ (pinned d φ A) y := by
      funext y
      rw [clip, mask, wave_apply, wave_apply, Schedule.start,
        smul_comm (cis ..) (times ..), mul_comm, mul_smul]
  rw [e] at h
  exact tsupport_smul_subset_left _ _ h

end Stop

omit [Zoom] [Depth] [Early] [Slow] in
theorem makePacketAPI [Gravity.API] [GeometryAPI] [Flight.TrailTheory] [BeamAPI] : PacketAPI where
  make p := by
    obtain ⟨ε, a⟩ := Stop.schedule p
    obtain ⟨φ, A, h⟩ := BeamAPI.make p.toInput
    exact ⟨_, _, _, (a.pre h).packet p.toInput a.clip_support⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Probe.Gaussian.makePacketAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

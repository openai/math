module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.Plan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console.VICoreSegmentCalculus

/-!
# Stronger sensor estimates in the camera

We already have Lipschitz sensor response and quadratic Taylor error;
to handle *differences* of Taylor errors, use expansion about a variable
base point and polarization (scaling up a small difference direction).
Use separately that the parameter is affine in the scalar.

Main result: `feedback`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment

set_option autoImplicit false

noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.PDE SmoothBranching.Interior SmoothBranching.Interior.Nonlinear
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

local notation "X" => V 4
local notation "Z" => V 10
local notation "Field" => X → Z

open SmoothBranching.Interior.Console (Hit)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Focus on one cycle. The tangent at any small field has a quadratic error. -/
structure Rule (s : Plant P) (i : ℕ) (r C : ℝ)
    (t : Field → Field → X → P) : Prop where
  margin : 0 < s.o
  period : 4*s.o < s.T
  radius : 0 < r
  pos : 0 < C
  reg : s.ParamRegular r i
  read : s.ReadingEst r s.j C i
  gain {w} : s.Small r 0 w → |s.gain i w| ≤ rate s
  affine (a w) :
    s.param i (a*r) w - s.param i 0 w = a • (s.param i r w - s.param i 0 w)
  add {v z} : Regular s.I v → Regular s.I z → ∀ x ∈ slab s.I,
    s.push i (v+z) x = s.push i v x + s.push i z x
  smul {z} : Regular s.I z → ∀ (a : ℝ), ∀ x ∈ slab s.I,
    s.push i (a • z) x = a • s.push i z x
  t_smul {v z} : s.Small r 0 v → Regular s.I z → ∀ (a : ℝ), ∀ x ∈ slab s.I,
    t v (a • z) x = a • t v z x
  t_cd (v z) : ContDiff ℝ ∞ (t v z)
  error {v z d} : s.Small r 0 v → s.Small r 0 (v+z) → s.Small d 0 z →
    ∀ x ∈ slab s.I,
      jnorm s.j (s.param i 0 (v+z) - s.param i 0 v - t v z) x ≤ C*d^2

namespace Rule
variable {s : Plant P} {i : ℕ} {r C : ℝ} {t : Field → Field → X → P}
  {w v z : Field} {l m d δ : ℝ} {x : X}
  (h : Rule s i r C t)
include h

lemma cd (hw : s.Small r l w) (hx : x ∈ slab s.I) :
    ContDiffAt ℝ s.j (s.param i l w) x :=
  (h.reg.param hw).cd s.isOpen_I hx

lemma quad (hw : s.Small d 0 w) (dr : d ≤ r) (hx : x ∈ slab s.I) :
    Hit s.j x (s.param i 0 w - s.base i - s.push i w) (C*d^2) :=
  ⟨((h.cd (small_mono hw dr) hx).sub (h.cd (small_zero h.radius.le) hx)).sub
      ((h.reg.push hw.reg).cd s.isOpen_I hx),
    h.read.quadratic dr hw _ hx⟩

lemma coarse (hv : s.Small d 0 v) (hz : Regular s.I z) (hw : s.Small (2*d) 0 (v+z))
    (dr : d ≤ r) (dr' : 2*d ≤ r) (hx : x ∈ slab s.I) :
    Hit s.j x (s.param i 0 (v+z) - s.param i 0 v - s.push i z) (5*C*d^2) := by
  have hq := (h.quad hw dr' hx).sub (h.quad hv dr hx)
  refine (hq.mono (le_of_eq (by ring))).congr ?_
  filter_upwards [(isOpen_slab s.isOpen_I).mem_nhds hx] with y hy
  simp only [Pi.sub_apply, h.add hv.reg hz y hy]
  abel

lemma local_error (hv : s.Small r 0 v) (hw : s.Small r 0 (v+z)) (hz : s.Small δ 0 z)
    (hx : x ∈ slab s.I) :
    Hit s.j x (s.param i 0 (v+z) - s.param i 0 v - t v z) (C*δ^2) :=
  ⟨((h.cd hw hx).sub (h.cd hv hx)).sub
      ((h.t_cd ..).of_le toInfty).contDiffAt,
    h.error hv hw hz _ hx⟩

/-- At test scale `d` compare tangents at `0` and `v` via three Taylor expansions. -/
lemma compare (hv : s.Small d 0 v) (hz : s.Small d 0 z)
    (dr : d ≤ r) (dr' : 2*d ≤ r) (hx : x ∈ slab s.I) :
    Hit s.j x (t v z - s.push i z) (6*C*d^2) := by
  have hw : s.Small (2*d) 0 (v+z) := by
    rw [two_mul]
    refine ⟨hv.reg.add hz.reg, fun y hy => ?_, ?_⟩
    · have hy' := slab_mono (s.J_sub h.margin) hy
      exact Hit.add ⟨hv.reg.cd s.isOpen_I hy', hv.jet _ hy⟩
        ⟨hz.reg.cd s.isOpen_I hy', hz.jet _ hy⟩ |>.2
    · exact hv.lam.trans (le_add_of_nonneg_right ((abs_nonneg _).trans hv.lam))
  have q := (h.coarse hv hz.reg hw dr dr' hx).sub
    (h.local_error (small_mono hv dr) (small_mono hw dr') hz hx)
  rw [sub_sub_sub_cancel_left] at q
  exact q.mono (le_of_eq (by ring))

/-- Compare at a smaller scale by rescaling the direction. -/
lemma compare_small (hv : s.Small d 0 v) (hz : s.Small δ 0 z)
    (dp : 0 < d) (hp : 0 < δ) (dr : d ≤ r) (dr' : 2*d ≤ r) (hx : x ∈ slab s.I) :
    Hit s.j x (t v z - s.push i z) (6*C*d*δ) := by
  let a := d/δ
  have ap : 0 < a := div_pos dp hp
  have cancel : a * δ = d := div_mul_cancel₀ _ hp.ne'
  have hz' : s.Small d 0 (a • z) := by
    refine ⟨hz.reg.const_smul a, fun y hy => ?_, hv.lam⟩
    have hz₀ : Hit 1 y z δ :=
      ⟨hz.reg.cd s.isOpen_I (slab_mono (s.J_sub h.margin) hy), hz.jet y hy⟩
    exact (hz₀.smul a).2.trans (le_of_eq (by rw [abs_of_pos ap, cancel]))
  have q := (h.compare hv hz' dr dr' hx).smul a⁻¹
  have b : |a⁻¹| * (6*C*d^2) = 6*C*d*δ := by
    rw [abs_of_pos (inv_pos.mpr ap), inv_mul_eq_iff_eq_mul₀ ap.ne', ← cancel]
    ring
  refine (q.mono b.le).congr ?_
  filter_upwards [(isOpen_slab s.isOpen_I).mem_nhds hx] with y hy
  simp only [Pi.smul_apply, Pi.sub_apply, h.t_smul (small_mono hv dr) hz.reg a y hy,
    h.smul hz.reg a y hy, ← smul_sub, inv_smul_smul₀ ap.ne']

lemma unmarked (hv : s.Small d 0 v) (hw : s.Small d 0 (v+z)) (hz : s.Small δ 0 z)
    (dp : 0 < d) (hp : 0 < δ) (dr : d ≤ r) (dr' : 2*d ≤ r) (hx : x ∈ slab s.I) :
    Hit s.j x (s.param i 0 (v+z) - s.param i 0 v - s.push i z) (7*C*d*δ) := by
  have cp := h.pos
  rcases le_total d δ with hd | hd
  · have ds : d ≤ 2*d := by rw [two_mul]; exact le_add_of_nonneg_right dp.le
    refine (h.coarse hv hz.reg (small_mono hw ds) dr dr' hx).mono ?_
    rw [pow_two, ← mul_assoc]
    gcongr
    norm_num
  · have q := (h.local_error (small_mono hv dr) (small_mono hw dr) hz hx).add
      (h.compare_small hv hz dp hp dr dr' hx)
    rw [sub_add_sub_cancel] at q
    refine q.mono ?_
    calc
      _ ≤ C*(d*δ) + 6*C*d*δ := by rw [pow_two]; gcongr
      _ = _ := by ring

lemma delay (hw : s.Small r l w) (hv : s.Small r m v)
    (hl : |l-m| ≤ δ) (diff : ∀ y ∈ slab s.J, jnorm 1 (w-v) y ≤ δ) (hx : x ∈ slab s.I) :
    Hit s.j x (s.param i l w - s.param i m v) (C*δ) :=
  ⟨(h.cd hw hx).sub (h.cd hv hx), delay_end h.margin h.period h.read hw hv hl diff x hx⟩

lemma mark (hw : s.Small r 0 w) (hv : s.Small r 0 v) (hm : |m| ≤ d) (hp : 0 < δ)
    (diff : ∀ y ∈ slab s.J, jnorm 1 (w-v) y ≤ δ) (hx : x ∈ slab s.I) :
    Hit s.j x (s.param i m w - s.param i m v - (s.param i 0 w - s.param i 0 v))
      (d/r * (C*δ + C*δ)) := by
  have bump {u} (hu : s.Small r 0 u) : s.Small r r u :=
    ⟨hu.reg, hu.jet, (abs_of_pos h.radius).le⟩
  have sub (l : ℝ) : |l-l| ≤ δ := by rw [sub_self, abs_zero]; exact hp.le
  have q := ((h.delay (bump hw) (bump hv) (sub _) diff hx).sub
    (h.delay hw hv (sub _) diff hx)).smul (m/r)
  have e (u) := h.affine (m/r) u
  simp only [div_mul_cancel₀ _ h.radius.ne'] at e
  rw [sub_sub_sub_comm, e w, e v, ← smul_sub, sub_sub_sub_comm]
  refine q.mono (mul_le_mul_of_nonneg_right ?_ (add_nonneg
    (mul_pos h.pos hp).le (mul_pos h.pos hp).le))
  rw [abs_div, abs_of_pos h.radius]
  exact div_le_div_of_nonneg_right hm h.radius.le

lemma feedback : Feedback s i r ((8 + 2/r) * C) where
  gain := h.gain
  cross {w v l m d δ} hw hv dp dr' hp diff hl x hx := by
    have dr : d ≤ r := le_trans (by rw [two_mul]; exact le_add_of_nonneg_right dp.le) dr'
    have vw : s.Small d 0 (v+(w-v)) := by rw [add_sub_cancel]; exact small_drop hw
    have dz : s.Small δ 0 (w-v) := ⟨hw.reg.sub hv.reg, diff, abs_zero.trans_le hp.le⟩
    have q := h.unmarked (small_drop hv) vw dz dp hp dr dr' hx
    rw [add_sub_cancel] at q
    have w' := small_mono hw dr
    have v' := small_mono hv dr
    have q' := (h.mark (small_drop w') (small_drop v') hv.lam hp diff hx).add q
    rw [sub_add_sub_cancel] at q'
    have q'' := (h.delay w' ⟨w'.reg, w'.jet, v'.lam⟩ hl (by
      rw [sub_self]
      exact fun _ _ => jnorm_zero_fun.trans_le (mul_pos dp hp).le) hx).add q'
    rw [← add_sub_assoc, sub_add_sub_cancel] at q''
    exact q''.2.trans (le_of_eq (by ring))

end Rule

variable {b : Book} {c : Camera} {i : ℕ}

lemma affine (q : Camera.Keys) (r a : ℝ) (w : Field) :
    (c.rig q).param i (a*r) w - (c.rig q).param i 0 w =
      a • ((c.rig q).param i r w - (c.rig q).param i 0 w) := by
  funext x
  have eq (l) : ((c.rig q).param i l w - (c.rig q).param i 0 w) x =
      (marker (c.pot i l w (x 0)), 0) := by
    rw [Pi.sub_apply, Camera.param_zero]
    exact Prod.ext (add_sub_cancel_left _ _) (sub_self _)
  rw [Pi.smul_apply, eq, eq]
  refine Prod.ext ?_ (smul_zero a).symm
  simp [marker, Camera.pot, Console.ker, mul_assoc]

public lemma feedback (h : b.Ok c.toConsole) (e : c.Exposed b.toStockroom i)
    (q : Camera.Keys) :
    Feedback (c.rig q) i b.r ((8 + 2/b.r) * b.readingCost q.j) :=
  Rule.feedback (t := c.tangent i) {
    margin := h.pos
    period := h.toTiming.period
    radius := h.rpos
    pos := h.reading_pos _
    reg := Camera.param_reg h.toCabinet q e.warm _
    read := h.estimates e q _
    gain := h.gain_bound e q
    affine := affine q b.r
    add := fun hv hz _ hx => h.push_add e q hv hz hx
    smul := fun hz a _ hx => h.push_smul e q hz a hx
    t_smul := fun hv hz a _ hx => h.tangent_smul e q hv hz a hx
    t_cd := h.tangent_cd
    error := fun hv hw hz _ hx =>
      (h.tangent_error e q q.j hv hw hz hx).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (h.pot_pos _).le) (sq_nonneg _))
  }

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment

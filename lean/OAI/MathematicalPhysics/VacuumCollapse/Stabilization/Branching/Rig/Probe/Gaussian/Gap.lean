module
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Replay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorDilation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Gap on pair encounters

At an encounter the carrier slopes correspond to approximately null directions.
If nearly resonating they'd give nearly parallel directions there. We transport
this closeness back to one of the probing events, contradicting clearance or
distinct launch directions.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Carrier Branching.Rig.Flight SmoothBranching.Rig.Flight
local notation "G" => Ten ℝ
def normForm (g : G) (z : V 4) := quadChar g z
def height (g : G) (z : V 4) := -((mat g)⁻¹ *ᵥ z) 0

section
open SmoothBranching.Extensions
variable (g : G) (z w : V 4)

def barrier (g : G) (z : V 4) := |normForm g z| + height g z ^2

lemma normForm_scale (t : ℝ) : normForm g (t • z)= t ^ 2 * normForm g z := by
  simp only [normForm, quadChar, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
lemma height_scale (t : ℝ) : height g (t • z) = t * height g z := by simp [height, mulVec_smul]
lemma barrier_scale (t : ℝ) : barrier g (t • z)= t ^ 2 * barrier g z := by
  rw [barrier, barrier, normForm_scale, height_scale, abs_mul, abs_sq]; ring

lemma barrier_pos (hg : Sliced (mat g)) (h : z ≠ 0) : 0 < barrier g z := by
  by_cases q : normForm g z = 0
  · have m : height g z ≠ 0 := by
      intro e
      have k := neg_eq_zero.mp e
      have p := hg.sp_ne_zero_of_null q h
      have r := (wav_spec hg p).neg
      rw [wav_eq, hg.minCov_sp_of_null q k.le, k] at r; exact lt_irrefl _ r
    unfold barrier; positivity
  unfold barrier; positivity

lemma barrier_cont (hg : Sliced (mat g)) :
    ContinuousAt (fun a : G×V 4 => barrier a.1 a.2) (g, z) := by
  have m : ContinuousAt (fun a : G×V 4 => (mat a.1)⁻¹ *ᵥ a.2) (g, z) :=
    ((mat.continuous.continuousAt.comp (show ContinuousAt Prod.fst (g, z)
      from continuousAt_fst)).matrix_inv hg.det_ne).matrix_mulVec continuousAt_snd
  exact (continuousAt_snd.dotProduct m).abs.add
    (((continuous_apply 0).continuousAt.comp m).neg.pow _)

lemma normForm_difference (a b t : ℝ) :
    (a * b) * normForm g (t • w - z) =
    (a * b + t * a ^ 2) * normForm g z + (a * b * t ^ 2 + t * b ^ 2) * normForm g w -
    t * normForm g (a • z + b • w) := by
  simp only [normForm, quadChar, mulVec_smul, mulVec_add,
    mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma height_difference (h : height g w ≠ 0) : height g
    ((height g z / height g w) • w - z) = 0 := by
  rw [show height g ((height g z / height g w) • w - z) = height g
    ((height g z / height g w) • w) - height g z by
    simp [height, mulVec_sub]; abel, height_scale, div_mul_cancel₀ _ h, sub_self]
end

section
variable [Zoom] [Early] {g : Hy G} {z w : Hy (V 4)}

abbrev Nice (g : Hy G) := Kept g (fun a => Sliced (mat a))

lemma barrier_est (hg : Nice g) (z : Hy (V 4)) : ‖z‖ ^ 2 ≲[subp] barrier g z := by
  by_cases e : Ev (‖z‖ = 0)
  · ugrow [e]
  let u : Hy (V 4) := ‖z‖⁻¹ • z
  have m : Ev (‖u‖ = 1) := (ev_not.mpr e).mono fun k => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ k]
  have n : Kept u (fun a => ‖a‖ = 1) :=
    ⟨Metric.sphere 0 1, by ustd [], m.mono fun h => ⟨isCompact_sphere .., by simpa, by simp⟩⟩
  have p (g z) (h : Sliced (mat g)) (m : ‖z‖ = 1) := barrier_pos g z h (by rintro rfl; simp at m)
  have k : (barrier g u)⁻¹ ≲[mac] 1 := (hg.prodMk n).cost
    (f := fun a => (barrier a.1 a.2)⁻¹) (fun a h => (barrier_cont _ _ h.1).inv₀ (p _ _ h.1 h.2).ne')
  have pos : Ev (0 < barrier g u) := (hg.mem.and m).mono fun t => p _ _ t.1 t.2
  have r : Ev (barrier g u = (‖z‖⁻¹) ^ 2 * barrier g z) := .of_forall (barrier_scale ..)
  ugrow [k, pos, r, mac_subp, ev_not.mpr e]

structure Almost (g : Hy G) (z : Hy (V 4)) : Prop where
  form : normForm g z ≺[subp] 1
  pos : Ev (0 < height g z)
  size : height g z ≐[subp] 1

lemma almost_parallel (hg : Nice g) (l : Almost g z) (m : Almost g w)
    {a b : Hy ℝ} (ha : a ≐[subp] 1) (hb : b ≐[subp] 1)
    (e : normForm g (a • z + b • w) ≺[subp] 1) :
    ∃ t : Hy ℝ, Ev (0 < t) ∧ t ≐[subp] 1 ∧ ‖t • w - z‖ ≺[subp] 1 := by
  let t : Hy ℝ := height g z / height g w
  have k : t ≐[subp] 1 := by unfold t; ugrow [l.size, m.size]
  refine ⟨t, (l.pos.and m.pos).mono (fun h => div_pos h.1 h.2), k, ?_⟩
  have p : Ev (height g (t • w - z) = 0) := m.pos.mono fun h => height_difference _ _ _ h.ne'
  have q : a * b * normForm g (t • w - z) ≺[subp] 1 := by
    simp_rw [normForm_difference]; ugrow [ha, hb, k, l.form, m.form, e]
  have r := barrier_est hg (t • w - z)
  unfold barrier at r
  ugrow [r, p, q, ha, hb]

end

/-! ## Approximate directions read off the phase -/

def aim (v : Voice) (a : Recording) (y : V 4) :=
  v.freq⁻¹ • realPart (zeta a.φ y)

def centerAt (s : Scene) (v : Voice) (y : V 4) := point s v (y 0)
def momAt (s : Scene) (v : Voice) (y : V 4) := Flight.mom (met s.g) s.x v.p (y 0)
def radio (s : Scene) (v : Voice) (y : V 4) := rad (centerAt s v y) • momAt s v y

section
variable [Zoom] [Depth]

structure Signal (s : Hy Scene) (v : Hy Voice) (a : Hy Recording) (y : Hy (V 4)) : Prop
  extends Tape s v a where
  on : OnTube (line s v) y

namespace Signal
open scoped BJ

variable [Early] [Slow]
  {s : Hy Scene} {v : Hy Voice} {a : Hy Recording} {y : Hy (V 4)}
  (h : Signal s v a y)
include h

local notation "x" => centerAt s v y

omit [Slow] in
lemma freq : v.freq ≐[subp] 1 := h.mission.freq

lemma radial : rad y ≐ rad x := h.on.near_rad.2
lemma close : dist y x ≺[subp] rad x := h.on.close

lemma aim_jet : Grade 1 1 (aim v a) y := by
  unfold aim
  bjet [(grade_zeta h.on.one (h.played.phase.slow h.on.tube)).map realPart, h.freq]

lemma height_jet : Grade 1 1 (fun y => height (s.g y) (aim v a y)) y := by
  change Grade 1 1 (fun y => -((met s.g y)⁻¹ *ᵥ aim v a y) 0) y
  refine (Grade.apply ?_ 0).neg
  bjet [h.bg.grade_inv h.on.one, h.aim_jet]

lemma form_jet : Grade 1 1 (fun y => normForm (s.g y) (aim v a y)) y := by
  change Grade 1 1 (fun y => aim v a y ⬝ᵥ ((met s.g y)⁻¹ *ᵥ aim v a y)) y
  bjet [h.bg.grade_inv h.on.one, h.aim_jet]

lemma compare {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}
    (m : ∀ z : Hy (V 4), Signal s v a z → Grade 1 1 f z) :
    ‖f y - f x‖ ≺[subp] 1 := by
  have k := h.on.compare fun z e => m z ⟨h.toTape, e⟩
  change ‖f y - f x‖ ≲[subp] 1 / rad y * dist y x at k
  ugrow [k, h.close, h.radial]

omit [Early] [Slow] in
lemma aim_center :
    Ev (aim v a x = rad x • terminal (met s.g) s.x v.p (y 0)) := by
  filter_upwards [h.played.phase.zeta_center h.on.time, h.script] with _ e m
  rw [centerCov, BeamPath.terminal] at e
  change zeta _ x = cv (rad x • v.freq • terminal (met s.g) s.x v.p (y 0)) at e
  have l (z : V 4) : realPart (cv z) = z := rfl
  rw [aim, e, l,
    smul_comm (v.freq⁻¹), inv_smul_smul₀ m.freq]

omit [Early] [Slow] in
lemma radio_eq : Ev (sp (aim v a x) = radio s v y) :=
  h.aim_center.mono fun e => by rw [e, terminal, sp_smul, sp_wav]; rfl

variable [TrailTheory]

lemma arc : Arc (met s.g) s.x v.p (y 0) := h.mission.arc_on h.on.time

lemma center_mem : Ev (x ∈ X) := h.arc.reach.mono Reach.finish

lemma aim_spec : Ev (Wav (met s.g x) (aim v a x)) := by
  filter_upwards [h.aim_center, h.arc.reach, (h.bg.kept h.center_mem).mem] with _ e m g
  rw [e]
  exact (wav_spec g m.reverse.nonzero).smul (rad_pos_iff.mpr m.finish)

lemma aim_size : ‖aim v a x‖ ≐[subp] 1 := by
  have k : ‖terminal (met s.g) s.x v.p (y 0)‖ * rad x ≐[subp] 1 :=
    h.arc.terminal_size (h.bg.air.mono mac_subp)
  have e : Ev (‖aim v a x‖= ‖rad x‖ * ‖terminal (met s.g) s.x v.p (y 0)‖) :=
    h.aim_center.mono fun t => by rw [t, norm_smul]
  ugrow [k, e]

lemma almost : Almost (s.g y) (aim v a y) := by
  have k := barrier_est (h.bg.kept h.center_mem) (aim v a x)
  unfold barrier at k
  have m : Ev (normForm (s.g x) (aim v a x) = 0 ∧ 0 < height (s.g x) (aim v a x)) :=
    h.aim_spec.mono fun e => ⟨e.null, neg_pos.mpr e.neg⟩
  have z := h.compare fun _ k => k.height_jet
  constructor
  · ugrow [m, h.compare fun _ k => k.form_jet]
  · ugrow [k, m, z, h.aim_size]
  · ugrow [k, m, z, h.aim_size, h.height_jet.val]

variable {w : Hy Voice} {b : Hy Recording} {z : Hy (V 4)}
local notation "p" => centerAt s w z

lemma radio_parallel (t : Signal s w b z) (e : Ev (s.g z = s.g y))
    (q : normForm (s.g y) (v.freq • aim v a y + w.freq • aim w b z) ≺[subp] 1) :
    ∃ c : Hy ℝ, Ev (0 < c) ∧ ‖c • radio s w z - radio s v y‖ ≺[subp] 1 := by
  have k := t.almost
  have l : Almost (s.g y) (aim w b z) := by
    have m : Ev (normForm (s.g y) (aim w b z) = normForm (s.g z) (aim w b z) ∧
      height (s.g y) (aim w b z) = height (s.g z) (aim w b z)) :=
        e.mono fun e => by rw [e]; exact ⟨rfl, rfl⟩
    constructor <;> ugrow [m, k.form, k.pos, k.size]
  obtain ⟨c, j, size, r⟩ := almost_parallel (h.bg.kept h.on.mem) h.almost l h.freq t.freq q
  refine ⟨c, j, ?_⟩
  have m := h.compare fun _ k => k.aim_jet
  have n : ‖c • aim w b p - c • aim w b z‖ ≺[subp] 1 := by
    simp_rw [← smul_sub, norm_smul]
    have u : Ev (‖aim w b p - aim w b z‖ = ‖aim w b z - aim w b p‖) := .of_forall (norm_sub_rev ..)
    ugrow [u, size, t.compare fun _ k => k.aim_jet]
  have g := Hop.drift (Hop.drift m r (by ugrow [])) n (by ugrow [])
  have f : Ev (‖c • radio s w z - radio s v y‖ ≤ ‖c • aim w b p - aim v a x‖) := by
    filter_upwards [h.radio_eq, t.radio_eq] with _ h t
    rw [← h, ← t, ← sp_smul, ← sp_sub]; exact norm_sp_le _
  ugrow [g, f]

lemma parallel (t : Signal s w b z) (e : Ev (s.g z = s.g y))
    (q : normForm (s.g y) (v.freq • aim v a y + w.freq • aim w b z) ≺[subp] 1) :
    ∃ c : Hy ℝ, Ev (0 < c) ∧ ‖c • momAt s w z - momAt s v y‖ ≺[subp] (rad x)⁻¹ := by
  obtain ⟨k, j, l⟩ := h.radio_parallel t e q
  let c : Hy ℝ := (rad x)⁻¹ * (k * rad p)
  have m : Ev (0 < rad x) := h.center_mem.mono rad_pos_iff.mpr
  have n : Ev (0 < rad p) := t.center_mem.mono rad_pos_iff.mpr
  have r : Ev (‖rad x‖ * ‖c • momAt s w z - momAt s v y‖ = ‖k • radio s w z - radio s v y‖) := by
    filter_upwards [m] with _ m
    rw [← norm_smul, smul_sub, smul_smul, mul_inv_cancel_left₀ m.ne', ← smul_smul]; rfl
  exact ⟨c, by unfold c; ugrow [m, n, j], by ugrow [m, r, l]⟩

lemma backwards {z' : Hy (V 4)} {P : Hy (V 3)}
    (e : ‖z'-x‖ ≺[subp] rad x) (f : ‖P - momAt s v y‖ ≺[subp] (rad x)⁻¹) :
    dist (pos (met s.g) z' P (s.x 0)) s.x ≺[subp] rad s.x ∧
    ‖Flight.mom (met s.g) z' P (s.x 0) - v.p‖ ≺[subp] (rad s.x)⁻¹ := by
  have k : Hop subp (met s.g) x (momAt s v y) (s.x 0) := h.arc.reverse.toHop
  have m := k.follow_near e f (q' := s.x 0) (by ugrow [k.end_pos])
  have r : Ev (
    radius (met s.g) x (momAt s v y) (s.x 0) = rad s.x ∧
    ‖pos (met s.g) z' P (s.x 0) - pos (met s.g) x (momAt s v y) (s.x 0)‖ =
      dist (pos (met s.g) z' P (s.x 0)) s.x ∧
    ‖Flight.mom (met s.g) z' P (s.x 0) - Flight.mom (met s.g) x (momAt s v y) (s.x 0)‖ =
      ‖Flight.mom (met s.g) z' P (s.x 0) - v.p‖) := by
    filter_upwards [h.arc.reach] with _ t
    have a : pos (met s.g) x (momAt s v y) (s.x 0) = s.x := t.pos_back
    have b : Flight.mom (met s.g) x (momAt s v y) (s.x 0) = v.p := t.mom_back
    simp [radius, a, b, dist_eq_norm]
  ugrow [r, m]

omit [TrailTheory] in
lemma stored : rad y ≐[attic] 1 := by
  have k : y 0 ≲[attic] 1 := h.mission.archive h.on.time
  ugrow [k, h.on.radius, subp_attic]

end Signal
end

/-! ## Dilation and backward comparison -/

lemma echo_pos {g : Fabric} {j} (h : ∀ x, g (dy j x) = g x)
    (x : V 4) (P : V 3) (q : ℝ) :
    pos (met g) (dy j x) P (2 ^ j * q) = dy j (pos (met g) x P q) := by
  have m : Bichar.dilate (2 ^ j) (met g) = met g := by
    funext y
    change mat (g (dy j y)) = _
    rw [h]; rfl
  rw [pos, pos, dy, Pi.smul_apply, smul_eq_mul, sp_smul]
  have e : ((2 : ℝ) ^ j • sp x, P) = blow (2 ^ j) (sp x, P) := rfl
  rw [e, ray_dilate (by positivity), m, tx_blow]
  rfl

lemma dy_neg (j : ℤ) (x : V 4) : dy (-j) (dy j x) = x := by rw [← dy_add]; simp

lemma dy_dist (j : ℤ) (x y : V 4) : dist (dy j x) (dy j y) = 2 ^ j * dist x y := by
  simp [dist_eq_norm, dy, ← smul_sub, norm_smul]

section
variable [Zoom] [Depth]

/-- Both see a point, up to relative echo, and their phases nearly resonate. -/
structure Clash (s : Hy Scene) (v w : Hy Voice) (a b : Hy Recording)
  (y z : Hy (V 4)) (i : Hy ℤ) : Prop where
  l : Signal s v a y
  r : Signal s w b z
  meet : Ev (dy (i * s.p) y = z)
  tiny : normForm (s.g y) (v.freq • aim v a y + w.freq • aim w b z) ≺[subp] 1

namespace Clash

variable {s : Hy Scene} {v w : Hy Voice} {a b : Hy Recording}
  {y z : Hy (V 4)} {i : Hy ℤ} (h : Clash s v w a b y z i)
local notation "j" => (i * (s.p : ℤ))
local notation "d" => ((2 : ℝ) ^ j)
local notation "Y" => centerAt s v y
local notation "Z" => centerAt s w z
local notation "X₀" => dy (-j) Z
local notation "P" => momAt s w z

include h

lemma echo : Ev (∀ x, s.g (dy j x) = s.g x) := h.l.echo.mono fun t => t.int_mul i

lemma same : Ev (s.g z = s.g y) := by
  filter_upwards [h.echo, h.meet] with _ e k
  rw [← k, e]

lemma swap : Clash s w v b a z y (-i) := by
  refine ⟨h.r, h.l, h.meet.mono (fun k => by rw [neg_mul, ← k, dy_neg]), ?_⟩
  have k : Ev (normForm (s.g z) (w.freq • aim w b z + v.freq • aim v a y)=
    normForm (s.g y) (v.freq • aim v a y + w.freq • aim w b z)) :=
    h.same.mono fun e => by rw [e, add_comm]
  ugrow [k, h.tiny]

lemma scaling : Ev (rad z = d * rad y) := h.meet.mono fun e => by rw [← e, rad_dy]

omit h [Zoom] [Depth] in
lemma dpos (i : Hy ℤ) : Ev (0 < (2 : ℝ) ^ i) := .of_forall (by intro; positivity)

variable [Early] [Slow]

lemma factor : d ≐[attic] 1 := by ugrow [h.l.stored, h.r.stored, h.scaling]

lemma close : ‖X₀ - Y‖ ≺[subp] rad Y := by
  have e : Ev (‖X₀ - Y‖ ≤ dist y Y + d⁻¹ * dist z Z) := by
    filter_upwards [h.meet] with _ m
    have r := dist_triangle_left X₀ Y y
    have k := dy_dist (-j) z Z
    rw [_root_.zpow_neg, ← m, dy_neg, m] at k
    rw [← k, ← dist_eq_norm]
    exact r.trans_eq (add_comm ..)
  ugrow [e, h.l.close, h.l.radial, h.r.close, h.r.radial, h.scaling, dpos j]

variable [TrailTheory]

lemma return_trip :
    dist (pos (met s.g) X₀ P (s.x 0)) s.x ≺[subp] rad s.x ∧
    ∃ c : Hy ℝ, Ev (0 < c) ∧
      ‖c • Flight.mom (met s.g) X₀ P (s.x 0) - v.p‖ ≺[subp] (rad s.x)⁻¹ := by
  obtain ⟨c, k, f⟩ := h.l.parallel h.r h.same h.tiny
  have t := h.l.backwards h.close f
  have m : Ev (dist (pos (met s.g) X₀ (c • P) (s.x 0)) s.x =
    dist (pos (met s.g) X₀ P (s.x 0)) s.x ∧
    ‖Flight.mom (met s.g) X₀ (c • P) (s.x 0) - v.p‖=
    ‖c • Flight.mom (met s.g) X₀ P (s.x 0) - v.p‖) :=
    k.mono fun e => by rw [pos_smul e, mom_smul e]; exact ⟨rfl, rfl⟩
  exact ⟨by ugrow [m, t], c, k, by ugrow [m, t]⟩

lemma earlier (e : Ev (d * s.x 0 ≤ s.x 0)) : Ev (i = 0) := by
  let q : Hy ℝ := d * s.x 0
  have t : Ev (q ≤ (leg s w).hi) :=
    (e.and h.r.mission.hi_le).mono fun k => k.1.trans k.2
  have m : q ≲[attic] 1 := by
    have k : s.x 0 ≲[subp] 1 := cheap (by ustd [h.r.sceneStd])
    unfold q; ugrow [h.factor, k, subp_attic]
  by_contra n
  have g := h.r.separated t m (i := i) ((h.r.event.and (ev_not.mpr n)).mono Or.inr)
  have r : Ev (dist (dy j s.x) (point s w q)=
    d * dist (pos (met s.g) X₀ P (s.x 0)) s.x ∧ rad (dy j s.x) = d * rad s.x) := by
    filter_upwards [h.echo, h.r.arc.reach, h.r.mission.reach t] with _ a b c
    have k := echo_pos a X₀ P (s.x 0)
    rw [← dy_add, add_neg_cancel, dy_zero] at k
    have p : pos (met s.g) Z P q = point s w q := b.pos_go c
    rw [p] at k
    rw [k, dy_dist, dist_comm, rad_dy]; exact ⟨rfl, rfl⟩
  have k : dist (dy j s.x) (point s w q) ≺[subp] rad (dy j s.x) := by
    ugrow [r, h.return_trip.1, dpos j]
  exact k (by ugrow [g, rad_close (point s w q) (dy j s.x)])

lemma index : Ev (i = 0) := by
  by_cases e : Ev (d * s.x 0 ≤ s.x 0)
  · exact h.earlier e
  refine (h.swap.earlier ?_).mono neg_eq_zero.mp
  filter_upwards [ev_not.mpr e, dpos j] with _ k p
  rw [neg_mul, _root_.zpow_neg, inv_mul_le_iff₀ p]
  exact (lt_of_not_ge k).le

lemma direction : Ev (v.p = w.p) := by
  obtain ⟨c, hc, k⟩ := h.return_trip.2
  have m : Ev (‖c • Flight.mom (met s.g) X₀ P (s.x 0) - v.p‖ = ‖c • w.p - v.p‖) := by
    filter_upwards [h.index, h.r.arc.reach] with _ e t
    have l : Flight.mom (met s.g) Z P (s.x 0) = w.p := t.mom_back
    rw [e, zero_mul, neg_zero, dy_zero, l]
  have f : ‖c • w.p - v.p‖ ≺[subp] 1 := by ugrow [m, k, h.l.size]
  have g : Ev (rad w.p * rad s.x = 1 ∧
    |(c - 1) * rad w.p| ≤ rad (c • w.p - v.p)) := by
    filter_upwards [h.r.script, h.l.script, hc, h.l.toTape.toAudition.toOpenScene.mem]
      with _ t l c₀ m
    have eq := mul_right_cancel₀ (rad_pos_iff.mpr m).ne' (t.band.trans l.band.symm)
    refine ⟨t.band, ?_⟩
    simpa [rad_smul, c₀, sub_mul, abs_of_pos c₀, eq] using abs_rad_sub_rad_le (c • w.p) v.p
  have dc : c - 1 ≺[subp] 1 := by
    ugrow [g, h.l.size, Hop.radial (c • w.p - v.p), f]
  have b : Ev (‖w.p - c • w.p‖= ‖c - 1‖ * ‖w.p‖) :=
    .of_forall (by intro; rw [← norm_smul, sub_smul, one_smul, norm_sub_rev])
  have a : ‖w.p - c • w.p‖ ≺[subp] 1 := by ugrow [b, dc, g, h.l.size, Hop.radial w.p]
  by_contra n
  apply (Hop.drift f a (by ugrow []))
  exact (full (by ustd [h.l.std, h.r.std]) ((ev_not.mpr n).mono fun k =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm k)))).2

end Clash
end

/-! ## Gap and recording a family -/

section
variable {φ ψ : PhaseFun} {y : V 4}

lemma zeta_sum (h : DifferentiableAt ℝ φ y) (k : DifferentiableAt ℝ ψ y) :
    zeta (carrierSum φ ψ) y = cv (realPart (zeta φ y)+ realPart (zeta ψ y)) := by
  let l := Complex.ofRealCLM.comp Complex.reCLM
  funext i
  change D i (fun y => l (φ y)+ l (ψ y)) y = _
  rw [D_add (f := fun y => l (φ y)) (g := fun y => l (ψ y)) (l.differentiableAt.comp _ h)
    (l.differentiableAt.comp _ k), D_map l h, D_map l k]
  exact (Complex.ofReal_add ..).symm

lemma zeta_scroll (φ : PhaseFun) (j : ℤ) (y) :
    zeta (scroll j φ) y = zeta φ (dy j y) :=
  congrArg (fun m => (m y).1.2) (rj2_scroll φ j)

lemma den_eq (s : Scene) (v w : Voice) (a b : Recording) (j : ℤ)
    (h : DifferentiableAt ℝ a.φ y) (k : DifferentiableAt ℝ b.φ (dy j y))
    (l : v.freq ≠ 0) (m : w.freq ≠ 0) :
    denominator s.g a.φ (scroll j b.φ) y =
    normForm (s.g y) (v.freq • aim v a y + w.freq • aim w b (dy j y)) := by
  have e : DifferentiableAt ℝ (scroll j b.φ) y :=
    k.comp y ((contDiff_dy (m := 1) j).differentiable (by decide) y)
  rw [denominator, zeta_sum h e, zeta_scroll, quad_cv, aim, aim, smul_inv_smul₀ l, smul_inv_smul₀ m]
  rfl
end

variable [Zoom] [Depth] [Early] [Slow]
  {s : Hy Scene} {v w : Hy Voice} {a b : Hy Recording} {y : Hy (V 4)}

lemma Signal.diff (l : Signal s v a y) : Ev (DifferentiableAt ℝ a.φ y) :=
  ((l.played.phase.slow l.on.tube).cd l.on.one 1).mono fun t => t.differentiableAt (by decide)

variable [TrailTheory]

lemma gap (i : Hy ℤ) (l : Signal s v a y) (m : Signal s w b (dy (i * s.p) y))
    (ne : Ev (v.p ≠ w.p)) :
    1 ≲[subp] ‖denominator s.g a.φ (scroll (i * s.p) b.φ) y‖ := by
  by_contra g
  apply ev_not.mp ne
  refine (Clash.direction ⟨l, m, .of_forall rfl, ?_⟩)
  have e : Ev (‖denominator s.g a.φ (scroll (i * s.p) b.φ) y‖ =
    ‖normForm (s.g y) (v.freq • aim v a y + w.freq • aim w b (dy (i * s.p) y))‖) := by
      filter_upwards [l.diff, m.diff, l.script, m.script] with _ h k l m
      rw [den_eq _ _ _ _ _ _ h k l.freq m.freq, Complex.norm_real]
  change ‖denominator s.g a.φ (scroll (i * s.p) b.φ) y‖ ≺[subp] 1 at g
  ugrow [e, g]

lemma clear (l : Tape s v a) (m : Tape s w b) (ne : Ev (v.p ≠ w.p)) :
    Clear s.g s.p a.φ b.φ a.u b.u :=
  fun i _ g h => gap i ⟨l, l.onTube g⟩ ⟨m, m.onTube h⟩ ne

lemma near_gap (l : Tape s v a) (m : Tape s w b) (ne : Ev (v.p ≠ w.p))
    (k : dist y s.x ≺[subp] width r) :
    1 ≲[subp] ‖denominator s.g a.φ b.φ y‖ := by
  simpa using gap 0 ⟨l, l.innerTube k⟩ ⟨m, by simpa using m.innerTube k⟩ ne

structure Released (s : Hy Scene) (v w : Hy Voice) (a b : Hy Recording) (c : Hy Chord)
  : Prop extends Duet s v w a b c where
  ne : Ev (v.p ≠ w.p)

lemma Released.model {c : Hy Chord} (h : Released s v w a b c) (e : Ev (y ∈ s.Y))
    (k : dist y s.x ≺[subp] width r) :
    Model y (a.φ + b.φ) (overtone r s a b) c.w :=
  h.response e k (near_gap h.left h.right h.ne k)

structure Ensemble (s : Hy Scene) (a : Hy (Voice → Recording))
    (c : Hy (Voice → Voice → Chord)) : Prop where
  tape {v : Hy Voice} : Audition s v → Tape s v (a v)
  release {v w : Hy Voice} : Audition s v → Audition s w → Ev (v.p ≠ w.p) →
    Released s v w (a v) (a w) (c v w)

theorem ensemble [Gravity.API] [GeometryAPI] [PacketAPI] (s : Hy Scene) :
    ∃ (a : Hy (Voice → Recording)) (c : Hy (Voice → Voice → Chord)), Ensemble s a c := by
  obtain ⟨a, h⟩ := press s
  obtain ⟨c, k⟩ := record s
  exact ⟨a, fun v w => c (a v) (a w), h _, fun l m n =>
    ⟨k _ _ _ _ (h _ l) (h _ m) (clear (h _ l) (h _ m) n), n⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

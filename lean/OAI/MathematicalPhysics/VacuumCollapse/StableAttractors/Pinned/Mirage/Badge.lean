module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedRadio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Bay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Jump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Realign
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.FitsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff

/-!
# Displacement badge and short steps

In Radio, `track` models augmented evolution **except** its wave data are
Eulerian. To recover snapshots below the low barrier at source:

1. Pick a displacement label extending the true one from below:
   an operator field taking pose variation to displacement correction.
   The other correction – cusp subtraction – vanishes there.
2. Encode data by adding the displacement to the wave data, including
   its time derivative. This works on states: the pose variation is
   in the slots, and its velocity depends only on slots and position
   (not time derivative) side of the wave data, by `drive_kick`.
3. This encoding (`badge`) preserves slots. It's identity plus
   a complex-linear correction with cube zero, thus onto; moreover
   the additive correction is compact in a family sense.
4. Agreement on a window with encoded data is precisely agreement
   with the underlying data after undoing the chart variation.
   Hence a short step of actual evolution on these inputs gives
   agreement on a smaller window with encoded data predicted
   by `track`. This uses `Runway.unique` then ODE uniqueness.

This file sets out `Booth`, the hypotheses for this deterministic
short-step comparison, and proves it as `Booth.same`. The model itself
will be constructed next (Mirage).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage

set_option autoImplicit false

@[expose] public section
noncomputable section

open StableAttractors.Extensions
open scoped Source.Config
open Set _root_.Filter Topology ContinuousLinearMap
open Aug ER Cyl Steer
open Source (Config Pose)
open scoped Accelerate FastAdditive

variable {c : Config} {q : Play c} {s t : ℝ}

/-! ## The displacement label -/

abbrev Markup (c : Config) := Pose c →L[ℝ] Ten ℝ
abbrev Label (c : Config) := X 4 → Markup c

/-- Differential of the chart at fixed x, varying only pose. -/
def leg (z : Pose c × X 3) : Pose c →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr .. ∘L
    (fderiv ℝ (Function.uncurry Pose.fwd) z) ∘L inl ..

private lemma leg_reg {p : Pose c} (hp : p.Valid) (y) : CAt ⊤ leg (p, y) :=
  contDiffAt_const.clm_comp (contDiffAt_const.clm_comp
    (((hp.smooth_fwd y).fderiv_c le_top).clm_comp contDiffAt_const))

/-- Linear label taking pose variation to chart displacement term. -/
def label (q : Play c) (g : TenF) : Label c :=
  fun x => fderiv ℝ g (q.phi x) ∘L leg (q.pose (x 0), x.tail)

lemma label_shift (hc : q.Charts ⊤) {g} (hg : Periodic g q.L) :
    Periodic (label q g) q.L := fun x => by
  simp [label, hc.phi_shift_one, Function.Periodic.fderiv_real hg _, hc.pose_per _]

-- Pose projection of the slots

def knob (c : Config) : Panel c →L[ℝ] Knob c := fst .. ∘L fst ..

/-- Complexifying the label. -/
def ink : Markup c →L[ℝ] (Knob c →L[ℝ] Ten ℂ) := (dial c).paint ten

private lemma label_complex (hc : q.Charts ⊤) {x} {u : Run c ℂ}
    (hg : DifferentiableAt ℝ q.g (q.phi x)) (hu : DifferentiableAt ℝ u.g (q.phi x)) :
    q.linGC u x = u.g (q.phi x) + ink (label q q.g x) (knob c (u.slots (x 0))) := by
  apply ten.ext
  intro i
  rw [map_add, ink, Dye.part_paint]
  have h : DifferentiableAt ℝ (part i u).g (q.phi x) :=
    (ten.part i).differentiableAt.comp _ hu
  cases i <;> exact Play.linG_eq (hc.pose_valid _) hg h

/-- Label convergence from chart and metric jets. Here G is in laboratory coordinates. -/
lemma label_cv {k} {p : ℋ (Play c)} {G : ℋ TenF} {g} {x : ℋ (X 4)} {y}
    (hc : q.Charts ⊤) (hx : Cv x y)
    (hφ : CvJet k p.phi x q.phi y)
    (hp : CvJet k p.pose (x 0) q.pose (y 0))
    (hg : CvJet (k + 1) G (p.phi x) g (q.phi y)) :
    CvJet k (label p G) x (label q g) y := by
  have hj := (hg.fderivJet le_rfl).comp hφ
  have I := CvJet.id (k := k) hx
  have hz := ((I.apply 0).thenPost hp).prodMk (I.clm (X.tailL 3))
  have hl := hz.smooth ((leg_reg (hc.pose_valid _) _).lower le_top)
  exact hj.bilinear hl (compL ℝ _ _ _)

/-! ## Badge algebra -/

/-- Hypotheses on a displacement label (extended to whole torus). -/
structure Tagged (σ : Label c) : Prop where
  per (t : ℝ) : Torus.Per (Wave.slice σ t)
  reg (x) : CAt (↑(workHi c) + 1) σ x

/-- Displacement correction to a pair of Cauchy data, given the variation
of pose and its derivative. -/
def stamp (σ : Label c) (t : ℝ) (a b : Knob c) (y : X 3) : Pair :=
  let x := X.cons t y
  (ink (σ x) a, ink (σ x) b + ink (pd 0 σ x) a)

section
variable {σ : Label c}

private lemma stamp_shift {z} (hp : Function.Periodic σ (X.cons s z)) (a b y) :
    stamp σ (t + s) a b (y + z) = stamp σ t a b y := by
  simp [stamp, X.cons_add, hp _, hp.pd 0 _]

private lemma stamp_zero : stamp σ t 0 0 = 0 := by
  funext y; simp [stamp]

private lemma stamp_sub (a b a' b') :
    stamp σ t (a - a') (b - b') = stamp σ t a b - stamp σ t a' b' := by
  funext y
  simp [stamp, add_sub_add_comm]

private lemma stamp_smul (z : ℂ) (a b) :
    stamp σ t (z • a) (z • b) = z • stamp σ t a b := by
  funext y
  simp [stamp, ink, Dye.paint_smul, smul_add]

private lemma stamp_cv {τ : ℋ (Label c)} {z : ℋ (X 3)} {y}
    {a b : ℋ (Knob c)} {a' b'}
    (h : ∀ {w : ℋ (X 4)} {v}, Cv w v → CvJet (↑(workHi c) + 1) τ w σ v)
    (ha : Cv a a') (hb : Cv b b') (hz : Cv z y) :
    CvJet (workHi c) (stamp τ s a b) z (stamp σ s a' b') y := by
  have hc := CvJet.fixed (show CAt (workHi c) (X.cons s) y by unfold CAt; fun_prop) hz
  have ht := h hc.val
  have hi := (ht.lower le_self_add).comp hc
  have hj := (ht.pd 0 le_rfl).comp hc
  exact (hi.bilinear (.const ha) ink).prodMk
    ((hi.bilinear (.const hb) ink).add (hj.bilinear (.const ha) ink))

private lemma Tagged.coated (h : Tagged σ) (a b) :
    Coated (workHi c) (stamp σ t a b) := by
  refine ⟨fun y k => ?_, fun _ => (stamp_cv (fun hc => .fixed (h.reg _) hc)
    cv_const cv_const cv_const).reg⟩
  have hp : Function.Periodic σ (X.cons 0 (Torus.step k)) := fun x => by
    rw [← X.cons_tail x, ← X.cons_add, add_zero]; exact h.per _ _ _
  simpa using stamp_shift (t := t) hp a b y

end

-- Choose the arguments of stamp from a state per items 1–2 above.

def extra (q : Play c) (σ : Label c) (t : ℝ) (x : State c) : X 3 → Pair :=
  stamp σ t (knob c x.slots) (kick q t (side x) x.slots)

def bump (q : Play c) (σ : Label c) (t : ℝ) (x : State c) : State c :=
  pack (extra q σ t x) 0

/-- From Eulerian state to augmented state. -/
def badge (q : Play c) (σ : Label c) (t : ℝ) (x : State c) :=
  x + bump q σ t x

lemma badge_shift {σ} (h : q.Host) (hp : Periodic σ q.L) :
    badge q σ (t + q.L) = badge q σ t := by
  have hs (a b) : stamp σ (t + q.L) a b = stamp σ t a b :=
    funext fun y => by simpa using stamp_shift hp a b y
  funext x; unfold badge bump extra; rw [kick_shift h, hs]

private lemma badge_slots (σ) (x) : (badge q σ t x).slots = x.slots := add_zero _

variable {x y : State c}

private lemma Hi.side_reg [c.Ready] (hx : Hi x) : CAt c.arity (side x) focus := by
  simpa using! ((Wave.State.has_fields (State.has_wave hx) three).1.contDiff
    (k := c.arity) (by budget c [])).contDiffAt (x := focus)

namespace Tagged
variable {σ : Label c} (h : Tagged σ)
include h

private lemma bump_hi (x) : Hi (bump q σ t x) :=
  (h.coated _ _).has three _

private lemma bump_data (x) : data (bump q σ t x) = extra q σ t x :=
  (h.coated _ _).packed _

lemma badge_hi (hx : Hi x) : Hi (badge q σ t x) :=
  hx.add (h.bump_hi _)

private lemma badge_data (hx : Hi x) :
    data (badge q σ t x) = data x + extra q σ t x := by
  unfold badge; rw [data_add hx (h.bump_hi _), h.bump_data]

variable (hc : q.Charts ⊤)
include hc

private lemma bump_vanish (hx : x.slots = 0) (hf : side x =ᶠ[𝓝 focus] 0) :
    bump q σ t x = 0 := by
  apply (h.bump_hi x).ext (nil_hi c) rfl
  have he : JEq focus c.arity (side x) 0 := (JEq.of_eq contDiffAt_const hf.symm).symm
  rw [data_zero, h.bump_data, extra, hx, map_zero, kick_congr hc he, kick_zero hc, stamp_zero]

lemma badge_same (hx : x.slots = 0) (hf : data x =ᶠ[𝓝 focus] 0) :
    badge q σ t x = x := by
  rw [badge, h.bump_vanish hc hx (hf.fun_comp Prod.fst), add_zero]

lemma bump_zero : bump q σ t 0 = 0 :=
  h.bump_vanish hc rfl (.of_forall fun _ => by rw [side, data_zero]; rfl)

-- First iteration kills slots; second kills position side too.

private lemma bump_cube (x) : bump q σ t (bump q σ t (bump q σ t x)) = 0 :=
  h.bump_vanish hc rfl (.of_forall fun _ => by
    rw [side, h.bump_data]; exact map_zero (ink _))

variable [c.Ready]

lemma badge_sub (hx : Hi x) (hy : Hi y) :
    badge q σ t (x - y) = badge q σ t x - badge q σ t y := by
  unfold badge
  rw [add_sub_add_comm, add_right_inj]
  apply (h.bump_hi _).ext ((h.bump_hi _).sub (h.bump_hi _)) (sub_self (0 : Panel c)).symm
  have e : side (x - y) = side x - side y := by funext; rw [side, data_sub hx hy]; rfl
  simp only [data_sub (h.bump_hi _) (h.bump_hi _), h.bump_data, extra, e]
  rw [show (x - y).slots = x.slots - y.slots from rfl,
    kick_sub hc hx.side_reg hy.side_reg, map_sub, stamp_sub]

lemma badge_smul (hx : Hi x) (z : ℂ) :
    badge q σ t (z • x) = z • badge q σ t x := by
  unfold badge
  rw [smul_add, add_right_inj]
  apply (h.bump_hi _).ext ((h.bump_hi _).smul _) (smul_zero z).symm
  have e : side (z • x) = z • side x := by funext; rw [side, data_smul hx]; rfl
  simp only [data_smul (h.bump_hi _), h.bump_data, extra, e]
  have f : knob c (z • x.slots) = z • knob c x.slots := rfl
  rw [show (z • x).slots = z • x.slots from rfl, kick_smul hc hx.side_reg, f, stamp_smul]

lemma lift_eq (hx : Hi x) :
    badge q σ t (x - (bump q σ t x - bump q σ t (bump q σ t x))) = x := by
  rw [h.badge_sub hc hx ((h.bump_hi _).sub (h.bump_hi _)),
    h.badge_sub hc (h.bump_hi _) (h.bump_hi _)]
  unfold badge
  rw [h.bump_cube hc]; abel

lemma onto (hx : Hi x) : ∃ y, Hi y ∧ badge q σ t y = x :=
  ⟨_, hx.sub ((h.bump_hi _).sub (h.bump_hi _)), h.lift_eq hc hx⟩

end Tagged

/-- Compactness of the correction along a converging family:
rough convergence suffices for sharp convergence of the correction. -/
lemma Band.bump_cv [c.Ready] {p : ℋ (Play c)} {A : ℋ Eqn} {B} (h : Band p q A B)
    {σ : ℋ (Label c)} {τ} (hs : Ev (Tagged σ)) (ht : Tagged τ)
    (hl : ∀ {w : ℋ (X 4)} {v}, Cv w v → CvJet (↑(workHi c) + 1) σ w τ v)
    {z : ℋ (State c)} (hz : Haze z x) :
    Sharp (bump p σ t z) (bump q τ t x) := by
  refine Coated.converge ?_ (ht.coated _ _) cv_const (fun hc => stamp_cv hl
    (hz.slots.post (knob c).continuous.continuousAt) (h.kick_cv cv_const hz) hc)
  evt [hs] with hs
  exact hs.coated _ _

/-! ## Below the barrier -/

open Wave.Energy Wedge Focus

variable {j : Job c} {T r d : ℝ} {B : Eqn} {σ : Label c}

/-- Deterministic comparison model: agrees on a window of radius r below
the barrier; step length d for propagation with radius loss r/2. -/
structure Booth (j : Job c) (q : Play c) (B : Eqn) (σ : Label c)
    (T r d : ℝ) : Prop extends Room j r, Runway j q where
  live : OnAir q B
  tag : Tagged σ
  rates : j.D.b = q.rates
  profile : Tail.FitsLow j.D q.profile
  sticker {z} : z.tail ∈ underLo j r → σ z = label q q.g z
  agreeEq : EqOn B q.alignedEqn (below j r (Icc 0 T))
  speed : ∃ C > 0, C * d ≤ r / 4 ∧
    ∀ x : X 4, x 0 ∈ Icc 0 T →
      ∀ w, Timelike (B.prin x).metric dtCov w → ‖w.tail‖ ≤ C * w 0

namespace Booth
variable (h : Booth j q B σ T r d)
include h

private lemma slab {I} {z} (hz : z ∈ below j r I) : z ∈ q.slab I := by
  rw [h.stage]; exact ⟨h.domain hz.2, hz.1⟩

-- Cusp correction vanishes up to and including the low barrier there,
-- by support.

private lemma cusp {z : X 4} (hz : z.tail ∈ underLo j r) (u : Run c ℝ) :
    q.linCusp 0 u z = 0 := by
  suffices ∀ y, (q.withVars q.feed y).cusp z = 0 by
    simp [Play.linCusp, Play.lin, this]
  intro y
  by_cases e : z.tail = j.D.o
  · apply Source.cusp_eq_zero
    intro n hn
    apply h.host.feed.profile.offAxis _ hn
    simp [Source.locate, e, h.center]
  · exact (Tail.FitsLow.cusp_lo (p := q.withVars q.feed y) h.center h.weights
      h.profile h.rates e hz.2).self_of_nhds

omit h in
private lemma cons_mem {I : Set ℝ} (ht : t ∈ I) {y} (hy : y ∈ underLo j r) :
    X.cons t y ∈ below j r I :=
  ⟨by simpa, by simpa⟩

variable [c.Ready]

section
variable {I : Set ℝ} {u : Run c ℂ} (hu : q.FreeC I 0 u)
include hu

omit [c.Ready] in
private lemma wave_reg {z} (hz : z ∈ below j r I) : CAt c.W (u.g ∘ q.phi) z :=
  ((h.live.phi_reg _).lower le_top).thenPost (hu.reg.g _ ⟨_, h.slab hz, rfl⟩)

omit h [c.Ready] in
private lemma real_part (i) : q.Free I 0 (part i u) := by
  cases i
  · exact hu.1
  · exact hu.2

private lemma tick (ht : t ∈ I) :
    HasDerivAt u.slots (drive q t (u.g ∘ q.phi) (u.slots t)) t := by
  have hr := hu.reg.g _ ⟨_, h.slab (cons_mem ht h.center_mem), rfl⟩
  rw [drive_wave h.live.toCharts h.host (hr.lower (by budget c []))]
  refine (dye_der (desk c)).mpr (fun i => ?_)
  rw [velocity_part]
  exact (real_part hu i).slots t ht

-- The actual perturbation in Eulerian variables satisfies the homogeneous
-- aligned wave equation.

private lemma natural {z} (hz : z ∈ below j r I) :
    Natural q.alignedEqn (u.g ∘ q.phi) z := by
  have hx := h.slab hz
  have hw : (2 : ℕ∞) ≤ c.W := by budget c []
  have hr := (h.wave_reg hu hz).lower hw
  let A := q.alignedEqn z
  suffices A.lhs (u.g ∘ q.phi) z = 0 from ⟨hr, sub_eq_zero.mp this⟩
  apply ten.ext
  intro i
  rw [map_zero]
  have hi := real_part hu i
  calc
    _ = A.lhs ((part i u).g ∘ q.phi) z := (A.lhs_clm (scalar.part i) hr).symm
    _ = _ := (h.host.solves.realign hx.1 ((hi.reg.g _ ⟨z, hx, rfl⟩).lower hw)).trans
      (hi.wave ⟨z, hx, rfl⟩)

private lemma value (ht : t ∈ I) {y} (hy : y ∈ underLo j r) :
    q.linTailC 0 u (X.cons t y) =
      u.g (q.phi (X.cons t y)) + ink (σ (X.cons t y)) (knob c (u.slots t)) := by
  have hz := cons_mem ht hy
  have hx := h.slab hz
  have hw : (1 : ℕ∞) ≤ c.W := by budget c []
  have hc : q.linCuspC 0 u (X.cons t y) = 0 :=
    funext fun i => Complex.ext (congrFun (h.cusp hz.2 u.re) i) (congrFun (h.cusp hz.2 u.im) i)
  have he := label_complex h.live.toCharts
    ((h.host.solves.sol.reg.g _ ⟨_, ⟨hx.1, trivial⟩, rfl⟩).diff hw)
    ((hu.reg.g _ ⟨_, hx, rfl⟩).diff hw)
  simp [Play.linTailC, hc, he, h.sticker hz.2]

-- Time derivative of the preceding identity. The pose speed
-- appearing here can be read by kick, hence from position data and slots.

private lemma snap (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    {y} (hy : y ∈ underLo j r) :
    let U := u.g ∘ q.phi
    (q.linSnapC 0 u t).pair y =
      couple U t y + stamp σ t (knob c (u.slots t))
        (kick q t (Wave.slice U t) (u.slots t)) y := by
  intro U
  apply Prod.ext (h.value hu ht hy)
  have ha : HasDerivAt (knob c ∘ u.slots) (kick q t (Wave.slice U t) (u.slots t)) t := by
    rw [← drive_kick h.live.toCharts h.host
      ((h.wave_reg hu (cons_mem ht h.center_mem)).lower (by budget c []))]
    exact (h.tick hu ht).fst_val.fst_val
  have hz := cons_mem ht hy
  have hw : (1 : ℕ∞) ≤ c.W := by budget c []
  have hl := Wave.hasDerivAt_slice ((h.host.linTailC_reg (u := 0)
    Source.Valid.zero Source.Valid.zero hu.reg _ (h.slab hz)).diff hw)
  have hr := Wave.hasDerivAt_slice ((h.wave_reg hu hz).diff hw)
  have hs := Wave.hasDerivAt_slice ((h.tag.reg (X.cons t y)).diff le_add_self)
  have hd := hasDerivAt_of_bilinear (B := ink (c := c)) (fun _ => hs) (fun _ => ha)
  exact (hi t ht).eq_deriv I hl.hasDerivWithinAt
    ((hr.add hd).hasDerivWithinAt.congr
      (fun _ ht => h.value hu ht hy) (h.value hu ht hy))

-- Below the barrier, agreement with encoded data amounts to agreement
-- in Eulerian data and slots. To go forward we first recover position;
-- hence both kick readings agree; hence we recover time derivative.

private lemma agree (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    {r'} (hr : 0 < r') (hle : r' ≤ r) (hx : Hi x) :
    (q.linSnapC 0 u t).Agree (underLo j r') (badge q σ t x).decode ↔
      u.slots t = x.slots ∧ EqOn (couple (u.g ∘ q.phi) t) (data x) (underLo j r') := by
  change (u.slots t = (badge q σ t x).slots ∧ EqOn _ (data (badge q σ t x)) _) ↔ _
  rw [badge_slots, h.tag.badge_data hx, and_congr_right_iff]
  intro hslot
  let U := u.g ∘ q.phi
  have hr' := h.smaller hr hle
  have snap {y} (hy : y ∈ underLo j r') : (q.linSnapC 0 u t).pair y =
      couple U t y + stamp σ t (knob c x.slots) (kick q t (Wave.slice U t) x.slots) y := by
    rw [← hslot]
    exact h.snap hu hi ht (underLo_mono hle hy)
  have adj (he : EqOn (Wave.slice U t) (side x) (underLo j r')) {y} (hy : y ∈ underLo j r') :
      (q.linSnapC 0 u t).pair y = couple U t y + extra q σ t x y := by
    have hc := h.wave_reg hu (cons_mem ht h.center_mem)
    have hj := JEq.of_closure (Wave.cAt_slice (hc.lower (by budget c []))) hx.side_reg
      (closure_mono (interior_mono he) (hr'.dense hr'.center_mem))
    rw [snap hy, kick_congr h.live.toCharts hj]
    rfl
  constructor
  · intro hp
    have he : EqOn (Wave.slice U t) (side x) (underLo j r') := by
      intro y hy
      have hh := hp hy
      rw [snap hy] at hh
      exact add_right_cancel (congrArg Prod.fst hh)
    intro y hy
    exact add_right_cancel ((adj he hy).symm.trans (hp hy))
  · intro hp y hy
    have he : EqOn (Wave.slice U t) (side x) (underLo j r') :=
      fun _ hy => congrArg Prod.fst (hp hy)
    rw [adj he hy]
    exact congrArg (· + extra q σ t x y) (hp hy)

end

omit [c.Ready] in
lemma inner : Room j (r / 2) :=
  h.smaller (half_pos h.pos) (half_le_self h.pos.le)

variable (hst : s < t) (hi : Icc s t ⊆ Icc 0 T) (hdur : t - s ≤ d)
include hst hi hdur

-- Forward uniqueness in the shrinking window. Cone nested between windows
-- after intersecting with the core; both frontiers have outflow.

private lemma unique {u v : Tensor ℂ}
    (hu : ∀ x ∈ below j r (Icc s t), Natural q.alignedEqn u x ∧ Natural q.alignedEqn v x)
    (hs : EqOn (couple u s) (couple v s) (underLo j r)) :
    EqOn u v (below j (r / 2) (Icc s t)) := by
  obtain ⟨C, hC, hCd, hbound⟩ := h.speed
  let R := cone s t focus (3 * r / 4) C
  have hm : Wave.Energy.Window (Icc s t) R := by
    rw [← uIcc_of_le hst.le]; exact cone_window
  have hr {x} (hx : x ∈ closure R) : x 0 ∈ Icc s t ∧ dist x.tail focus < r := by
    obtain ⟨ht, hb⟩ := cone_closure_bound hx
    rw [uIcc_of_le hst.le] at ht
    refine ⟨ht, ?_⟩
    rw [dist_eq_norm]
    linarith only [h.pos, hb, mul_nonneg hC.le (abs_nonneg (x 0 - s))]
  have he : Escapes (fun x => (B.prin x).metric) 1 R := by
    rw [← Real.sign_of_pos (sub_pos.mpr hst)]
    exact cone_escapes fun x hx => hbound x (hi (hr hx).1)
  have sub : j.D.core ∩ closure R ⊆ below j r (Icc s t) :=
    fun _ hx => ⟨(hr hx.2).1, (h.underLo_core (hr hx.2).2).mpr hx.1⟩
  intro x hx
  have hv : x ∈ j.D.core ∩ R := by
    refine ⟨h.inner.core hx.2, Icc_subset_uIcc hx.1, ?_⟩
    simp only [mem_ofPred_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1.1), ← dist_eq_norm]
    linarith only [hx.2.1, hCd, mul_le_mul_of_nonneg_left
      ((sub_le_sub hx.1.2 le_rfl).trans hdur) hC.le]
  refine sub_eq_zero.mp (h.toRunway.unique hst h.drumSet_core h.core_subset_wedge hm.sub hm.nhds he
    ?_ (fun y hy => core_barrier h.toRoom (hr hy.2).2 hy.1)
    (fun y hy => (hu y (sub hy)).1.sub (hu y (sub hy)).2) ?_ hv).1
  · intro y hy
    exact congrArg (fun z : Wave.Coeff IdS => z.p.metric)
      (h.agreeEq ⟨hi (sub hy).1, (sub hy).2⟩)
  · intro y hy hys
    have hz := sub ⟨hy.1, subset_closure hy.2⟩
    obtain ⟨hu, hv⟩ := hu y hz
    rw [show pd 0 (u - v) y = _ from pd_sub 0 (hu.reg.diff (by decide)) (hv.reg.diff (by decide)),
      Pi.sub_apply, sub_eq_zero, sub_eq_zero, ← X.cons_tail y, hys]
    exact Prod.ext_iff.mp (hs hz.2)

-- Starting with snapshot agreement on the full window, propagate waves;
-- this suffices for the slot drive, so we get agreement on the inner window.

private lemma match_tail (hx : Hi x) {u : Run c ℂ}
    (hu : q.FreeC (Icc s t) 0 u)
    (hy : (q.linSnapC 0 u s).Agree (underLo j r) (badge q σ s x).decode) :
    (q.linSnapC 0 u t).Agree (underLo j (r / 2)) (badge q σ t (track q B s t x)).decode := by
  let U := u.g ∘ q.phi
  let V := film B s x
  have hi' := uniqueDiffOn_Icc hst
  obtain ⟨hslot, hy⟩ := (h.agree hu hi' (left_mem_Icc.mpr hst.le) h.pos le_rfl hx).mp hy
  have hm : EqOn U V (below j (r / 2) (Icc s t)) := by
    refine h.unique hst hi hdur (fun z hz => ⟨h.natural hu hz, ?_⟩) ?_
    · refine ⟨(h.live.film_reg hx z).lower (by budget c []), ?_⟩
      rw [← h.agreeEq ⟨hi hz.1, hz.2⟩]; exact h.live.wave hx z
    · unfold V
      rw [← h.live.value hx, h.live.init hx]
      exact hy
  have hr := half_le_self h.pos.le
  have hj {z} (hz : z ∈ below j (r / 2) (Icc s t)) : JEq z c.W U V := by
    have hz' : z ∈ below j r (Icc s t) := ⟨hz.1, underLo_mono hr hz.2⟩
    refine JEq.of_closure (h.wave_reg hu hz') (h.live.film_reg hx z)
      (closure_mono (interior_mono hm) (h.inner.dense_below ?_ hz.2))
    simpa [closure_Ioo hst.ne] using hz.1
  have ht := right_mem_Icc.mpr hst.le
  refine (h.agree hu hi' ht h.inner.pos hr (h.live.track_hi hx)).mpr ⟨?_, ?_⟩
  · refine ((h.live.flows hx).flow_of_sol ?_ hslot).symm
    rw [uIcc_of_le hst.le]; intro a ha
    have he := hj (cons_mem ha h.inner.center_mem)
    change HasDerivWithinAt _ (drive q a V _) _ _
    rw [← drive_congr h.live.toCharts (he.lower (by budget c []))]
    exact (h.tick hu ha).hasDerivWithinAt
  · rw [h.live.value hx]
    intro y hy
    have he := hj (cons_mem ht hy)
    exact Prod.ext he.value (he.jets [0] (by change ((1 : ℕ) : ℕ∞) ≤ _; budget c []))

/-- The deterministic short-step comparison for the free propagator. -/
theorem same (hl : t ≤ s + j.root.L) (hx : Hi x) :
    (q.freeProp s t (badge q σ s x)).decode.Agree (underLo j (r / 2))
      (badge q σ t (track q B s t x)).decode := by
  have hL : q.L = j.root.L := congrArg Stage.L h.stage
  have hw : q.Window true s t := ⟨by rwa [hL], by simp⟩
  have hy := h.tag.badge_hi (t := s) (q := q) hx
  have hr := h.host.response workHi_working hw hst .zero hy
  have hz := h.host.holdsC workHi_working hw hst .zero hy hr.1 hr.2.1 (right_mem_Icc.mpr hst.le)
  have hu (t) : underLo j r ⊆ q.slice t := by
    rw [h.stage]; exact fun _ hy => h.slice hy t
  have hm := h.match_tail hst hi hdur hx hr.1 (hr.2.1.mono (hu s))
  exact (hz.agree.symm.mono ((underLo_mono (half_le_self h.pos.le)).trans (hu t))).trans hm

end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage

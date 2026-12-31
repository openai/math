module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Prism.Scalar
import OAI.Analysis.AsymptoticField.Pushforward
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Geometry at depth

Part of Deep, behind `Forge` and `Cabin`. Fix an estate and work around its
pure (unperturbed) placement `S`.

## Polarization

Gauge displacement `u` denotes an actual label displacement
`scale d *ᵥ u`. Thus `‖u‖` is comparable, up to slow factors,
to physical size as measured through the pure frame (`bar` and its
inverse have slow norm). The service also uses the `stretch` size of
this label displacement, namely `d * ‖u‖`.
Here:

* differentiate in gauge units, controlling Loans;
* estimate displacements via frame;
* pair-price criterion for any trajectory: enough to check absolute
  displacement and scaled frame on the whole domain. No slot costs
  enter the absolute-to-pair conversion. Applied to both the root and
  the ultimate pose.

Then, under ‘Sounding’ below, fit positions to pure labels via a
rigid small inverse solve; see `pick_hit`, `pick_disc`, `pick_prism`.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SpatialIntegral
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LayerMatching

open Analysis.AsymptoticField MovingDomain Set
open PressureFeedback NonlinearStack
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Estate

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "Vec" => ST → AsymptoticVector3
local notation "Ten" => ST → AsymptoticMatrix3

open Real (exp exp_pos exp_le_exp)
open Matrix
open PressureFeedback.Geo (rod scale)

variable [Scale]
variable {E : Estate}

theorem speed_space (v : AsymptoticVector3) : E.speed (0, v) = ‖E.dx * v‖ := by simp [speed]

theorem stretch_eq :
    E.stretch = Geo.rod E.d • (Geo.scale E.d)⁻¹ := by
  rw [stretch, Geo.scale_inverse, ← diagonal_smul]
  congr 1
  funext i
  fin_cases i <;> simp [Geo.rod_ne]
  ring

namespace OK

variable (e : E.OK)
include e

theorem one_d : 1 ≤ E.d := by trop [e.depth, lin% e.p]

/-- Weighted label speed of a gauge displacement. -/
theorem cap (u : AsymptoticVector3) :
    ‖E.dx * (Geo.scale E.d *ᵥ u)‖ ≤ E.d * exp E.p * ‖u‖ := by
  have := e.d
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.mul_apply, Geo.scale, mulVec_diagonal, norm_mul, norm_mul]
  have m := norm_le_pi_norm u i
  fin_cases i <;> simp [Geo.norm_rod e.d] at m ⊢
  · trop [m, e.d, e.horiz 0 (by decide)]
  · trop [m, e.d, e.horiz 1 (by decide)]
  · trop [m, e.d, e.vert, e.one_d]

theorem det_bar {p} (hp : p ∈ E.dom) : (E.bar E.S p).det = 1 := by
  rw [Estate.bar, Geo.det_bar]
  exact e.move.vol p hp

theorem inv_bound {p} (hp : p ∈ E.dom) :
    ‖(E.bar E.S p)⁻¹‖ ≤ exp E.g ^ 2 :=
  Geo.inv_sq_le (e.det_bar hp) (e.bar _ hp)

variable {Y Z : Vec} {p : ST}

omit e in
theorem bar_act (r : RegularAt Y p) (u : AsymptoticVector3) :
    E.bar Y p *ᵥ u = dirDerivWithin univ (0, Geo.scale E.d *ᵥ u) Y p := by
  rw [Estate.bar, Geo.bar, ← mulVec_mulVec, MovingDomain.frame_mulVec r]

omit e in
theorem bar_sub (r : RegularAt Y p) (r' : RegularAt Z p) :
    E.bar (Y - Z) p = E.bar Y p - E.bar Z p := by
  unfold Estate.bar Geo.bar
  rw [← sub_mul, ← MovingDomain.frame_sub r r']
  rfl

section
variable {A : ℝ}

/-- Gauge frame by differentiation. -/
theorem charge_bar (h : MovingDomain.LineExtensionBound E.L Y A) :
    MovingDomain.LineExtensionBound E.L (E.bar Y) (E.d * exp E.p * A) := by
  have r := (h.reg e.ledger.sheet).frame e.region.isOpen
  have := e.d
  have := h.nonneg
  refine e.of_jet (by positivity) (r.matMul (.const _)) fun p hp => ?_
  have pos : 0 < (E.d * exp E.p)⁻¹ := by positivity
  rw [mul_comm _ A, ← div_inv_eq_mul]
  refine Geo.jet_frame_mul (e.jet_of h p hp) pos _ fun i => ?_
  rw [E.mem_dirs, speed_smul, speed_space, Geo.norm_rod pos]
  have c := e.cap (asymptoticUnitVec i)
  rw [norm_asymptoticUnitVec] at c
  trop [e.d, c]

theorem lineExtensionBound_bar : MovingDomain.LineExtensionBound E.L (E.bar E.S) (exp E.g) :=
  e.reprice (e.charge_bar e.lineExtensionBound_S).filed (exp_pos _).le e.bar

theorem lineExtensionBound_inv : MovingDomain.LineExtensionBound E.L
    (fun p => (E.bar E.S p)⁻¹) (exp E.g ^ 2) :=
  e.lineExtensionBound_bar.inv_unit_det (fun _ hp => e.det_bar hp)

theorem charge_bar_diff (h : MovingDomain.LineExtensionBound E.L (Y - E.S) A) :
    MovingDomain.LineExtensionBound E.L (E.bar Y - E.bar E.S) (E.d * exp E.p * A) := by
  have r := h.reg e.ledger.sheet
  have y : RegularOn Y E.dom := by rw [← sub_add_cancel Y E.S]; exact r.add e.move.reg
  refine (e.charge_bar h).congr fun p hp => ?_
  have n := e.region.isOpen.mem_nhds hp
  exact (bar_sub (y.regAt n) (e.move.reg.regAt n)).symm

/-- Second member of deformation record in the forge. -/
theorem charge_dotFrame {f : Ten} (h : MovingDomain.LineExtensionBound E.L f A) :
    MovingDomain.LineExtensionBound E.L (MovingDomain.dot f) (exp E.bt * A) :=
  .of_days e.ledger (mul_nonneg (exp_pos _).le h.nonneg)
    ((h.reg e.ledger.sheet).timeDot e.region.isOpen).ni
    fun t ht => ((h.day t).dot_day e.ledger ht).mono (by
      change A / exp (-E.bt) ≤ _
      rw [Real.exp_neg, div_inv_eq_mul, mul_comm])

end

omit e in
theorem dot_bar (r : RegularAt Y p) :
    MovingDomain.dot (E.bar Y) p = E.bar (MovingDomain.dot Y) p :=
  Geo.dirDerivWithin_fb r _ _

/-! ## Displacement by a small label shift -/

/-- Pure displacement in gauge coordinates. The time component
of the target point is held still. Also allows subtracting the
slope `a` to charge remainder. -/
theorem shift (hp : p ∈ E.dom) (u : AsymptoticVector3) (hu : ‖E.dx * (Geo.scale E.d *ᵥ u)‖ < 1)
    {a : AsymptoticVector3} {A : ℝ}
    (h : ∀ z : 𝓡, ‖z‖ ≤ 1 → ∀ q ∈ E.dom,
      q = p + z • ((0, Geo.scale E.d *ᵥ u) : ST) → ‖E.bar E.S q *ᵥ u - a‖ ≤ A) :
    ‖E.S (p + (0, Geo.scale E.d *ᵥ u)) - E.S p - a‖ ≤ A := by
  let v : ST := (0, Geo.scale E.d *ᵥ u)
  have sm {z : 𝓡} (hz : z ∈ uIcc 0 1) : ‖z‖ ≤ 1 := by simpa using dc_norm_step hz
  have m (z : 𝓡) (hz : z ∈ uIcc 0 1) : p + z • v ∈ E.dom :=
    e.stable hp (by rw [speed_smul, speed_space]; trop [sm hz, hu])
  have reg {q} (hq : q ∈ E.dom) := e.move.reg.regAt (e.region.isOpen.mem_nhds hq)
  have b (z : 𝓡) (hz : z ∈ uIcc 0 1) : ‖fderiv 𝓡 E.S (p + z • v) v - a‖ ≤ A := by
    have hz' := h z (sm hz) _ (m z hz) rfl
    rwa [bar_act (reg (m z hz)), dirDerivWithin_univ] at hz'
  simpa only [one_smul, norm_one, one_mul] using e.move.reg.ni.dc_segment
    (fun _ hq => (reg hq).diff.hasFDerivAt.hasFDerivWithinAt) m b

theorem disp (hp : p ∈ E.dom) (u : AsymptoticVector3) (hu : ‖E.dx * (Geo.scale E.d *ᵥ u)‖ < 1) :
    ‖E.S (p + (0, Geo.scale E.d *ᵥ u)) - E.S p‖ ≤ exp E.g * ‖u‖ := by
  rw [← sub_zero (_ - _)]
  refine e.shift hp u hu (fun _ _ q hq _ => ?_)
  rw [sub_zero]
  exact (norm_mulVec_le ..).trans (mul_le_mul_of_nonneg_right (e.bar q hq) (norm_nonneg _))

theorem remainder (hp : p ∈ E.dom) (u : AsymptoticVector3)
    (hu : ‖E.dx * (Geo.scale E.d *ᵥ u)‖ < 1) :
    ‖E.S (p + (0, Geo.scale E.d *ᵥ u)) - E.S p - E.bar E.S p *ᵥ u‖ ≤
      E.d * exp (E.p + E.g) * ‖u‖ ^ 2 := by
  apply e.shift hp u hu
  rintro z hz q _ he
  have speed : E.speed (q - p) ≤ ‖E.dx * (Geo.scale E.d *ᵥ u)‖ := by
    rw [he, add_sub_cancel_left, speed_smul, speed_space]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  have h := e.lip e.lineExtensionBound_bar hp (speed.trans_lt hu)
  rw [← sub_mulVec]
  exact (norm_mulVec_le ..).trans (by trop [h, speed.trans (e.cap u), e.d, E.speed_nn (q - p)])

end OK

/-! ## Pair criterion -/

/-- Buffer allowance before pair-price losses. -/
abbrev buffer (E : Estate) := exp (10 ^ 60 * E.p)

namespace OK

variable (e : E.OK)
include e

private theorem margin : Geo.AMargin E.Ω (1 / (E.d * exp E.p)) (Geo.scale E.d)⁻¹ := by
  intro x hx y hy
  have c := e.cap ((Geo.scale E.d)⁻¹ *ᵥ (y - x))
  rw [mulVec_mulVec, mul_nonsing_inv _ (by simp), one_mulVec] at c
  rw [← add_sub_cancel x y]
  exact e.stable_Ω hx (by trop [e.d, c, hy])

/-- Check closeness by absolute costs only. -/
theorem close [Geo.CollarTheory] {Y} (r : RegularOn Y E.dom)
    (y : ∀ p ∈ E.dom, ‖Y p - E.S p‖ ≤ E.buffer / E.d ^ 2)
    (f : ∀ p ∈ E.dom, ‖E.bar Y p - E.bar E.S p‖ ≤ E.buffer / E.d) :
    E.Close Y where
  y p hp := (y p hp).trans (by trop [e.d, lin% e.p])
  size p hp := um_transfer (e.jet p hp).norm (y p hp) (by trop [e.d, e.depth, lin% e.p])
  frame p hp := (f p hp).trans (by trop [e.d, lin% e.p])
  pair {t x z} ht hx hz := by
    let Z := Y - E.S
    -- `cutoff` trades absolute for relative, given an anisotropic collar.
    have dom : MovingDomain.fibre E.dom t = E.Ω := MovingDomain.fibre_prod_of_mem ht _
    have change : IsChange E.Ω (MovingDomain.freeze E.S t) := dom ▸ e.move.slice t
    have zr : RegularOn (MovingDomain.freeze Z t) E.Ω := dom ▸ (r.sub e.move.reg).freeze t
    have := e.d
    refine Geo.CollarTheory.cutoff (by positivity)
      (by show 0 ≤ E.fee / E.d; unfold Estate.fee; positivity)
      (by simp) change e.margin zr ?_ ?_ x hx z hz
    · intro a ha
      have m : (t, a) ∈ E.dom := ⟨ht, ha⟩
      have n := e.region.isOpen.mem_nhds m
      change ‖MovingDomain.frame Z (t, a) * (MovingDomain.frame E.S (t, a))⁻¹‖ ≤ _
      rw [← Geo.bar_ratio E.d]
      change ‖E.bar (Y - E.S) (t, a) * (E.bar E.S (t, a))⁻¹‖ ≤ _
      rw [bar_sub (r.regAt n) (e.move.reg.regAt n)]
      exact (norm_matMul_le ..).trans
        (by trop [f _ m, e.inv_bound m, e.d, lin% e.room, lin% e.g])
    · intro a ha
      have m : (t, a) ∈ E.dom := ⟨ht, ha⟩
      change ‖Y (t, a) - E.S (t, a)‖ * ‖(Geo.scale E.d)⁻¹ * (MovingDomain.frame E.S (t, a))⁻¹‖ ≤ _
      rw [← Matrix.mul_inv_rev]
      change _ * ‖(E.bar E.S (t, a))⁻¹‖ ≤ _
      trop [y _ m, e.inv_bound m, e.d, lin% e.room, lin% e.g]

end OK

/-!
## Sounding the pure label

Given the output position, even just on a trial (before Euler
balance), find the nearby label realizing that position in the
pure placement, keeping analytic discs.

`sound` is a frozen-inverse correction. On the harbor ball in gauge
units it pays a strict saving off the radius by quadratic remainder.
And the pure placement's own disc control makes `sound` disc-preserving,
so one can solve by `IsBox.fixed_strict`. Taking limits of the same iterates
in families transports the analytic-disc and prism properties.
-/

open Filter Topology

/-- Read off a pure label. -/
def pick (E : Estate) (y : ST) : AsymptoticVector3 := ((MovingDomain.along E.S).invFunOn E.dom y).2

/-- Target in the needed buffer. -/
structure Target (E : Estate) (p : ST) (y : AsymptoticVector3) : Prop where
  from_dom : p ∈ E.dom
  near : ‖y - E.S p‖ ≤ E.buffer / E.d ^ 2

/-- Probe position in a normalized ball. -/
def dip (E : Estate) (p : ST) (u : AsymptoticVector3) : ST :=
  (p.1, p.2 + Geo.scale E.d *ᵥ u)

/-- Inverse iteration. -/
def sound (E : Estate) (p : ST) (y u : AsymptoticVector3) :=
  u + (E.bar E.S p)⁻¹ *ᵥ (y - E.S (E.dip p u))

/-- Gauge displacement ball for inversion. -/
def harbor (E : Estate) : Set AsymptoticVector3 := {u | ‖u‖ ≤ E.fee / E.d ^ 2}

/-- A fitted label and its guarantees. -/
structure Echo (E : Estate) (p : ST) (y q : AsymptoticVector3) : Prop where
  mem : q ∈ E.Ω
  hit : E.S (p.1, q) = y
  cost : ‖q - p.2‖ ≤ E.fee / E.d
  small : ‖E.dx * (q - p.2)‖ < 1
  tendsto : Tendsto (fun n => (E.dip p ((E.sound p y)^[n] 0)).2) atTop (𝓝 q)

namespace OK

variable (e : E.OK)
include e

theorem pick_eq {p} (hp : p ∈ E.dom) : E.pick (MovingDomain.along E.S p) = p.2 := by
  rw [pick, e.move.inj_along.leftInvOn_invFunOn hp]

theorem box : IsBox E.harbor := by
  have := e.d
  rw [harbor, um_box_eq]
  exact IsBox.closedBall (by unfold Estate.fee; positivity)

variable {p : ST} {y u : AsymptoticVector3}

theorem dip_small (hu : u ∈ E.harbor) :
    ‖E.dx * (Geo.scale E.d *ᵥ u)‖ < 1 := by
  change ‖u‖ ≤ _ at hu
  trop [hu, e.cap u, e.d, e.depth, lin% e.p]

theorem dip_mem (hp : p ∈ E.dom) (hu : u ∈ E.harbor) :
    E.dip p u ∈ E.dom :=
  ⟨hp.1, e.stable_Ω hp.2 (e.dip_small hu)⟩

theorem dip_speed {q} (hp : E.speed (p - q) < 1) (hu : u ∈ E.harbor) :
    E.speed (E.dip p u - q) < 1 := by
  rw [speed_lt_one] at *
  refine ⟨hp.1, ?_⟩
  change ‖E.dx * (p.2 + Geo.scale E.d *ᵥ u - q.2)‖ < 1
  rw [add_sub_right_comm, mul_add]
  exact um_add_lt hp.2 (e.dip_small hu)

/-- Strict harbor-radius saving on a single correction. -/
theorem sound_bound (h : E.Target p y) (hu : u ∈ E.harbor) :
    ‖E.sound p y u‖ ≤ exp (-E.p) * (E.fee / E.d ^ 2) := by
  have k := e.remainder h.from_dom u (e.dip_small hu)
  have m : E.dip p u = p + (0, Geo.scale E.d *ᵥ u) :=
    Prod.ext (add_zero _).symm rfl
  set v := E.S (E.dip p u) - E.S p - E.bar E.S p *ᵥ u
  rw [← m] at k
  have cost : ‖y - E.S p - v‖ ≤ E.buffer / E.d ^ 2 := by
    refine um_sub h.near (k.trans ?_)
    change ‖u‖ ≤ _ at hu
    trop [hu, e.d, e.depth, lin% e.room, lin% e.g]
  have eq : E.sound p y u = (E.bar E.S p)⁻¹ *ᵥ (y - E.S p - v) := by
    have d := e.det_bar h.from_dom
    rw [show y - E.S p - v = E.bar E.S p *ᵥ u + (y - E.S (E.dip p u)) by
      unfold v; abel]
    rw [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ (by simp [d]), one_mulVec]
    rfl
  rw [eq]
  exact (norm_mulVec_le ..).trans (by
    trop [cost, e.inv_bound h.from_dom, e.d, lin% e.room, lin% e.g])

theorem sound_maps (h : E.Target p y) : MapsTo (E.sound p y) E.harbor E.harbor :=
  fun _ hu => (e.sound_bound h hu).trans (by trop [e.d, lin% e.p])

theorem sound_disc {q : 𝓡 → ST} {y u : 𝓡 → AsymptoticVector3}
    (hp : p ∈ E.dom) (small : ∀ z, ‖z‖ < 1 → E.speed (q z - p) < 1)
    (hu : ∀ z, ‖z‖ < 1 → u z ∈ E.harbor)
    (dq : Disc q) (dy : Disc y) (du : Disc u) :
    Disc (fun z => E.sound (q z) (y z) (u z)) := by
  have dip : Disc (fun z => E.dip (q z) (u z)) :=
    dq.fst.prodMk (dq.snd.add ((Disc.const _).mulVec du))
  refine du.add (Disc.mulVec ?_ (dy.sub (e.disc_substitute (fun _ _ => e.lineExtensionBound_S.filed)
    (fun _ _ => .const _) dip hp (fun _ hz => e.dip_speed (small _ hz) (hu _ hz)))))
  exact e.disc_substitute (fun _ _ => e.lineExtensionBound_inv.filed)
    (fun _ _ => .const _) dq hp small

theorem hit (h : E.Target p y) :
    ∃ u ∈ E.harbor, E.S (E.dip p u) = y ∧ Tendsto (fun n => (E.sound p y)^[n] 0) atTop (𝓝 u) := by
  have rig : RigOn (E.sound p y) E.harbor :=
    fun _ d m => e.sound_disc h.from_dom (q := fun _ => p)
      (fun _ _ => by simp [speed_zero]) m (.const p) (.const y) d
  let a := Geo.rod (exp (-E.p))
  have an : ‖a‖ = exp (-E.p) := Geo.norm_rod (exp_pos _)
  have lt : ‖a‖ < 1 := by trop [an, lin% e.p]
  obtain ⟨u, m, eq, t⟩ := e.box.fixed_strict rig lt (by
    intro v hv
    rw [mem_smul_set_iff_inv_smul_mem₀ (Geo.rod_ne _)]
    change ‖_‖ ≤ _
    rw [norm_smul, norm_inv, an, inv_mul_le_iff₀ (exp_pos _)]
    exact e.sound_bound h hv)
  refine ⟨u, m, ?_, t _ e.box.zero⟩
  rw [sound, add_eq_left] at eq
  have z := congrArg (fun x => E.bar E.S p *ᵥ x) eq
  rw [mulVec_mulVec, mul_nonsing_inv _ (by simp [e.det_bar h.from_dom]),
    one_mulVec, mulVec_zero] at z
  exact (sub_eq_zero.mp z).symm

/-- Fit a target to a pure label. -/
theorem pick_hit (h : E.Target p y) : E.Echo p y (E.pick (p.1, y)) := by
  obtain ⟨u, m, eq, t⟩ := e.hit h
  have hp := e.dip_mem h.from_dom m
  have pick : E.pick (p.1, y) = (E.dip p u).2 := by rw [← eq]; exact e.pick_eq hp
  rw [pick]
  refine ⟨hp.2, eq, ?_, ?_, ?_⟩
  · simp only [dip, add_sub_cancel_left]
    change ‖u‖ ≤ _ at m
    exact (norm_mulVec_le ..).trans (by trop [m, e.d, Geo.norm_scale_le e.one_d])
  · simpa [dip] using e.dip_small m
  · have c : Continuous (fun u => (E.dip p u).2) := by unfold dip; fun_prop
    exact (c.tendsto u).comp t

/-- Sounding preserves discs of nearby target data. -/
theorem pick_disc {q : 𝓡 → ST} {y : 𝓡 → AsymptoticVector3}
    (hp : p ∈ E.dom) (small : ∀ z, ‖z‖ < 1 → E.speed (q z - p) < 1)
    (h : ∀ z, ‖z‖ < 1 → E.Target (q z) (y z))
    (dq : Disc q) (dy : Disc y) :
    Disc (fun z => E.pick ((q z).1, y z)) := by
  let u n z := (E.sound (q z) (y z))^[n] 0
  have m n z (hz : ‖z‖ < 1) : u n z ∈ E.harbor :=
    (e.sound_maps (h z hz)).iterate n e.box.zero
  have d n : Disc (u n) := by
    induction n with
    | zero => exact .const _
    | succ n ih =>
      simp only [u, Function.iterate_succ_apply']
      exact e.sound_disc hp small (m n) dq dy ih
  exact Disc.of_tendsto
    (fun n => dq.snd.add ((Disc.const _).mulVec (d n)))
    (fun z hz => (e.pick_hit (h z hz)).tendsto)

/-- Fitting through stage angles. -/
theorem pick_price {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
    {b : Banner I J} {j : Node J} {y : SymbolAlgebra.Pt I → AsymptoticVector3}
    (v : Pass b E)
    (h : Played E b j y)
    (a : ∀ p ∈ (E.stage b).S, E.Target (p.1, p.2.1) (y p)) :
    let q := fun p => E.pick (p.1, y p)
    RegularOn q (E.stage b).S ∧ ∀ p ∈ (E.stage b).S,
      JetBound (E.stage b).dirs (fun x => q x - x.2.1) p (E.fee / E.d) := by
  intro q
  have m (p) (hp : p ∈ (E.stage b).S) : q p ∈ E.Ω :=
    (e.pick_hit (a p hp)).mem
  have reg : RegularOn q (E.stage b).S := by
    refine (e.move.inverse (fun _ => e.pick_eq)).reg.comp
      (RegularOn.id.fst.prod h.reg) (fun p hp => ?_)
    exact ⟨(p.1, q p), ⟨hp.1, m p hp⟩, Prod.ext rfl (e.pick_hit (a p hp)).hit⟩
  let g := (e.stage v).region
  obtain ⟨_, j⟩ := h.jet
  have ds : DiscMap 𝓡 (E.stage b).S (E.stage b).dirs (fun x => q x - x.2.1) (E.fee / E.d) := by
    intro p hp w hw
    let x : ST := (p.1, p.2.1)
    let u : ST := (w.1, w.2.1)
    have hu : u ∈ E.dirs :=
      ⟨hw.1, (norm_fst_le ((E.stage b).cap w.2)).trans hw.2⟩
    have affine : Disc (fun z => x + z • u) := (Disc.const _).add (Disc.id.smul (.const _))
    have near (z : 𝓡) (hz : ‖z‖ < 1) : E.speed (x + z • u - x) < 1 := by
      rw [add_sub_cancel_left, speed_smul]
      trop [hz, (E.mem_dirs _).mp hu]
    have curve := e.pick_disc (a p hp).from_dom near (fun z hz => a _ (g.add_smul hp hw hz))
      affine (DiscMap.of_cjet g h.reg j hp hw).disc
    exact (curve.sub affine.snd).bdisc
      (fun _ hz => (e.pick_hit (a _ (g.add_smul hp hw hz))).cost)
  exact ⟨reg, fun _ => ds.cjet g (reg.ni.sub NearlyInternalOn.id.snd.fst)⟩

end OK

/-! ## Probe-graded fitting

At each inverse iteration we only substitute the graded displacement
into a scalar reader of the pure labels (a coordinate of the pure
placement). Its Taylor expansion converges pointwise; for preservation
of probe grading that suffices.
-/

namespace OK

local notation "Fam" => 𝓡 → 𝓡 → AsymptoticVector3

/-- Componentwise prism predicate (grading of an analytic probe). -/
def Hued (f : Fam) := ∀ i, Asymptotic.Prism (fun z x => f z x i)

private theorem fixed_hue (x : AsymptoticVector3) : Hued (fun _ _ => x) :=
  fun _ => Asymptotic.Prism.const _

private theorem Hued.add {f g} (h : Hued f) (k : Hued g) :
    Hued (fun z x => f z x + g z x) := fun i => Asymptotic.Prism.add (h i) (k i)

private theorem Hued.sub {f g} (h : Hued f) (k : Hued g) :
    Hued (fun z x => f z x - g z x) := by
  simp only [sub_eq_add_neg]
  exact h.add (fun i => (k i).neg)

private theorem Hued.act {f} (h : Hued f) (M : AsymptoticMatrix3) :
    Hued (fun z x => M *ᵥ f z x) := fun i =>
  Asymptotic.Prism.sum Finset.univ
    (fun j => Asymptotic.Prism.mul (Asymptotic.Prism.const (M i j)) (h j))

private theorem Hued.taylor {f} (h : Hued f) (n : ℕ)
    {g : AsymptoticVector3 → 𝓡} {a} (r : RegularAt g a) :
    Asymptotic.Prism (fun z x => cds univ (List.replicate n (f z x)) g a) := by
  induction n generalizing g with
  | zero => exact Asymptotic.Prism.const _
  | succ n ih =>
    have step (v : AsymptoticVector3) : cds univ (List.replicate (n + 1) v) g a =
        ∑ i, v i * cds univ (List.replicate n v) (dirDerivWithin univ (asymptoticUnitVec i) g) a := by
      rw [List.replicate_succ, cds_cons, ← dotProduct_cgrad, dotProduct]
      refine Finset.sum_congr rfl (fun i _ => congrArg _ ?_)
      exact (r.cds_dirDerivWithin _ _).symm
    simp_rw [step]
    exact Asymptotic.Prism.sum Finset.univ fun i => Asymptotic.Prism.mul (h i) (ih (r.cd _))

variable (e : E.OK)
include e

/-- Pointwise Taylor substitution (as in `Disc.substitute`). -/
theorem prism_read {g} (r : E.Reader g) {f} (h : Hued f) {a} (ha : a ∈ E.Ω)
    (s : ∀ z, ‖z‖ < 1 → ∀ x, ‖E.dx * (f z x - a)‖ < 1) :
    Asymptotic.Prism (fun z x => g (f z x)) := by
  obtain ⟨reg, A, j⟩ := r
  have r := reg.regAt (e.open_Ω.isOpen.mem_nhds ha)
  have k := h.sub (fixed_hue a)
  let term n z x := cds univ (List.replicate n (f z x - a)) g a
  refine Asymptotic.Prism.limit
    (p := fun n z x => ∑ l ∈ Finset.range n, (l.factorial : 𝓡)⁻¹ • term l z x)
    (fun n => Asymptotic.Prism.sum (Finset.range n) fun l =>
      Asymptotic.Prism.mul (Asymptotic.Prism.const _) (k.taylor l r)) ?_
  intro z hz x
  obtain ⟨t, v, hv, b, p⟩ := e.normalize (0, f z x - a)
  have fe : f z x = a + t • v.2 := by
    rw [← add_sub_cancel a (f z x)]
    rw [show f z x - a = t • v.2 from congrArg Prod.snd b]
  have ht : ‖t‖ < 1 := by rw [p, speed_space]; exact s z hz x
  have m (w) (hw : w ∈ uIcc 0 t) : a + w • v.2 ∈ E.Ω := by
    have b : ‖E.dx * v.2‖ ≤ 1 := hv.2
    exact e.stable_Ω ha (by rw [mul_smul_comm, norm_smul]; trop [dc_norm_step hw, ht, b])
  exact reg.tendsto_taylor_open' e.open_Ω.isOpen fe ht m
    (fun w hw => (j _ (m w hw)).bound_replicate hv.2)

private theorem reader {t} (ht : t ∈ E.U) (i) : E.Reader (fun x => E.S (t, x) i) := by
  exact ⟨(e.move.reg.comp ((RegularOn.const t).prod RegularOn.id) (fun _ hx => ⟨ht, hx⟩)).apply i,
    1, fun x hx => ((e.jet (t, x) ⟨ht, hx⟩).right fun _ hv => ⟨E.dirs_zero.1, hv⟩).apply i⟩

/-- Probe grading also for picked labels. -/
theorem pick_prism {p : ST} (hp : p ∈ E.dom)
    {y} (h : ∀ z, ‖z‖ < 1 → ∀ x, E.Target p (y z x))
    (k : Hued y) :
    Hued (fun z x => E.pick (p.1, y z x)) ∧
    ∀ g, E.Reader g → Asymptotic.Prism (fun z x => g (E.pick (p.1, y z x))) := by
  let u n z x := (E.sound p (y z x))^[n] 0
  let q n z x := (E.dip p (u n z x)).2
  have m n z (hz : ‖z‖ < 1) x : u n z x ∈ E.harbor :=
    (e.sound_maps (h z hz x)).iterate n e.box.zero
  have sh {n} (hu : Hued (u n)) : Hued (q n) :=
    (fixed_hue _).add (hu.act _)
  have hu (n) : Hued (u n) := by
    induction n with
    | zero => exact fixed_hue _
    | succ n ih =>
      have shade : Hued (fun z x => E.S (p.1, q n z x)) :=
        fun i => e.prism_read (e.reader hp.1 i) (sh ih) hp.2 (fun z hz x => by
          simpa [q, dip] using e.dip_small (m n z hz x))
      simp only [u, Function.iterate_succ_apply']
      exact ih.add ((k.sub shade).act _)
  have tint : Hued (fun z x => E.pick (p.1, y z x)) := fun i =>
    Asymptotic.Prism.limit (fun n => sh (hu n) i) (fun z hz x =>
      (tendsto_pi_nhds.mp (e.pick_hit (h z hz x)).tendsto) i)
  exact ⟨tint, fun _ r => e.prism_read r tint hp.2
    (fun z hz x => (e.pick_hit (h z hz x)).small)⟩

end OK
end Estate
end PressureFeedback.LayerMatching

end

end OAI.MathematicalPhysics.NavierStokes

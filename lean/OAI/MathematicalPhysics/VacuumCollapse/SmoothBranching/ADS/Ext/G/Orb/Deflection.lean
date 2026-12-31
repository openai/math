module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb.KerrRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Generating function

Stationary exterior photon normalization, continuing `KerrRay`. We
keep the radius shift by `spin*c` on the BL side, also for mixed
coordinates. From one mixed point we compute both

* the physical point (`send`, in shifted coordinates);
* the corresponding target point (`mirror`).

Indeed the polar BL type-two generating function, after subtracting
the trivial x·P term, is

`-spin*c*Pr + iris + B`

in shifted variables; `kick` collects its derivatives (in original,
unshifted variables) except for the explicit term `-spin*c` in
the Pr derivative. Here `iris` is a Kerr corrector chosen to
absorb the u²-v² oscillation.

* The main estimate is `advection_error`. The residual function
  (energy at physical point minus target Hamiltonian at target point)
  agrees with a linear advection of B minus the target correction J
  plus the metric perturbation `bill`, up to terms with prices
  strictly better than that of the metric perturbation.
  This uses longitude independence. Prepares a Picard solution.
* Both maps invert in the `Keen` estimates (`Veil` API).
* The target-to-physical map `emitFrom`, or `ship` after unshifting.
  The latter preserves the symplectic form on time slices. Applying
  this to an exact solution (`Transit`) gives, in particular, the
  exact radial Hamilton equations in transport by the target
  Hamiltonian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section
open scoped Rule

open ZoomCalc Set
open scoped FastAdd

open scoped Rapid Slots Matrix
open Tor TS Aurora OpticK

variable [Request] [Design] [Block]

abbrev FieldK := TS K → K

def iris (z : TS K) : K := -(spin ^ 2 * z.I * z.u * z.v / 144)

def kick (B : FieldK) (z : TS K) : TS K :=
  (gradTS B z + gradTS iris z) - (spin * (pr₁ z + radial (gradTS B z))) • gradTS TS.c z

def mirror (B : FieldK) (z : TS K) : TS K := z + dx (kick B z).2.2

def aim (B : FieldK) (z : TS K) : TS K := z + dp (kick B z).2.1

def jump (B : FieldK) (z : TS K) : K := spin * (z.c - (aim B z).c)

def send (B : FieldK) (z : TS K) : TS K := aim B z + jump B z • ex 1

def lurch (B : FieldK) (z : TS K) : K :=
  3 * pr₁ z / z.I * radial (gradTS B z) + z.I * (radial z - 3) / 3 * pr₁ (gradTS B z)

def advection (B : FieldK) (z : TS K) : K := difZ B z z.U + lurch B z

variable {z : TS K} {B : FieldK}

theorem angle_zero (z w : TS K) (a : lat w = 0) (b : pφ w = 0) (d : py w = 0) :
    difZ iris z w = 0 ∧ difZ TS.c z w = 0 := by
  constructor
  · rw [← difZ_const (iris z) z w]
    apply difZ_congr_line
    filter_upwards; simp [iris, u, v, I, a, b, d]
  · rw [← difZ_const (z.c) z w]
    apply difZ_congr_line; filter_upwards; simp [TS.c, I, a, b, d]

section
variable (B) (z)

theorem kick_t : (kick B z).1 = difZ B z tick := by
  change _ + difZ iris z tick - _ * difZ TS.c z tick = _
  obtain ⟨a, b⟩ := angle_zero z tick rfl rfl rfl
  rw [a, b, add_zero, mul_zero, sub_zero]; rfl

theorem kick_x (i : Fin 3) (h : lat (ex i) = 0) :
    (kick B z).2.1 i = (gradTS B z).2.1 i := by
  change _ + difZ iris z (ex i) - _ * difZ TS.c z (ex i) = _
  obtain ⟨a, b⟩ := angle_zero z (ex i) h rfl rfl
  rw [a, b, add_zero, mul_zero, sub_zero]

theorem kick_pr :
    pr₁ (kick B z) = pr₁ (gradTS B z) := by
  change _ + difZ iris z (ep 1) - _ * difZ TS.c z (ep 1) = _
  obtain ⟨a, b⟩ := angle_zero z (ep 1) rfl rfl rfl
  rw [a, b, add_zero, mul_zero, sub_zero]

theorem send_pr : pr₁ (send B z) = pr₁ z + radial (gradTS B z) := by
  simp [send, aim, ex, dp, kick_x _ _ 1 rfl]

theorem send_r : radial (send B z) = radial z + jump B z := by simp [send, aim, dp, ex]

theorem mirror_pr : pr₁ (mirror B z) = pr₁ z := by simp [mirror, dx]

theorem mirror_r : radial (mirror B z) = radial z + pr₁ (gradTS B z) :=
  congrArg _ (kick_pr ..)

theorem drag_id (e : difZ B z (ex 0) = 0) : drag (send B z) = drag (mirror B z) := by
  change lon (gradTS B z) = 0 at e
  simp [drag, send, aim, ex, dp, mirror, dx, kick_x _ _ 0 rfl, e]

end

theorem pair_combo (w a b c : TS K) (t : K) :
    w.pair (a + b - t • c) = w.pair a + w.pair b - t * w.pair c := by
  simp [pair, dotProduct_sub, dotProduct_add, dotProduct_smul]; karith

private theorem s2_price : Price (2 * S) (spin ^ 2) := by zprice []

private theorem tick_price : Price 0 (144 : K)⁻¹ := by zprice []

variable [ArcTheory] [ElemTheory]

theorem iris_fringe : Fringe daylight.pad (2 * S) iris := by
  unfold iris; simp only [div_eq_mul_inv]
  exact (((((Fringe.const s2_price).mul fringe_I).mul sky_daylight.u.fringe).mul
    sky_daylight.v.fringe).mul (.const tick_price)).neg.mono (by price [])

theorem ripple_fringe : Fringe daylight.pad (2 * S) ripple := by
  unfold ripple; simp only [div_eq_mul_inv]
  exact ((((Fringe.const s2_price).mul fringe_I).mul ((sky_daylight.u.fringe.pow 2).sub
    (sky_daylight.v.fringe.pow 2))).mul (.const tick_price)).mono (by price [])

theorem spinUp_fringe : Fringe daylight.pad (2 * S) spinUp := by
  unfold spinUp turnTerm; simp only [div_eq_mul_inv]
  have f : Fringe daylight.pad 0 (fun z => 15 * z.c ^ 2) :=
    ((Fringe.const (show Price 0 (15 : K) by zprice [])).mul (fringe_c.pow 2)).mono (by price [])
  exact ((((Fringe.const s2_price).mul ((Fringe.const (by zprice [])).add f)).mul
    (.const tick_price)).mul fringe_I).mono (by price [])

theorem U_iris (h : z.Crown) : difZ iris z z.U = ripple z := by
  unfold iris ripple; simp only [div_eq_mul_inv]
  rw [(((((HasDifZ.const _).mul (h.holAt_I.hasDifZ _)).mul (h.holAt_u.hasDifZ _)).mul
    (h.holAt_v.hasDifZ _)).mul (.const _)).neg.difZ, h.dI_U, h.du_U, h.dv_U]
  karith

theorem U_c (h : z.Crown) : difZ TS.c z z.U = 0 := by
  have t := h.d_c_mul z.U
  rw [h.dI_U, h.pp_U, mul_zero, add_zero, neg_zero] at t
  exact (mul_eq_zero.mp t).resolve_right h.I_pos.ne'

theorem kick_pair (h : z.Crown) (e : HolAt B z) (w : TS K) :
    w.pair (kick B z) = difZ B z w + difZ iris z w - spin *
      (pr₁ z + radial (gradTS B z)) * difZ TS.c z w := by
  rw [kick, pair_combo, pair_grad e, pair_grad (iris_fringe.holAt cozy_daylight h),
    pair_grad h.holAt_c]

theorem deflection (h : z.Crown) (e : HolAt B z) :
    difZ I z (send B z - z) - difZ I z (mirror B z - z) = difZ B z z.U + ripple z := by
  rw [send, aim, mirror, add_assoc, add_sub_cancel_left,
    add_sub_cancel_left, h.holAt_I.difZ_dir_add,
    h.holAt_I.difZ_dir_smul, h.flat (ex 1) rfl rfl rfl, smul_zero, add_zero,
    ← pair_grad h.holAt_I, ← pair_grad h.holAt_I]
  apply Eq.trans (b := z.U.pair (kick B z))
  · simp [dx, dp, pair, U, ham, dotProduct_comm, sub_eq_add_neg]
  rw [kick_pair h e, U_iris h, U_c h, mul_zero, sub_zero]

/-! ## Main estimate -/

abbrev reserve := 2 * H - s 272

abbrev stepPrice := reserve - W

abbrev reward := 2 * H + s 299

variable {k : Tempo} {x y : K → TS K}

structure BeamPath (k : Tempo) (x : K → TS K) (B : FieldK) : Prop where
  sway : Sway k x
  air : Air W k reserve x B

namespace BeamPath
variable (a : BeamPath k x B)
include a

omit [ArcTheory] [ElemTheory] in
theorem hol : ∀ i ∈ delta, HolAt B (x i) := fun _ h => (a.air.hol _ h).at_disc mem_disc_self

omit [ElemTheory] in
theorem grad : Swing k stepPrice (fun i => gradTS B (x i)) := a.air.grad

theorem kick_swing : Swing k stepPrice (fun i => kick B (x i)) := by
  unfold kick
  swing [a.grad, (a.sway.glare iris_fringe).grad, spin_exact, a.sway.normal,
    (a.sway.glare fringe_c).grad]

theorem reflection : Swing k stepPrice (fun i => mirror B (x i) - x i) := by
  unfold mirror; simp only [add_sub_cancel_left]; exact .pair .zero
    (.pair a.kick_swing.snd.snd .zero)

theorem momentum : Swing k stepPrice (fun i => aim B (x i) - x i) := by
  unfold aim; simp only [add_sub_cancel_left]; exact .pair .zero (.pair .zero a.kick_swing.snd.fst)

theorem jump_swing : Swing k (S + stepPrice) (fun i => jump B (x i)) := by
  have h := (a.sway.glare fringe_c).diff a.momentum (by price [])
  exact (Swing.const spin_exact.price).mul
    ((h.neg.mono (by price [])).congr (fun _ _ => neg_sub _ _))

theorem sending : Swing k stepPrice (fun i => send B (x i) - x i) := by
  have p : Price 0 (ex 1) := .pair .zero
    (.pair (price_pi_iff.mpr
      (fun _ => by simp only [Pi.single_apply]; split; exact .one; exact .zero)) .zero)
  exact (a.momentum.add ((a.jump_swing.smul (.const p)).mono (by price []))).congr
    (fun _ _ => sub_add_eq_add_sub ..)

theorem deflect : Swing k reward
    (fun i => (send B (x i)).I - (mirror B (x i)).I - (difZ B (x i) (x i).U + ripple (x i))) := by
  have h := a.sway.glare fringe_I
  refine ((((h.taylor a.sending (by price [])).sub (h.taylor a.reflection (by price []))).mono
    (by price []))).congr ?_
  intro i hi; dsimp only
  rw [← deflection (a.sway.throughout _ hi) (a.hol _ hi)]; karith

end BeamPath

def slab (z w : TS K) : K := 3 * pr₁ w ^ 2 / (2 * z.I) - z.I * (radial w - 3) ^ 2 / 6

theorem normal_slab (h : Sway k x) (d : Swing k stepPrice (fun i => y i - x i)) :
    Swing k reward (fun i => normalQ (y i) - slab (x i) (y i)) := by
  have g := h.adjust (d.mono (by price []))
  have t : Swing k reward (fun i => -((y i).I - (x i).I) *
    (3 * pr₁ (y i) ^ 2 / (2 * (y i).I * (x i).I) + (radial (y i) - 3) ^ 2 / 6)) := by
    swing [(h.glare fringe_I).diff d (by price []), h.I, g.I, h.crown.I_exact,
      g.crown.I_exact, g.normal, g.radial_shift]
  apply t.congr; intro i hi; dsimp only
  have b := (h.throughout i hi).I_pos
  have c := (g.throughout i hi).I_pos
  unfold normalQ slab
  field_simp; karith

namespace BeamPath
variable (a : BeamPath k x B)
include a

private def bits (B : FieldK) (z : TS K) : K :=
  3 * radial (gradTS B z) ^ 2 / (2 * z.I) - z.I *
    ((jump B z) ^ 2 - pr₁ (gradTS B z) ^ 2 + 2 * (radial z - 3) * jump B z) / 6

theorem lurching : Swing k reward
    (fun i => normalQ (send B (x i)) - normalQ (mirror B (x i)) - lurch B (x i)) := by
  have t : Swing k reward (fun i => bits B (x i)) := by
    unfold bits; swing [a.grad, a.sway.I, a.sway.crown.I_exact, a.jump_swing, a.sway.radial_shift]
  refine (((normal_slab a.sway a.sending).sub (normal_slab a.sway a.reflection)).add t).congr ?_
  intro i _; dsimp only
  suffices slab (x i) (send B (x i)) - slab (x i) (mirror B (x i)) - lurch B
    (x i) = bits B (x i) by karith [this]
  unfold slab lurch bits; rw [send_pr, mirror_pr, send_r, mirror_r, mul_comm 2 (x i).I]
  simp only [div_eq_mul_inv, mul_inv_rev]; karith

theorem deflection_model (e : ∀ i ∈ delta, difZ B (x i) (ex 0) = 0) : Swing k reward
    (fun i => firstTwo (send B (x i)) - model (mirror B (x i)) - advection B (x i)) := by
  have h := a.sway.glare spinUp_fringe
  have p := (h.diff a.sending (by price [])).sub (h.diff a.reflection (by price []))
  have q := (a.sway.glare ripple_fringe).diff a.sending (by price [])
  refine ((a.deflect.add a.lurching).add ((p.sub q).mono (by price []))).congr ?_
  intro i hi; dsimp only; unfold firstTwo second model advection
  karith [drag_id (x i) B (e i hi)]

end BeamPath

def goal (J : FieldK) (z : TS K) : K := model z + J z

variable {D : Set (TS K)} {sharp : Bool}

/-- A candidate correction of the mixed-coordinate generator.
Coordinates shifted! -/
structure Glint (D : Set (TS K)) (sharp : Bool) (B : FieldK) : Prop where
  keen : Keen D sharp reserve B
  lift : LiftsOn B D

namespace Glint
variable (g : Glint D sharp B) (r : Region D)
include g r

theorem path (t : k = 0 ∨ sharp = true) (h : x 0 ∈ D) (u : Sway k x) :
    BeamPath k x B := ⟨u, g.keen.air r t h u⟩

theorem sending : Keen D sharp stepPrice (fun z => send B z - z) :=
  fun _ t _ h u => (g.path r t h u).sending

theorem reflection : Keen D sharp stepPrice (fun z => mirror B z - z) :=
  fun _ t _ h u => (g.path r t h u).reflection

theorem emit (h : z ∈ D) : send B z ∈ disc W z := by zprice [(g.sending r).price r h]

theorem face (h : z ∈ D) : mirror B z ∈ disc W z := by zprice [(g.reflection r).price r h]

theorem grad : Keen D sharp stepPrice (gradTS B) := fun _ t _ h u => (g.path r t h u).grad

theorem hol (h : z ∈ D) : HolAt B z := (g.keen.hol r h).at_disc mem_disc_self
end Glint

variable {J : FieldK}

theorem keen_model : Keen D sharp 0 model := by
  intro _ _ _ _ h; unfold model; swing [h.I, h.drag_swing, h.spinUp_swing, h.normalQ_swing]

theorem Glint.target (g : Glint D sharp J) : Keen D sharp 0 (goal J) :=
  fun _ t _ h u => (keen_model t h u).add ((g.keen t h u).mono (by price []))

section
variable [Aurora]

def residual (B J : FieldK) (z : TS K) : K := nilK (send B z) - goal J (mirror B z)

variable [Sound] [Silo.Warden.LowTheory]

/-- Advection plus metric perturbation, to better than the
metric perturbation price. -/
theorem advection_error (g : Glint D sharp B) (r : Vista D)
    (e : ∀ z ∈ D, difZ B z (ex 0) = 0) (j : Glint D sharp J) :
    Keen D sharp reward (fun z => residual B J z - advection B z + J z - bill z) := by
  intro k t x h u
  have a := g.path r.toRegion t h u
  have f := a.deflection_model (fun _ i => e _ (r.along h u i))
  have c := (r.residual sharp) t (x := fun i => send B (x i)) (r.thick _ h (g.emit r.toRegion h))
    (u.adjust (a.sending.mono (by price [])))
  have b := ((r.keen_bill sharp).air r.toRegion t h u).diff a.sending (by price [])
  have d := (j.keen.air r.toRegion t h u).diff a.reflection (by price [])
  refine (((f.add (c.mono (by price []))).add (b.mono (by price []))).sub
    (d.mono (by price []))).congr ?_
  intro i _; dsimp only; unfold residual goal; karith
end

omit [ElemTheory] in
theorem lifts_grad {M : Mesh (TS K)} {p : ℝ} (h : Fringe M.pad p B)
    (m : M.Cozy) : LiftsOn (gradTS B) M.s := by
  have sing (i : Fin 3) : Price 0 (Pi.single i (1 : K) : Fin 3 → K) := price_pi_iff.mpr
    (fun j => by simp only [Pi.single_apply]; split; exact .one; exact .zero)
  exact .pair (h.diff m (by zprice [])).lift
    (.pair (.pi (fun i => (h.diff m (by zprice [sing i])).lift))
      (.pi (fun i => (h.diff m (by zprice [sing i])).lift)))

omit [ArcTheory] [ElemTheory] in
theorem Region.sub (r : Region D) : D ⊆ daylight.pad.s := fun _ e => r.crown _ e

theorem lifts_model (r : Region D) : LiftsOn model D := by
  have i := fringe_I.lift.mono r.sub
  have d : LiftsOn drag D := .div ((LiftsOn.const _).mul (LiftsOn.id.snd.snd.apply 0))
    (.const _) (by intros; norm_num)
  exact ((i.add d).add (spinUp_fringe.lift.mono r.sub)).add (
    .sub (.div ((LiftsOn.const _).mul ((LiftsOn.id.snd.snd.apply 1).pow 2))
      ((LiftsOn.const _).mul i) (fun _ h => mul_ne_zero (by norm_num) (r.crown _ h).I_pos.ne'))
      (.div (i.mul (((LiftsOn.id.snd.fst.apply 1).sub (.const _)).pow 2))
        (.const _) (by intros; norm_num)))

namespace Glint
variable (g : Glint D sharp B) (r : Region D)
include g r

theorem lifts_kick : LiftsOn (kick B) D :=
  let b := lifts_grad (g.keen.fringe r g.lift) (Mesh.cozy_disc r.thick)
  (b.add ((lifts_grad iris_fringe cozy_daylight).mono r.sub)).sub (((LiftsOn.const _).mul
    ((LiftsOn.id.snd.snd.apply 1).add (b.snd.fst.apply 1))).smul
      ((lifts_grad fringe_c cozy_daylight).mono r.sub))

theorem lifts_mirror : LiftsOn (mirror B) D := .add .id
    (.pair (.const _) (.pair (g.lifts_kick r).snd.snd (.const _)))

theorem aim_close (h : z ∈ D) : aim B z ∈ disc W z := by
  have t : Keen D sharp stepPrice (fun z => aim B z - z) :=
    fun _ e _ u a => (g.path r e u a).momentum
  zprice [t.price r h]

theorem lifts_send : LiftsOn (send B) D :=
  let a : LiftsOn (aim B) D := .add .id
    (.pair (.const _) (.pair (.const _) (g.lifts_kick r).snd.fst))
  let b := fringe_c.lift.mono r.sub
  a.add (((LiftsOn.const _).mul (b.sub (b.comp a (fun _ e => r.thick _ e (g.aim_close r e))))).smul
    (.const _))
end Glint

variable [Aurora]

theorem lifts_residual (g : Glint D sharp B) (h : Glint D sharp J) (r : Region D)
    (l : LiftsOn nilK D) : LiftsOn (residual B J) D :=
  (l.comp (g.lifts_send r) (fun _ u => r.thick _ u (g.emit r u))).sub
    (((lifts_model r).add h.lift).comp (g.lifts_mirror r) (fun _ u => r.thick _ u (g.face r u)))

section

omit [ArcTheory] [ElemTheory]

omit [Aurora] in
theorem grad_congr {F G : FieldK} (e : F =ᶠ[nhdsZ z] G) : gradTS F z = gradTS G z :=
  Prod.ext (difZ_congr e _)
    (Prod.ext (funext (fun _ => difZ_congr e _)) (funext (fun _ => difZ_congr e _)))

theorem residual_congr {B' J' : FieldK}
    (e : B =ᶠ[nhdsZ z] B') (f : J (mirror B z) = J' (mirror B z)) :
    residual B J z = residual B' J' z := by
  unfold residual goal
  rw [f]
  unfold send jump mirror aim kick
  rw [grad_congr e]
end

variable [Sound] [Silo.Warden.LowTheory]

theorem arc_residual (r : Vista D) {F G : K → FieldK} {J' : FieldK}
    (h : z ∈ D) (g : ∀ i ∈ delta, Glint D false (F i))
    (kick_grad : Arc (fun i => gradTS (F i) z)) (e : ∀ i ∈ delta, EqOn (G i) (J + i • J') D)
    (j : Glint D false J) (j' : Glint D false J') :
    Arc (fun i => residual (F i) (G i) z) := by
  have rr := r.toRegion
  have a : Arc (fun i => kick (F i) z) :=
    (kick_grad.add (.const _)).sub
      (((Arc.const _).mul ((Arc.const _).add (kick_grad.snd.fst.apply 1))).smul (.const _))
  have b : Arc (fun i => aim (F i) z) := .add (.const _)
    (.pair (.const _) (.pair (.const _) a.snd.fst))
  have c : Arc (fun i => (aim (F i) z).c) := fringe_c.hol_disc cozy_daylight (rr.sub h) b
    (fun _ u => (mem_disc.mpr
      ((mem_disc.mp ((g _ u).aim_close rr h)).mono (show 0 ≤ W by price []))))
  have d : Arc (fun i => send (F i) z) := b.add
    (((Arc.const _).mul ((Arc.const _).sub c)).smul (.const _))
  have m : Arc (fun i => mirror (F i) z) := .add (.const _)
    (.pair (.const _) (.pair a.snd.snd (.const _)))
  have maps := fun i u => (g i u).face rr h
  refine ((r.keen_nilK false).hol rr h d (fun _ u => (g _ u).emit rr h)).sub ?_
  refine ((j.target.hol rr h m maps).add (.smul .id (j'.keen.hol rr h m maps))).congr ?_
  intro i u; dsimp only; unfold goal; rw [add_assoc, e _ u (rr.thick _ h (maps _ u))]; rfl

end

/-! ## Inversion -/

open ZoomCalc Set
open scoped FastAdd Rapid Slots Matrix
open Tor TS Aurora
variable [Request] [Design] [Block]

abbrev Shift := TS K → TS K

structure Veil (D : Set (TS K)) (f : Shift) : Prop extends Region D where
  keen : Keen D true stepPrice (fun z => f z - z)
  lift : LiftsOn f D

def flick (f : Shift) (z : TS K) : Shift := fun y => z - (f y - y)

def clarify (f : Shift) (z : TS K) : TS K := fixedZ (flick f z) (disc W z)

variable [ArcTheory] [ElemTheory] {D : Set (TS K)} {f : Shift} {z : TS K}

namespace Veil
variable (a : Veil D f)
include a

theorem hol (h : z ∈ D) : HolAt f z := by
  simpa only [sub_add_cancel] using ((a.keen.hol a.toRegion h).at_disc mem_disc_self).add .id

section

omit [ArcTheory] [ElemTheory]

theorem near (h : z ∈ D) : f z ∈ disc W z := by zprice [a.keen.price a.toRegion h]

theorem mem : MapsTo f D D := fun _ h => a.thick _ h (a.near h)

theorem flick_price (h : z ∈ D) : ∀ y ∈ disc W z, Price stepPrice (flick f z y - z) := by
  intro y e
  unfold flick
  simpa using (a.keen.price a.toRegion (a.thick _ h e)).neg
end

theorem flick_lip (h : z ∈ D) : PriceLip (stepPrice - W) (flick f z) (disc W z) :=
  ((Hol.const _).sub (a.keen.hol a.toRegion h)).priceLip_disc_sub (a.flick_price h)

theorem basin (h : z ∈ D) : BasinZ (flick f z) (disc W z) :=
  .of_disc (a.flick_lip h) (by price []) (by zprice [a.flick_price h _ mem_disc_self])

theorem right (h : z ∈ D) : f (clarify f z) = z := by
  have g : flick f z (clarify f z) = clarify f z := (a.basin h).fixed
  unfold flick at g
  rw [sub_sub_eq_add_sub, sub_eq_iff_eq_add, add_comm, add_right_inj] at g
  exact g.symm

theorem left (h : z ∈ D) : clarify f (f z) = z :=
  (a.basin (a.mem h)).eq (by rw [disc_eq (a.near h)]; exact mem_disc_self) (by simp [flick])

variable {k : Tempo} {x : K → TS K}

omit [ArcTheory] [ElemTheory] in
theorem swing (h : x 0 ∈ D) (p : Sway k x) : Swing k stepPrice
    (fun i => f (x i) - x i) := a.keen (.inr rfl) h p

theorem sway (h : x 0 ∈ D) (p : Sway k x) : Sway k (fun i => f (x i)) :=
  p.adjust ((a.swing h p).mono (by price []))

theorem comp {g : Shift} (b : Veil D g) : Veil D (fun z => f (g z)) := by
  refine ⟨a.toRegion, ?_, a.lift.comp b.lift b.mem⟩
  intro _ _ x h p
  simpa using (a.swing (x := fun i => g (x i)) (b.mem h) (b.sway h p)).add (b.swing h p)

theorem iterate (n : ℕ) : Veil D (fun z => (flick f z)^[n] z) := by
  induction n with
  | zero =>
    refine ⟨a.toRegion, ?_, .id⟩
    intro _ _ x _ _
    simp only [Function.iterate_zero_apply, sub_self]; exact .zero
  | succ n ih =>
    simp only [Function.iterate_succ_apply', flick]
    refine ⟨a.toRegion, ?_, LiftsOn.id.sub ((a.lift.comp ih.lift ih.mem).sub ih.lift)⟩
    intro _ _ x h p
    simpa using (a.swing (x := fun i => (flick f (x i))^[n] (x i)) (ih.mem h) (ih.sway h p)).neg

open Filter

theorem inverse : Veil D (clarify f) := by
  refine ⟨a.toRegion, ?_, LiftsOn.limit ?_⟩
  · intro _ _ x h p
    apply Swing.limit (L := atTop) (U := fun n i => (flick f (x i))^[n] (x i) - x i)
      (Eventually.of_forall fun n => (a.iterate n).swing h p)
    intro i u
    exact LimZ.sub ((a.basin (a.along h p u)).convs mem_disc_self) (.const _)
  · intro p
    obtain ⟨n, e⟩ := exists_nat_gt (p / (stepPrice - W))
    rw [div_lt_iff₀ (by price [])] at e
    refine ⟨_, (a.iterate n).lift, fun z h => ?_⟩
    have d := (a.basin h).price_iterate (a.flick_lip h) mem_disc_self
      (a.flick_price h _ mem_disc_self) n
    rw [← neg_sub]
    exact d.neg.mono (e.le.trans (le_add_of_nonneg_left (by price [])))

end Veil

omit [ArcTheory] [ElemTheory] in
theorem Region.wide (r : Region D) : WideZ D := ⟨W, r.thick⟩

theorem Veil.d_right (a : Veil D f) (h : z ∈ D) (v : TS K) :
    difZ f (clarify f z) (difZ (clarify f) z v) = v := by
  rw [← (a.hol (a.inverse.mem h)).difZ_comp (a.inverse.hol h)]
  apply Eq.trans (difZ_congr (g := fun x => x) ?_ v)
  · exact difZ_id _ _
  · filter_upwards [a.wide.near h] with _ e using a.right e

/-! ## Exact equations -/

def mast (z : TS K) : TS K := z + (spin * z.c) • ex 1

def castBack (B : FieldK) : Shift := clarify (mirror B)

def emitFrom (B : FieldK) (z : TS K) : TS K := send B (castBack B z)

def ship (B : FieldK) (z : TS K) : TS K := mast (emitFrom B z)

def sympl (v w : TS K) : K := v.2.1 ⬝ᵥ w.2.2 - w.2.1 ⬝ᵥ v.2.2

variable {B : FieldK}

namespace Glint
variable (g : Glint D true B) (r : Region D)
include g r

theorem pilot : Veil D (send B) := ⟨r, g.sending r, g.lifts_send r⟩

theorem glass : Veil D (mirror B) := ⟨r, g.reflection r, g.lifts_mirror r⟩

theorem returnTrip : Veil D (castBack B) := (g.glass r).inverse

theorem output : Veil D (emitFrom B) := (g.pilot r).comp (g.returnTrip r)

end Glint

section

omit [ArcTheory] [ElemTheory]
variable (z) (B)

theorem mast_send : mast (send B z) = (z + dp (kick B z).2.1) + (spin * z.c) • ex 1 := by
  rw [mast, send, c_plus, add_assoc, ← add_smul, jump, mul_sub, sub_add_cancel]; rfl

theorem kick_send : kick B z = gradTS B z + gradTS iris z -
    (spin * pr₁ (send B z)) • gradTS TS.c z := by rw [send_pr]; rfl

theorem time_send : (send B z).1 = z.1 := by simp [send, aim, dp, ex]

theorem time_mirror : (mirror B z).1 = z.1 := by simp [mirror, dx]

theorem pair_flex (v a b c d : TS K) (x y : K) :
    v.pair (a + b - (x • c + y • d)) = v.pair a + v.pair b - x * v.pair c - y * v.pair d := by
  simp [pair, dotProduct_sub, dotProduct_add, dotProduct_smul]; karith
end

theorem d_mast (h : z.Crown) (v : TS K) : difZ mast z v = v + (spin * difZ TS.c z v) • ex 1 := by
  unfold mast; simpa using
    (HasDifZ.id.add (((HasDifZ.const spin).mul (h.holAt_c.hasDifZ v)).smul (.const (ex 1)))).difZ

theorem hol_mast (h : z.Crown) : HolAt mast z := HolAt.id.add
    (((HolAt.const _).mul h.holAt_c).smul (.const _))

namespace Glint
variable (g : Glint D true B) (r : Region D) (h : z ∈ D)
include g r h

theorem kick_hol : HolAt (kick B) z :=
  let b := holAt_grad (g.hol r h)
  (b.add (holAt_grad (iris_fringe.holAt cozy_daylight (r.sub h)))).sub
    (((HolAt.const _).mul ((HolAt.id.snd.snd.apply 1).add (b.snd.fst.apply 1))).smul
    (holAt_grad (r.crown _ h).holAt_c))

theorem Hess (v w : TS K) :
    v.pair (difZ (kick B) z w) + spin * difZ TS.c z v * pr₁ (difZ (send B) z w) =
    w.pair (difZ (kick B) z v) + spin * difZ TS.c z w * pr₁ (difZ (send B) z v) := by
  have f := g.hol r h
  have i := iris_fringe.holAt cozy_daylight (r.sub h)
  have c := (r.crown _ h).holAt_c
  have s := (g.pilot r).hol h
  rw [show kick B = _ from funext (fun x => kick_send x B)]
  have step := fun p => ((((holAt_grad f).hasDifZ p).add ((holAt_grad i).hasDifZ p)).sub
    (((HasDifZ.const spin).mul ((s.hasDifZ p).snd.snd.apply 1)).smul
      ((holAt_grad c).hasDifZ p))).difZ
  rw [step v, step w, pair_flex, pair_flex, pair_grad c, pair_grad c,
    pair_difZ_grad f w, pair_difZ_grad i w, pair_difZ_grad c w]
  karith

theorem d_out (v : TS K) : difZ mast (send B z) (difZ (send B) z v) =
    v + dp (difZ (kick B) z v).2.1 + (spin * difZ TS.c z v) • ex 1 := by
  rw [← (hol_mast (r.crown _ ((g.pilot r).mem h))).difZ_comp ((g.pilot r).hol h),
    funext (fun x => mast_send x B)]
  unfold dp
  rw [((HasDifZ.id.add
    (.pair (.const _) (.pair (.const _) (((g.kick_hol r h).hasDifZ v).snd.fst)))).add
    (((HasDifZ.const spin).mul ((r.crown _ h).holAt_c.hasDifZ v)).smul (.const _))).difZ]
  simp

theorem d_mirror (v : TS K) : difZ (mirror B) z v = v + dx (difZ (kick B) z v).2.2 :=
  (HasDifZ.id.add (.pair (.const _) (.pair (((g.kick_hol r h).hasDifZ v).snd.snd) (.const _)))).difZ

theorem symplectic (v w : TS K) (ev : v.1 = 0) (ew : w.1 = 0) :
    sympl (difZ mast (send B z) (difZ (send B) z v)) (difZ mast (send B z) (difZ (send B) z w)) =
    sympl (difZ (mirror B) z v) (difZ (mirror B) z w) := by
  have pr (u : TS K) : pr₁ (difZ (send B) z u) = pr₁ u + radial (difZ (kick B) z u) := by
    have t := g.d_out r h u
    rw [d_mast (r.crown _ ((g.pilot r).mem h))] at t
    simpa [ex, dp] using congrArg (fun y => pr₁ y) t
  rw [g.d_out r h, g.d_out r h, g.d_mirror r h, g.d_mirror r h]
  have a := g.Hess r h v w
  rw [pr, pr] at a
  simp [sympl, ex, dp, dx]
  rw [pair, pair, ev, ew, dotProduct_comm v.2.2, dotProduct_comm w.2.2] at a
  karith [a]

theorem ship_hol : HolAt (ship B) z :=
  alongZ (f := emitFrom B) (g := mast) ((g.output r).hol h)
    (hol_mast (r.crown _ ((g.output r).mem h)))

theorem ship_form (v w : TS K) (ev : v.1 = 0) (ew : w.1 = 0) :
    sympl (difZ (ship B) z v) (difZ (ship B) z w) = sympl v w := by
  let y := castBack B z
  let d := difZ (castBack B) z
  have e : y ∈ D := (g.returnTrip r).mem h
  have ship_d (u : TS K) : difZ (ship B) z u = difZ mast (send B y) (difZ (send B) y (d u)) := by
    unfold ship
    rw [(hol_mast (r.crown _ ((g.output r).mem h))).difZ_comp ((g.output r).hol h)]
    unfold emitFrom
    have t : HolAt (send B) (castBack B z) := (g.pilot r).hol e
    rw [t.difZ_comp ((g.returnTrip r).hol h)]
  have m (u : TS K) : difZ (mirror B) y (d u) = u := (g.glass r).d_right h _
  have e' (u : TS K) : (d u).1 = u.1 := by
    have p := m u
    rw [g.d_mirror r e] at p
    simpa [dx] using congrArg Prod.fst p
  rw [ship_d, ship_d, g.symplectic r e _ _ ((e' _).trans ev) ((e' _).trans ew), m, m]

theorem image_time : (emitFrom B z).1 = z.1 := by
  rw [emitFrom, time_send, ← time_mirror (castBack B z) B, castBack, (g.glass r).right h]

theorem d_time (w : TS K) : (difZ (emitFrom B) z w).1 = w.1 := by
  rw [← (((g.output r).hol h).hasDifZ w).fst.difZ]
  apply Eq.trans (difZ_congr (g := fun z => z.1) ?_ w)
  · exact HasDifZ.id.fst.difZ
  filter_upwards [r.wide.near h] with _ e using g.image_time r e

end Glint

theorem Veil.onto (a : Veil D f) (h : z ∈ D) (v : TS K) : ∃ u, difZ f z u = v := by
  have t := a.d_right (a.mem h) v
  rw [a.left h] at t
  exact ⟨_, t⟩

omit [ElemTheory] in
theorem ham_form (h : HolAt B z) (v : TS K) (e : v.1 = 0) :
    sympl (ham B z) v = difZ B z v := by
  rw [← pair_grad h, pair, e]
  simp [sympl, ham]
  rw [dotProduct_comm _ v.2.2]; karith

variable [Aurora]

structure Transit (D : Set (TS K)) (B J : FieldK) : Prop extends Vista D where
  generator : Glint D true B
  target : Glint D true J
  equation : ∀ z ∈ D, residual B J z = 0

namespace Transit
variable {J : FieldK} (a : Transit D B J) (h : z ∈ D)
include a h

theorem conserved : nilK (emitFrom B z) = goal J z := by
  have c := a.equation _ ((a.generator.returnTrip a.toRegion).mem h)
  rw [residual, castBack, (a.generator.glass a.toRegion).right h] at c
  exact sub_eq_zero.mp c

theorem goal_hol : HolAt (goal J) z := (a.target.target.hol a.toRegion h).at_disc mem_disc_self

omit h in
theorem output : Veil D (emitFrom B) := a.generator.output a.toRegion

variable [Sound] [Silo.Warden.LowTheory]

theorem geo (v : TS K) (e : v.1 = 0) :
    sympl (difZ (ship B) z (ham (goal J) z)) (difZ mast (emitFrom B z) v) =
      difZ nilK (emitFrom B z) v := by
  obtain ⟨u, rfl⟩ := a.output.onto h v
  rw [a.generator.d_time a.toRegion h] at e
  rw [← (hol_mast (a.crown _ (a.output.mem h))).difZ_comp (a.output.hol h),
    ← (((a.keen_nilK true).hol a.toRegion (a.output.mem h)).at_disc mem_disc_self).difZ_comp
      (a.output.hol h)]
  rw [show (fun x => mast (emitFrom B x)) = ship B from rfl,
    a.generator.ship_form a.toRegion h _ _ rfl e,
    ham_form (a.goal_hol h) u e]
  symm
  apply difZ_congr
  filter_upwards [a.wide.near h] with _ b using a.conserved b

theorem geo_r :
    radial (difZ (ship B) z (ham (goal J) z)) = difZ nilK (emitFrom B z) (ep 1) := by
  rw [← a.geo h _ rfl, d_mast (a.crown _ (a.output.mem h)), (angle_zero _ (ep 1) rfl rfl rfl).2,
    mul_zero, zero_smul, add_zero, sympl]
  simp [ep]

theorem geo_p :
    pr₁ (difZ (ship B) z (ham (goal J) z)) = -difZ nilK (emitFrom B z) (ex 1) := by
  rw [← a.geo h _ rfl, d_mast (a.crown _ (a.output.mem h)), (angle_zero _ (ex 1) rfl rfl rfl).2,
    mul_zero, zero_smul, add_zero, sympl]
  simp [ex]

end Transit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb

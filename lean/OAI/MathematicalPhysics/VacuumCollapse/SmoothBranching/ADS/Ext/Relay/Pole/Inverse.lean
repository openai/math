module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Label

/-!
# The polar chart

Invert by contraction against the *straight* winding model.
Obtain derivative and Lipschitz estimates in both directions.
All in explicitly scaled coordinates, useful in particular
for secular sensitivity and width estimates.

Fix a cap and a background event (including spectator).
* `Chamber` opens a big box of shot parameters, using the
  kinetic engine `Lode`.
* `Fan.decode` inverts on a box in scaled space (`hold`).
* `Chamber.arc_decode` handles even jointly analytic widths
  (family with varying spectator).
* With the chart in hand we define the heading and (on overlap)
  angle functions. They are the essential measurements for
  detecting alignment between polar layer and wall. We prove in
  `Seam` the angle section rates and in particular strict transversality.

We work in K. At the real (or hyperreal) level we do not need
an inverse or smoothness of a chart. For rendering the K inverse,
a fixed-point selector on raw candidate trajectories suffices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VBrace ZoomCalc.Brace

section
open scoped ZoomCalc.ZRead
open Ultra ZoomCalc DSL ZoomCalc.Cart Filter Set

variable [Zoom]

open ZoomCalc.BigZ
open scoped Matrix

/-! ## Quantitative secants -/

section
variable {X Y : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]

/-- Closed under linear interpolation. -/
def Solid (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : K) 1, y + t • (x-y) ∈ S

variable [GenericTheory] [ArcTheory]

theorem dif_bound {f : X → Y} {x : X} (h : HolAt f x) {C : K}
    (bound : ∀ v, size v ≤ 1 → size (difZ f x v) ≤ C) (v : X) :
    size (difZ f x v) ≤ C * size v := by
  obtain rfl | hv := eq_or_ne v 0
  · rw [difZ_dir_zero, size_zero, size_zero, mul_zero]
  have p := size_pos.mpr hv
  have e : size ((size v)⁻¹ • v) ≤ 1 := by
    rw [size_smul, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
  have t := bound _ e
  rw [h.difZ_dir_smul, size_smul, abs_of_pos (inv_pos.mpr p),
    inv_mul_le_iff₀ p, mul_comm] at t
  exact t

variable [IntegrationTheory]
  {X' Y' : Type} [Reps X X'] [Reps Y Y']
  [AddCommGroup X'] [Module ℝ X'] [RepsCart X X']
  [AddCommGroup Y'] [Module ℝ Y'] [RepsCart Y Y']

theorem Solid.lip {S : Set X} {f : X → Y} {C : K}
    (s : Solid S) (lifts : LiftsOn f S)
    (h : ∀ x ∈ S, HolAt f x)
    (bound : ∀ x ∈ S, ∀ v, size v ≤ 1 → size (difZ f x v) ≤ C) :
    SizeLip C f S := by
  intro x hx y hy
  have d z hz := dif_bound (h z hz) (bound z hz) (x-y)
  refine size_le_iff.mpr ⟨(size_nonneg _).trans (d _ hx), fun i => ?_⟩
  let L : Y →ₗ[K] K := (LinearMap.proj i).comp coord.toLinearMap
  let p (t : K) := y + t • (x-y)
  have l : Lifts L :=
    ⟨fun z => RepsCart.coord z i, fun _ _ _ hz => RepsCart.reads_iff.mp hz i⟩
  have m : LiftsOn (fun t => L (f (p t))) (Icc 0 1) :=
    (lifts.comp ((LiftsOn.const y).add (LiftsOn.id.smul (.const _)))
      (fun _ ht => s x hx y hy _ ht)).post l
  have tp (t : K) : Tip t 1 p (x-y) :=
    (((Tip.id t 1).smul (.const (x-y))).constAdd y).set (by simp)
  obtain ⟨t, ht, e⟩ := mean_valueZ zero_lt_one m fun t ht =>
    ((tp t).through (h _ (s x hx y hy t (Ioo_subset_Icc_self ht)))).dif.linear L
  rw [show p 1 = x by simp [p], show p 0 = y by simp [p], sub_zero, mul_one] at e
  change |L _| ≤ _
  rw [map_sub, e]
  exact (abs_coord_le_size _ i).trans (d _ (s x hx y hy t (Ioo_subset_Icc_self ht)))
end

theorem interp_abs {x y c t : K} (hx : |x| ≤ c) (hy : |y| ≤ c)
    (ht : t ∈ Icc 0 1) : |y + t * (x-y)| ≤ c := by
  rw [show y + t*(x-y) = t • x + (1-t) • y by rw [smul_eq_mul, smul_eq_mul]; ring]
  exact abs_le.mpr (convex_Icc (-c) c (abs_le.mp hx) (abs_le.mp hy) ht.1
    (sub_nonneg.mpr ht.2) (add_sub_cancel ..))

theorem cabin_box {b : V4 K} (h : b ∈ cabin) :
    (|b 1| ≤ 0.95 ∧ |b 2| ≤ 2) ∧ |b 3| ≤ 2 := h

theorem cabin_solid : Solid cabin := by
  intro b hb c hc t ht
  exact ⟨⟨interp_abs hb.1.1 hc.1.1 ht, interp_abs hb.1.2 hc.1.2 ht⟩,
    interp_abs hb.2 hc.2 ht⟩

/-! ## Straight inverse -/

def unroll {A : Type} [Field A] (o : Tools A) (x : V4 A) : V4 A :=
  let w := omega o (x 1)
  ![x 0, x 1, J w ⬝ᵥ y x, w ⬝ᵥ y x]

theorem line_unroll (x : V4 K) : line (unroll gloss x) = x := by
  let w := omega gloss (x 1)
  refine ext4' rfl rfl ?_
  rw [line, y_put]
  change (J w ⬝ᵥ y x) • J w + (w ⬝ᵥ y x) • w = _
  rw [add_comm, resolve, omega_dot, one_smul]

theorem unroll_line (b : V4 K) : unroll gloss (line b) = b := by
  rw [unroll, line]
  rw [y_put, put_one, dotProduct_add, dotProduct_smul, J_dot_J]
  simp only [dotProduct_add, dotProduct_smul, J_dot_self, dot_self_J, omega_dot,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  exact ext4 rfl rfl rfl rfl

def rawLine (b : V4 ℝ) :=
  let w := omega plain (b 1)
  put (b 0) (b 1) (b 2 • J w + b 3 • w)

theorem model_line : Models line rawLine := by
  unfold line rawLine
  zread [model_put, model_J, model_omega]

theorem model_unroll : Models (unroll gloss) (unroll plain) := by
  unfold unroll
  zread [model_J, model_y, model_omega]

section
variable [ArcTheory] [ElemTheory]

theorem unroll_tip (x v : V4 K) :
    let w := omega gloss (x 1)
    let d := (wind * v 1) • J w
    Tip x v (unroll gloss)
      ![v 0, v 1, (J d ⬝ᵥ y x) + (J w ⬝ᵥ y v), (d ⬝ᵥ y x) + (w ⬝ᵥ y v)] := by
  have h := Tip.id x v
  have g := (h.atIdx 1).head
  exact Tip.vec4 (h.atIdx 0) (h.atIdx 1) (g.turn.dot h.tailY) (g.dot h.tailY)

theorem unroll_dif (x : V4 K) (hx : size (y x) ≤ 10) (v) (hv : size v ≤ 1) :
    size (difZ (unroll gloss) x v) ≤ 10^7 := by
  rw [(unroll_tip x v).val, Sizes.four]
  vbrace expanding [wind] [hx, omega_size (x 1), hv]

variable [GenericTheory] [IntegrationTheory]

theorem unroll_lip : SizeLip (10^7) (unroll gloss) {x | size (y x) ≤ 10} := by
  have c : Solid {x : V4 K | size (y x) ≤ 10} := by
    intro x hx z hz t ht
    rw [mem_ofPred, Sizes.two, max_le_iff] at hx hz ⊢
    exact ⟨interp_abs hx.1 hz.1 ht, interp_abs hx.2 hz.2 ht⟩
  exact c.lip ⟨_, model_unroll.mono (subset_univ _)⟩ (fun x _ => (unroll_tip x 0).hol)
    unroll_dif
end

/-! ## The chart and the chamber -/

/-- Target slab in scaled position coordinates. -/
def hold : Set (V4 K) := {x | |x 1| ≤ 0.925 ∧ a x ≤ 1.5}

theorem hold_box {x} (h : x ∈ hold) : |x 1| ≤ 0.925 ∧ a x ≤ 1.5 := h

theorem hold_ball {x} (h : x ∈ hold) {b} (e : size (b - unroll gloss x) ≤ 0.01) :
    b ∈ cabin := by
  have s := a_line (unroll gloss x)
  rw [line_unroll] at s
  have t : unroll gloss x 1 = x 1 := rfl
  change (|b 1| ≤ 0.95 ∧ |b 2| ≤ 2) ∧ |b 3| ≤ 2
  vbrace [hold_box h, t, e, s]

namespace Fan
variable (F : Fan K)

def fault (b : V4 K) := F.Z b - line b

/-- Iterate to correct the straight inverse by moving the
argument: at a fixed point `b`, thus, `line b = x - fault b`. -/
def step (x b : V4 K) := unroll gloss (x - F.fault b)

/-- Decoder on the hold (and left inverse anywhere on the cabin). -/
def decode (x : V4 K) := fixedZ (F.step x) cabin

end Fan

/-- Raw decoder uses a cluster point selector for iterates.
Input: raw position as a function of normalized shot parameters. -/
def rawDecode (Z : V4 ℝ → V4 ℝ) (x : V4 ℝ) : V4 ℝ :=
  Render.fixed (fun b => unroll plain (x - (Z b - rawLine b))) (unroll plain x)

/-- The kinetic kinematics and liftability needed here. -/
structure Chamber (F : Fan K) : Prop where
  lifts : LiftsOn F.Z cabin
  hol {b} : b ∈ cabin → HolAt F.Z b
  straight {b} : b ∈ cabin → Error F.Z line b (1/10^18)
  direction {b} : b ∈ cabin → Error F.V pointing b (1/10^18)
  liftsV : LiftsOn F.V cabin

section
variable [ArcTheory] [ElemTheory]

theorem line_hol (b : V4 K) : HolAt line b := (Tip.id b 0).chord.hol

theorem line_dif (b v : V4 K) : difZ line b v = dline b v := (Tip.id b v).chord.val

end

theorem line_pos {b : V4 K} (hb : b ∈ cabin) : size (y (line b)) ≤ 4 := by
  vbrace expanding [line] [cabin_box hb, omega_size (b 1)]

theorem dline_bound {b v : V4 K} (hb : b ∈ cabin) (hv : size v ≤ 1) :
    size (dline b v) ≤ 10^6 := by
  vbrace expanding [dline, wind] [cabin_box hb, hv, omega_size (b 1)]

theorem initial_ball {x : V4 K} (hx : x ∈ hold) : unroll gloss x ∈ cabin := by
  apply hold_ball hx
  rw [sub_self]
  vbrace

theorem fixed_iff (F : Fan K) (x b : V4 K) : F.step x b = b ↔ F.Z b = x := by
  rw [Fan.step, Fan.fault]
  constructor
  · intro h
    have e := congrArg line h
    rw [line_unroll, sub_eq_iff_eq_add, add_sub_cancel] at e
    exact e.symm
  · rintro rfl
    rw [sub_sub_cancel, unroll_line]

namespace Chamber
variable {F : Fan K} (h : Chamber F) {b c x z : V4 K}
include h

theorem err (hb : b ∈ cabin) : size (F.Z b - line b) ≤ 1/10^18 :=
  (h.straight hb).val

theorem vel (hb : b ∈ cabin) : size (F.V b - pointing b) ≤ 1/10^18 :=
  (h.direction hb).val

theorem fault (hb : b ∈ cabin) : size (F.fault b) ≤ 1/10^18 := h.err hb

theorem inside (hb : b ∈ cabin) : size (y (F.Z b)) ≤ 5 := by
  vbrace [h.err hb, line_pos hb]

theorem arg (hx : size (y x) ≤ 5) (hb : b ∈ cabin) :
    size (y (x - F.fault b)) ≤ 10 := by
  vbrace [h.fault hb, hx]

variable [ArcTheory]

theorem hol_v (hb : b ∈ cabin) : HolAt F.V b :=
  (h.hol hb).holAt_difZ_const _

variable [ElemTheory]

theorem fault_dif (hb : b ∈ cabin) (v) :
    difZ F.fault b v = difZ F.Z b v - dline b v :=
  (h.hol hb).difZ_sub (line_hol _) v |>.trans (by rw [line_dif])

theorem fault_hol (hb : b ∈ cabin) : HolAt F.fault b := (h.hol hb).sub (line_hol _)

theorem fault_dif_bound (hb : b ∈ cabin) (v) (hv : size v ≤ 1) :
    size (difZ F.fault b v) ≤ 1/10^18 := by
  rw [h.fault_dif hb, ← line_dif]
  exact (h.straight hb).dif v hv

theorem z_dif (hb : b ∈ cabin) (v) (hv : size v ≤ 1) :
    size (difZ F.Z b v) ≤ 10^7 := by
  have e := h.fault_dif_bound hb v hv
  rw [h.fault_dif hb] at e
  vbrace [e, dline_bound hb hv]

theorem v_dif (hb : b ∈ cabin) (v) (hv : size v ≤ 1) :
    size (difZ F.V b v) ≤ 10^6 := by
  have e := (h.direction hb).dif v hv
  rw [(Tip.id b v).point.val] at e
  vbrace expanding [wind] [e, hv, omega_size (b 1)]

variable [GenericTheory]

theorem z_err_dif (hb : b ∈ cabin) (v) :
    size (difZ F.Z b v - dline b v) ≤ (1/10^18) * size v := by
  rw [← h.fault_dif hb]
  exact dif_bound (h.fault_hol hb) (h.fault_dif_bound hb) v

variable [IntegrationTheory]

theorem z_lip : SizeLip (10^7) F.Z cabin :=
  cabin_solid.lip h.lifts (fun _ => h.hol) (fun _ => h.z_dif)

theorem v_lip : SizeLip (10^6) F.V cabin :=
  cabin_solid.lip h.liftsV (fun _ => h.hol_v) (fun _ => h.v_dif)

theorem fault_lip : SizeLip (1/10^18) F.fault cabin :=
  cabin_solid.lip (h.lifts.sub ⟨_,model_line.mono (subset_univ _)⟩)
    (fun _ => h.fault_hol) (fun _ => h.fault_dif_bound)

theorem step_lip (hx : size (y x) ≤ 5) : SizeLip (1/10^11) (F.step x) cabin := by
  intro b hb c hc
  refine (unroll_lip _ (h.arg hx hb) _ (h.arg hx hc)).trans ?_
  rw [sub_sub_sub_cancel_left, size_sub_rev]
  linear_combination (10^7) * h.fault_lip _ hb _ hc

theorem shrinks (hx : size (y x) ≤ 5) : ShrinksZ (F.step x) cabin :=
  (h.step_lip hx).shrinks (by norm_num)

theorem left (hb : b ∈ cabin) : F.decode (F.Z b) = b :=
  (h.shrinks (h.inside hb)).eq hb ((fixed_iff ..).mpr rfl)

theorem step_close (hx : size (y x) ≤ 5) (hb : b ∈ cabin) :
    size (F.step x b - unroll gloss x) ≤ 1/10^11 := by
  refine (unroll_lip _ (h.arg hx hb) _ (show size (y x) ≤ 10 by brace [hx])).trans ?_
  rw [sub_right_comm, sub_self, zero_sub, size_neg]
  brace [h.fault hb]

omit h [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] in
theorem ok (hx : x ∈ hold) : size (y x) ≤ 5 := by
  vbrace [hold_box hx]

theorem guard (hx : x ∈ hold) : GuardZ (F.step x '' cabin) cabin :=
  ((GuardZ.ball (unroll gloss x) 0.01).mono_right (fun _ => hold_ball hx)).mono_left
    (by rintro _ ⟨b,hb,rfl⟩; exact (h.step_close (ok hx) hb).trans_lt (by norm_num))

theorem spec_render {Z : Hy (V4 ℝ → V4 ℝ)} (m : ModelsOn F.Z Z cabin)
    (hx : x ∈ hold) {r : Hy (V4 ℝ)} (e : Reads x r) :
    F.decode x ∈ cabin ∧ F.Z (F.decode x) = x ∧ Reads (F.decode x) (rawDecode Z r) := by
  have t := (h.shrinks (ok hx)).spec_render (Subset.refl _) (h.guard hx)
    (g := fun b => unroll plain (r - (Z b - rawLine b)))
    (fun _ hb _ rb => model_unroll trivial (e.sub ((m hb rb).sub (model_line trivial rb))))
    (initial_ball hx) (model_unroll trivial e)
  exact ⟨t.1, (fixed_iff ..).mp t.2.1, t.2.2⟩

theorem model_decode {Z : Hy (V4 ℝ → V4 ℝ)} (m : ModelsOn F.Z Z cabin) :
    ModelsOn F.decode (rawDecode Z) hold :=
  fun _ hx _ e => (h.spec_render m hx e).2.2

theorem lifts_decode : LiftsOn F.decode hold :=
  let ⟨_,m⟩ := h.lifts
  ⟨_, h.model_decode m⟩

theorem spec (hx : x ∈ hold) : F.decode x ∈ cabin ∧ F.Z (F.decode x) = x := by
  obtain ⟨_,m⟩ := h.lifts
  obtain ⟨b,e,_⟩ := h.spec_render m hx (.rep x)
  exact ⟨b,e⟩

theorem right (hx : x ∈ hold) : F.Z (F.decode x) = x := (h.spec hx).2

theorem mem (hx : x ∈ hold) : F.decode x ∈ cabin := (h.spec hx).1

theorem unroll_close (hb : b ∈ cabin) :
    size (b - unroll gloss (F.Z b)) ≤ 1/10^11 := by
  have e := h.step_close (h.inside hb) hb
  rwa [(fixed_iff ..).mpr rfl] at e

theorem close (hx : x ∈ hold) :
    size (F.decode x - unroll gloss x) ≤ 1/10^11 := by
  have e := h.unroll_close (h.mem hx)
  rwa [h.right hx] at e

theorem decode_ball (hx : x ∈ hold) (e : size (b - F.decode x) ≤ 0.009) :
    b ∈ cabin := by
  apply hold_ball hx
  refine (size_sub_le_size_sub_add_size_sub _ (F.decode x) _).trans ?_
  brace [e, h.close hx]

theorem lower (hb : b ∈ cabin) (hc : c ∈ cabin) :
    size (b-c) ≤ 10^8 * size (F.Z b - F.Z c) := by
  have eb := (fixed_iff F _ b).mpr rfl
  have ec := (fixed_iff F _ c).mpr rfl
  have e : size (F.step (F.Z b) c - F.step (F.Z c) c) ≤ 10^7 * size (F.Z b - F.Z c) := by
    refine (unroll_lip _ (h.arg (h.inside hb) hc) _ (h.arg (h.inside hc) hc)).trans ?_
    rw [sub_sub_sub_cancel_right]
  have t := h.step_lip (h.inside hb) _ hb _ hc
  rw [eb] at t
  rw [ec] at e
  linarith only [size_sub_le_size_sub_add_size_sub b (F.step (F.Z b) c) c, t, e,
    size_nonneg (F.Z b - F.Z c)]

theorem decode_lip : SizeLip (10^8) F.decode hold := by
  intro x hx z hz
  have e := h.lower (h.mem hx) (h.mem hz)
  rwa [h.right hx, h.right hz] at e

end Chamber

/-! ## Prices and analyticity -/

section
variable [GenericTheory]
  {X Y : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  {p : ℝ} {x : X} {z : Y} {c : K}

theorem price_by (h : Price p x) (hc : Price 0 c) (e : size z ≤ c * size x) : Price p z := by
  rw [← price_size] at h ⊢
  exact ((zero_add p) ▸ (hc.mul h) : Price p _).of_le (size_nonneg _) e

theorem high_by (h : High p x) (hc : Price 0 c) (e : size z ≤ c * size x) : High p z :=
  let ⟨q,hq,k⟩ := h
  ⟨q,hq,price_by k hc e⟩

theorem small_by (h : High 0 x) (l : Low 0 c) (p : 0 ≤ c) : size x ≤ c := by
  simpa only [abs_of_nonneg p, abs_of_nonneg (size_nonneg _)] using
    ((high_size.mpr h).abs_lt l).le
end

/-- A standard slightly smaller hold. -/
def deck : Set (V4 K) := {x | |x 1| ≤ 0.92 ∧ a x ≤ 1.49}

theorem deck_box {x} (hx : x ∈ deck) : |x 1| ≤ 0.92 ∧ a x ≤ 1.49 := hx

theorem deck_hold : deck ⊆ hold := fun _ hx =>
  ⟨hx.1.trans (by norm_num), hx.2.trans (by norm_num)⟩

theorem deck_disc [GenericTheory] {x} (hx : x ∈ deck) : disc 0 x ⊆ hold := by
  intro z hz
  have e : size (z-x) ≤ 0.001 :=
    small_by (mem_disc.mp hz) (by zprice []) (by brace)
  change |z 1| ≤ 0.925 ∧ a z ≤ 1.5
  have d : |(y z ⬝ᵥ y z) - (y x ⬝ᵥ y x)| ≤ 0.01 := by vbrace [deck_box hx, e]
  vbrace [deck_box hx, e, d]

namespace Chamber
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable {p : ℝ} {x z b c : V4 K}

section
variable {F : Fan K} (h : Chamber F)
include h

theorem price_iff (hb : b ∈ cabin) (hc : c ∈ cabin) :
    Price p (F.Z b - F.Z c) ↔ Price p (b-c) :=
  ⟨fun e => price_by e (by zprice []) (h.lower hb hc),
   fun e => price_by e (by zprice []) (h.z_lip _ hb _ hc)⟩

theorem high_iff (hb : b ∈ cabin) (hc : c ∈ cabin) :
    High p (F.Z b - F.Z c) ↔ High p (b-c) := by
  unfold High
  simp_rw [h.price_iff hb hc]

theorem high_v (hb : b ∈ cabin) (hc : c ∈ cabin) (e : High p (b-c)) :
    High p (F.V b - F.V c) := high_by e (by zprice []) (h.v_lip _ hb _ hc)

theorem disc_decode (hx : x ∈ hold) : disc 0 (F.decode x) ⊆ cabin :=
  fun _ hc => h.decode_ball hx (small_by (mem_disc.mp hc) (by zprice []) (by brace))

end

/-- Arc in the inverse chart with positions `u` staying close to images
of a fixed shot coordinate `b` in the respective fans. -/
theorem arc_decode (G : K → Fan K) (h : ∀ t ∈ delta, Chamber (G t)) {u : K → V4 K}
    (box : ∀ t ∈ delta, u t ∈ hold)
    (hb : disc p b ⊆ cabin)
    (close : ∀ t ∈ delta, High p (u t - (G t).Z b))
    (au : Arc u)
    (fwd : ∀ v, Arc v → MapsTo v delta (disc p b) →
      Arc (fun t => (G t).Z (v t))) :
    Arc (fun t => (G t).decode (u t)) := by
  have a : b ∈ cabin := hb mem_disc_self
  have e (t) (ht : t ∈ delta) : (G t).decode (u t) ∈ disc p b := by
    apply ((h t ht).high_iff ((h t ht).mem (box t ht)) a).mp
    rw [(h t ht).right (box t ht)]
    exact close t ht
  refine arc_implicit p p (fun t z => u t - (G t).Z z)
    (.const b) (e _ zero_mem_delta) (fun t ht => sub_eq_zero.mpr
      ((h t ht).right (box t ht)).symm)
    (fun v av hv => au.sub (fwd v av hv)) ?_ ?_
  · intro t ht z hz
    exact ((close t ht).sub_trans
      (((h t ht).high_iff (hb hz) a).mpr hz).sub_symm).price
  · intro t ht z hz q _ hi
    apply ((h t ht).price_iff ((h t ht).mem (box t ht)) (hb hz)).mp
    rw [(h t ht).right (box t ht)]
    exact hi

variable {F : Fan K} (h : Chamber F)
include h

theorem hol_decode (hx : x ∈ deck) : HolAt F.decode x := by
  have hd := deck_hold hx
  obtain ⟨q,hq⟩ := h.hol (h.mem hd)
  let r := max 0 q
  refine ⟨r, fun u au hu => arc_decode (fun _ => F) (fun _ _ => h)
    (fun t ht => deck_disc hx ((mem_disc.mp (hu ht)).mono (le_max_left ..)))
    (b := F.decode x) (p := r)
    (fun c hc => h.disc_decode hd ((mem_disc.mp hc).mono (le_max_left ..))) ?_ au
    (fun _ av hv => hq av (fun _ ht => (mem_disc.mp (hv ht)).mono (le_max_right ..)))⟩
  intro t ht
  rw [h.right hd]
  exact hu ht

theorem dif_right (hx : x ∈ deck) (v) :
    difZ F.Z (F.decode x) (difZ F.decode x v) = v := by
  have e := (Tip.ofHol (h.hol_decode hx) v).through (h.hol (h.mem (deck_hold hx)))
  exact (e.congr (g := fun z => z)
    ((eventually_mem_set.mpr (disc_mem_nhdsZ 0)).mono
      (fun _ hz => h.right (deck_disc hx hz)))).val.symm.trans (Tip.id x v).val

theorem dif_left (hx : x ∈ deck) (v) :
    difZ F.decode x (difZ F.Z (F.decode x) v) = v := by
  have hd := deck_hold hx
  have e := (Tip.ofHol (h.hol (h.mem hd)) v).through (g := F.decode)
    (by rw [h.right hd]; exact h.hol_decode hx)
  rw [h.right hd] at e
  exact (e.congr (g := fun z => z)
    ((eventually_mem_set.mpr (disc_mem_nhdsZ 0)).mono
      (fun _ hz => h.left (h.disc_decode hd hz)))).val.symm.trans (Tip.id _ v).val

end Chamber

variable [ArcTheory] [ElemTheory] [GenericTheory]

theorem dline_lower {b} (hb : b ∈ cabin) (v) :
    size v ≤ 10^7 * size (dline b v) := by
  have u := (unroll_tip (line b) 0).hol
  have e := (Tip.id b v).chord.through u
  have eq := (e.congr (g := fun z => z) (Eventually.of_forall unroll_line)).val.symm.trans
    (Tip.id b v).val
  exact (congrArg size eq).symm.le.trans
    (dif_bound u (unroll_dif _ ((line_pos hb).trans (by brace))) _)

namespace Chamber
variable {F : Fan K} (h : Chamber F) {b x : V4 K}
include h

theorem dif_lower (hb : b ∈ cabin) (v) :
    size v ≤ 10^8 * size (difZ F.Z b v) := by
  have e := size_le_size_sub_add (dline b v) (difZ F.Z b v)
  rw [size_sub_rev] at e
  linarith only [dline_lower hb v, h.z_err_dif hb v, e, size_nonneg v]

variable [IntegrationTheory]

theorem decode_dif (hx : x ∈ deck) (v) :
    size (difZ F.decode x v) ≤ 10^8 * size v := by
  have e := h.dif_lower (h.mem (deck_hold hx)) (difZ F.decode x v)
  rwa [h.dif_right hx] at e

theorem dline_decode (hx : x ∈ deck) (v) :
    size (v - dline (F.decode x) (difZ F.decode x v)) ≤ (1/10^10) * size v := by
  have e := h.z_err_dif (h.mem (deck_hold hx)) (difZ F.decode x v)
  rw [h.dif_right hx] at e
  linear_combination e + (1/10^18)*h.decode_dif hx v

/-- The waist-crossing derivative of the decoded radial label
is thus nearly the radial component itself. -/
theorem radial_decode (hx : x ∈ deck) (v) :
    |difZ F.decode x v 1 - v 1| ≤ (1/10^10) * size v := by
  rw [abs_sub_comm]
  exact ((Sizes.size_vec_le ..).mp (h.dline_decode hx v)).2 1

end Chamber
end

section
open Ultra ZoomCalc DSL ZoomCalc.Cart Filter Set ZoomCalc.BigZ

open scoped Matrix
variable [Zoom]

/-! ## Heading rates -/

def face (v : V2 K) : V2 K := (gloss.norm v)⁻¹ • v

def roundHead (m : Bool) (x : V4 K) : V2 K :=
  (-bitSign m / a x) • J (y x)

section
variable {v : V2 K}

theorem norm_face (hv : 0 < gloss.norm v) : gloss.norm v • face v = v :=
  smul_inv_smul₀ hv.ne' _

theorem face_dot (hv : 0 < gloss.norm v) : face v ⬝ᵥ face v = 1 := by
  rw [face, smul_dotProduct, dotProduct_smul, ← norm_sq, smul_eq_mul, smul_eq_mul]
  field_simp

theorem unit_size (e : v ⬝ᵥ v = 1) : size v ≤ 1 := by vbrace [e]

theorem tip_norm [ArcTheory] [ElemTheory] (hv : 0 < gloss.norm v) (d : V2 K) :
    Tip v d gloss.norm (face v ⬝ᵥ d) := by
  refine ((Tip.id v d).norm hv).set ?_
  rw [face, smul_dotProduct, smul_eq_mul]
  ring

theorem face_tip [ArcTheory] [ElemTheory] (hv : 0 < gloss.norm v) (d : V2 K) :
    Tip v d face
      (((J (face v) ⬝ᵥ d) / gloss.norm v) • J (face v)) := by
  refine (((tip_norm hv d).inv hv.ne').smul (.id _ _)).set ?_
  have e := resolve (face v) d
  rw [face_dot hv, one_smul] at e
  conv_lhs =>
    lhs; rhs
    rw [← norm_face hv]
  conv_lhs =>
    rhs; rhs
    rw [← e]
  rw [smul_smul, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  have c : ∀ s, -s / gloss.norm v ^ 2 * gloss.norm v + (gloss.norm v)⁻¹ * s = 0 := by
    intro; field_simp; ring
  rw [c, zero_smul, zero_add, div_eq_mul_inv, mul_comm]
end

theorem neg_sign_sq (m : Bool) : (-bitSign m : K) * (-bitSign m) = 1 := by
  cases m <;> simp [bitSign]

theorem roundFace (m : Bool) (x) : roundHead m x = (-bitSign m : K) • J (face (y x)) := by
  rw [roundHead, face, J_smul, smul_smul, div_eq_mul_inv, a]

theorem roundUnit (m : Bool) {x} (hx : 0 < a x) : roundHead m x ⬝ᵥ roundHead m x = 1 := by
  rw [roundFace, smul_dotProduct, dotProduct_smul, J_dot_J, face_dot hx, smul_smul, neg_sign_sq,
    one_smul]

/-- Expected rate of change of local wall heading. -/
def roll (m : Bool) (x v : V4 K) (H : V2 K) :=
  ((-bitSign m / a x) * (H ⬝ᵥ y v)) • J H

theorem roundTip [ArcTheory] [ElemTheory] (m : Bool) {x} (hx : 0 < a x) (v) :
    Tip x v (roundHead m) (roll m x v (roundHead m x)) := by
  simp_rw [show roundHead m = _ from funext (roundFace m)]
  refine ((((Tip.id x v).tailY.thenTip (face_tip hx _)).turn).constSmul _).set ?_
  rw [J_smul, smul_smul, roll, smul_dotProduct, J_smul, smul_smul, smul_eq_mul, a]
  congr 1
  cases m <;> simp only [bitSign, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem Error.dif_bound
    {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [ArcTheory] [GenericTheory]
    {f g : V4 K → X} {x : V4 K} {δ} (e : Error f g x δ)
    (h : HolAt f x) (k : HolAt g x) (v) :
    size (difZ f x v - difZ g x v) ≤ δ * size v := by
  rw [← h.difZ_sub k]
  refine Pole.dif_bound (h.sub k) (fun w hw => ?_) v
  rw [h.difZ_sub k]
  exact e.dif w hw

namespace Conduit.GoodAt
variable {c : Conduit K} {B : Bay K} {m : Bool} {x : V4 K}
variable (h : c.GoodAt B m x)
include h

theorem h_size : size (c.H m x) ≤ 1 := unit_size h.unit

theorem round : size (c.H m x - roundHead m x) ≤ 0.00001 :=
  h.heading.val

theorem roll_dif [ArcTheory] [GenericTheory] [ElemTheory]
    (hx : 0.15 ≤ a x) (v) (hv : size v ≤ 2) :
    size (difZ (c.H m) x v - roll m x v (c.H m x)) ≤ 0.001 := by
  have g : Error (c.H m) (roundHead m) x _ := h.heading
  have t := roundTip m (show 0 < a x by brace [hx]) v
  have d := g.dif_bound h.hol_H t.hol v
  rw [t.val] at d
  refine (size_sub_le_size_sub_add_size_sub _ (roll m x v (roundHead m x)) _).trans ?_
  have e : size (roll m x v (roundHead m x) - roll m x v (c.H m x)) ≤ 0.0008 := by
    vbrace expanding [roll] [hx, hv, h.round, h.h_size, Sizes.sign m]
  brace [hv, e, d]

end Conduit.GoodAt

namespace Fan

variable (F : Fan K)

/-- Velocity of the fan at a position. -/
def along (x : V4 K) := F.V (F.decode x)

/-- Its heading in the gnomonic plane. -/
def aim (x : V4 K) := face (y (F.along x))

end Fan

theorem norm_add (u v : V2 K) :
    gloss.norm (u+v) ≤ gloss.norm u + gloss.norm v := by
  apply le_of_sq_le_sq _ (add_nonneg (norm_nn _) (norm_nn _))
  rw [norm_sq, add_sq, norm_sq, norm_sq, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_comm v u]
  linear_combination 2 * (le_abs_self _ |>.trans (dot_bound u v))

theorem norm_diff (u v : V2 K) :
    |gloss.norm u - gloss.norm v| ≤ 2 * size (u-v) := by
  have p (w : V2 K) : gloss.norm w ≤ 2 * size w := by
    rw [two_mul, Sizes.two]
    refine le_trans ?_ (add_le_add (le_max_left ..) (le_max_right ..))
    apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [norm_sq, dot2, add_sq, sq_abs, sq_abs]
    have h : 0 ≤ 2 * |w 0| * |w 1| := by positivity
    linear_combination h
  refine (abs_sub_le_iff.mpr ⟨?_,?_⟩ : |gloss.norm u - gloss.norm v| ≤
    gloss.norm (u-v)).trans (p _)
  · rw [sub_le_iff_le_add]
    simpa only [sub_add_cancel] using norm_add (u-v) v
  · have e : gloss.norm (u-v) = gloss.norm (v-u) := by
      rw [← neg_sub v u, Tools.norm, neg_dotProduct, dotProduct_neg, neg_neg]
      rfl
    rw [sub_le_iff_le_add, e]
    simpa only [sub_add_cancel] using norm_add (v-u) u

namespace Chamber
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable {F : Fan K} (h : Chamber F) {x : V4 K}
include h

theorem along_err (hx : x ∈ hold) :
    size (F.along x - pointing (F.decode x)) ≤ 1/10^18 :=
  h.vel (h.mem hx)

theorem along_bounds (hx : x ∈ hold) :
    size (F.along x) ≤ 2 ∧ |F.along x 0| ≤ 1e-18 ∧ |F.along x 1| ≤ 1e-18 ∧
      size (y (F.along x) - omega gloss (F.decode x 1)) ≤ 1e-18 := by
  vbrace expanding [pointing] [h.along_err hx, omega_size (F.decode x 1)]

theorem speed (hx : x ∈ hold) :
    |gloss.norm (y (F.along x)) - 1| ≤ 1e-17 := by
  have e := norm_diff (y (F.along x)) (omega gloss (F.decode x 1))
  rw [omega_norm] at e
  brace [e, (h.along_bounds hx).2.2.2]

theorem speed_pos (hx : x ∈ hold) :
    0 < gloss.norm (y (F.along x)) := by brace [h.speed hx]

theorem aim_unit (hx : x ∈ hold) : F.aim x ⬝ᵥ F.aim x = 1 :=
  face_dot (h.speed_pos hx)

theorem aim_size (hx : x ∈ hold) : size (F.aim x) ≤ 1 :=
  unit_size (h.aim_unit hx)

theorem face_err (hx : x ∈ hold) :
    size (y (F.along x) - F.aim x) ≤ 1e-17 := by
  have e : y (F.along x) = gloss.norm (y (F.along x)) • F.aim x :=
    (norm_face (h.speed_pos hx)).symm
  rw [show y (F.along x) - F.aim x =
      (gloss.norm (y (F.along x)) - 1) • F.aim x by rw [sub_smul, one_smul, ← e], size_smul]
  brace [h.speed hx, h.aim_size hx]

theorem aim_err (hx : x ∈ hold) :
    size (F.aim x - omega gloss (F.decode x 1)) ≤ 2e-17 := by
  refine (size_sub_le_size_sub_add_size_sub _ (y (F.along x)) _).trans ?_
  rw [size_sub_rev]
  brace [h.face_err hx, (h.along_bounds hx).2.2.2]

theorem along_tip (hx : x ∈ deck) (v) :
    Tip x v F.along (difZ F.V (F.decode x) (difZ F.decode x v)) :=
  (Tip.ofHol (h.hol_decode hx) v).through (h.hol_v (h.mem (deck_hold hx)))

theorem aim_hol (hx : x ∈ deck) : HolAt F.aim x :=
  ((h.along_tip hx 0).tailY.thenTip (face_tip (h.speed_pos (deck_hold hx)) _)).hol

theorem along_dif (hx : x ∈ deck) (v : V4 K) (hv : size v ≤ 2) :
    size (y (difZ F.along x v) - (wind * v 1) • J (F.aim x)) ≤ 0.0001 := by
  have d := deck_hold hx
  have b := h.mem d
  have e := (h.direction b).dif_bound (h.hol_v b) (Tip.id _ 0).point.hol (difZ F.decode x v)
  rw [(Tip.id _ _).point.val, ← (h.along_tip hx v).val] at e
  let q := (wind * difZ F.decode x v 1) • J (omega gloss (F.decode x 1))
  change size (_ - put 0 0 q) ≤ _ at e
  have e₁ : size (y (difZ F.along x v) - q) ≤ 2e-10 := by
    vbrace [e, h.decode_dif hx v, hv]
  have e₂ : size (q - (wind * v 1) • J (F.aim x)) ≤ 3e-5 := by
    vbrace expanding [q, wind] [h.radial_decode hx v, hv, h.aim_size d, h.aim_err d]
  exact (size_sub_le_size_sub_add_size_sub _ q _).trans (by brace [e₁,e₂])

theorem aim_dif (hx : x ∈ deck) (v : V4 K) (hv : size v ≤ 2) :
    size (difZ F.aim x v - (wind * v 1) • J (F.aim x)) ≤ 0.001 := by
  have d := deck_hold hx
  let w := wind * v 1
  let j := J (F.aim x)
  let t := y (difZ F.along x v)
  have p := (Tip.ofHol (h.along_tip hx 0).hol v).tailY.thenTip
    (face_tip (h.speed_pos d) _)
  change Tip x v F.aim (((j ⬝ᵥ t) / _) • j) at p
  have g : size (t - w • j) ≤ 0.0001 := h.along_dif hx v hv
  have u : j ⬝ᵥ j = 1 := by unfold j; rw [J_dot_J, h.aim_unit d]
  have s := unit_size u
  have a : |j ⬝ᵥ (t - w • j)| ≤ 0.0002 := by vbrace [s, g]
  rw [dotProduct_sub, dotProduct_smul, u, smul_eq_mul, mul_one] at a
  rw [p.val, ← sub_smul, size_smul]
  have f : |w| ≤ 200000 := by vbrace expanding [wind,w] [hv]
  change |(j ⬝ᵥ t) / _ - w| * size j ≤ _
  rw [div_sub' (h.speed_pos d).ne', show ∀ a b c : K, a - b*c = a-c-(b-1)*c by
    intros; ring]
  brace [a,f,h.speed d,s]

end Chamber

/-! ## Alignment functions on the overlap

The polar congruence and either copy of the wall congruence meet in this slab.
For their heading angle we work with a pair of functions (cos and sin).
-/

def overlap : Set (V4 K) := deck ∩ trench

namespace Fan

variable (F : Fan K) (c : Conduit K) (m : Bool)

def cosine (x : V4 K) := F.aim x ⬝ᵥ c.H m x

def zeta (x : V4 K) := F.aim x ⬝ᵥ J (c.H m x)

end Fan

def angular (c : Conduit K) (m : Bool) (x v : V4 K) :=
  wind * v 1 - (-bitSign m / a x) * (c.H m x ⬝ᵥ y v)

/-- The overlap context with a good trench and a working polar chart. -/
structure Seam (F : Fan K) (c : Conduit K) : Prop extends Chamber F where
  wall : c.Good F.bay

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

namespace Seam
variable {F : Fan K} {c : Conduit K} (h : Seam F c) (m : Bool) {x : V4 K}
include h

theorem circle (hx : x ∈ overlap) : (F.cosine c m x)^2 + (F.zeta c m x)^2 = 1 := by
  rw [Fan.cosine, Fan.zeta, dotProduct_comm, dotProduct_comm (F.aim x), pythagoras,
    (h.wall.point m _ hx.2).unit, h.aim_unit (deck_hold hx.1), one_mul]

theorem opposed (hx : x ∈ overlap) :
    |F.cosine c m x + F.cosine c (!m) x| ≤ 0.00004 := by
  let g := fun i => c.H i x - roundHead i x
  have b i : size (g i) ≤ 0.00001 := (h.wall.point i _ hx.2).round
  have e : roundHead (!m) x = -roundHead m x := by
    rw [roundHead, roundHead]
    have s : (-bitSign (!m) : K) = -(-bitSign m) := by cases m <;> simp [bitSign]
    rw [s, neg_div, neg_smul]
  have eq : c.H m x + c.H (!m) x = g m + g (!m) := by
    unfold g
    rw [e, sub_add_sub_comm, add_neg_cancel, sub_zero]
  rw [Fan.cosine, Fan.cosine, ← dotProduct_add, eq]
  vbrace [b m, b (!m), h.aim_size (deck_hold hx.1)]

theorem tip_cos (hx : x ∈ overlap) (v) :
    Tip x v (F.cosine c m)
      ((difZ F.aim x v ⬝ᵥ c.H m x) + (F.aim x ⬝ᵥ difZ (c.H m) x v)) :=
  (Tip.ofHol (h.aim_hol hx.1) v).dot (Tip.ofHol (h.wall.point m _ hx.2).hol_H v)

theorem tip_zeta (hx : x ∈ overlap) (v) :
    Tip x v (F.zeta c m)
      ((difZ F.aim x v ⬝ᵥ J (c.H m x)) + (F.aim x ⬝ᵥ J (difZ (c.H m) x v))) :=
  (Tip.ofHol (h.aim_hol hx.1) v).dot (Tip.ofHol (h.wall.point m _ hx.2).hol_H v).turn

omit h [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] in
private theorem dot_close {u w du dw pu pw : V2 K}
    (su : size u ≤ 1) (sw : size w ≤ 1)
    (eu : size (du - pu) ≤ 0.001) (ew : size (dw - pw) ≤ 0.001) :
    |((du ⬝ᵥ w) + (u ⬝ᵥ dw)) - ((pu ⬝ᵥ w) + (u ⬝ᵥ pw))| ≤ 0.004 ∧
    |((du ⬝ᵥ J w) + (u ⬝ᵥ J dw)) - ((pu ⬝ᵥ J w) + (u ⬝ᵥ J pw))| ≤ 0.004 := by
  vbrace [su,sw,eu,ew]

theorem rates (hx : x ∈ overlap) (v) (hv : size v ≤ 2) :
    |difZ (F.cosine c m) x v - angular c m x v * (-F.zeta c m x)| ≤ 0.004 ∧
    |difZ (F.zeta c m) x v - angular c m x v * F.cosine c m x| ≤ 0.004 := by
  rw [(h.tip_cos m hx v).val, (h.tip_zeta m hx v).val]
  have t := h.wall.point m _ hx.2
  have p := dot_close (h.aim_size (deck_hold hx.1)) t.h_size (h.aim_dif hx.1 v hv)
    (t.roll_dif hx.2.2.1 v hv)
  simp only [roll, J_smul, smul_dotProduct, dotProduct_smul, J_dot_J, J_J,
    dotProduct_neg, smul_eq_mul] at p
  rw [J_dot] at p
  rw [angular, sub_mul, sub_mul, mul_neg _ (F.zeta c m x), mul_neg _ (F.zeta c m x),
    sub_neg_eq_add]
  rw [mul_neg, mul_neg, ← sub_eq_add_neg] at p
  exact p

omit [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] in
theorem angular_error (hx : x ∈ overlap) (v) (hv : size v ≤ 2) :
    |angular c m x v - wind * v 1| ≤ 27 := by
  rw [angular, sub_right_comm, sub_self]
  vbrace [Sizes.sign m, hx.2.2, (h.wall.point m _ hx.2).h_size, hv]

theorem radial (hx : x ∈ overlap) (v) (hv : size v ≤ 2)
    (e : 1 ≤ v 1) (g : 0.8 ≤ F.cosine c m x) :
    difZ (F.zeta c m) x v ∈ Icc 79000 210000 := by
  vbrace expanding [wind] [h.angular_error m hx v hv, hv, e, g, h.circle m hx,
    (h.rates m hx v hv).2]

theorem bound (hx : x ∈ overlap) (v) (hv : size v ≤ 2) :
    |difZ (F.cosine c m) x v| ≤ 210000 ∧ |difZ (F.zeta c m) x v| ≤ 210000 := by
  vbrace expanding [wind] [h.angular_error m hx v hv, hv, h.circle m hx, h.rates m hx v hv]

theorem along (hx : x ∈ overlap) (g : 0.8 ≤ F.cosine c m x) :
    bitSign m * difZ (F.zeta c m) x (F.along x) ∈ Icc 0.8 7 := by
  have d := deck_hold hx.1
  have b := h.along_bounds d
  have r := (h.rates m hx _ b.1).2
  have dot : |c.H m x ⬝ᵥ y (F.along x) - F.cosine c m x| ≤ 2e-17 := by
    rw [Fan.cosine, dotProduct_comm (F.aim x), ← dotProduct_sub]
    vbrace [(h.wall.point m _ hx.2).h_size, h.face_err d]
  rw [angular] at r
  have e : (bitSign m : K) = 1 ∨ (bitSign m : K) = -1 := by cases m <;> simp [bitSign]
  have w : (wind : K) = 10^5 := rfl
  rcases e with e|e <;> brace [r, e, dot, b.2.2.1, g, h.circle m hx, hx.2.2, w]

end Seam

theorem Chamber.lifts_along {F : Fan K} (h : Chamber F) : LiftsOn F.along hold :=
  h.liftsV.comp h.lifts_decode (fun _ hx => h.mem hx)

theorem Chamber.lifts_aim {F : Fan K} (h : Chamber F) : LiftsOn F.aim hold :=
  let v := h.lifts_along.post ⟨_,model_y⟩
  ((v.post ⟨_,model_norm⟩).inv (fun _ hx => (h.speed_pos hx).ne')).smul v

namespace Seam
variable {F : Fan K} {c : Conduit K} (h : Seam F c) (m : Bool)

omit [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] in
private theorem dot : Lifts (fun z : V2 K × V2 K => z.1 ⬝ᵥ z.2) :=
  ⟨fun z => z.1 ⬝ᵥ z.2, fun _ _ _ e => read_dot e.fst e.snd⟩

include h

theorem lifts_cos : LiftsOn (F.cosine c m) overlap :=
  ((h.lifts_aim.mono (fun _ hx => deck_hold hx.1)).pair
    ((h.wall.lifts_H m).mono inter_subset_right)).post dot

theorem lifts_zeta : LiftsOn (F.zeta c m) overlap :=
  ((h.lifts_aim.mono (fun _ hx => deck_hold hx.1)).pair
    (((h.wall.lifts_H m).mono inter_subset_right).post ⟨_,model_J⟩)).post dot

end Seam

end

section
open ZoomCalc ZoomCalc.Cart Set ZoomCalc.BigZ
open scoped Matrix
variable [Zoom]

/-! ## Interior Lipschitz estimates -/

def bank : Set (V4 K) := {x | |x 1| ≤ 0.99 ∧ a x ∈ Icc 0.16 0.71}

def shelf : Set (V4 K) := {x | |x 1| ≤ 0.91 ∧ a x ∈ Icc 0.16 0.71}

theorem bank_box {x} (hx : x ∈ bank) :
    |x 1| ≤ 0.99 ∧ a x ∈ Icc 0.16 0.71 := hx

theorem shelf_box {x} (hx : x ∈ shelf) :
    |x 1| ≤ 0.91 ∧ a x ∈ Icc 0.16 0.71 := hx

theorem shelf_bank : shelf ⊆ bank := fun _ hx => ⟨hx.1.trans (by brace), hx.2⟩

theorem a_lip (x z : V4 K) :
    |a x - a z| ≤ 2 * size (x-z) := by
  refine (norm_diff _ _).trans (mul_le_mul_of_nonneg_left ?_ (by brace))
  rw [Sizes.two, Sizes.four]
  exact le_trans (le_max_right ..) (le_max_right ..)

def Buffer (S T : Set (V4 K)) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃z⦄, size (z-x) ≤ 0.001 → z ∈ T

theorem bank_buffer : Buffer bank trench := by
  intro x hx z hz
  change |z 1| ≤ 1 ∧ a z ∈ Icc 0.15 0.72
  vbrace [bank_box hx, hz, a_lip z x]

theorem shelf_buffer : Buffer shelf overlap := by
  intro x hx z hz
  refine ⟨?_, bank_buffer (shelf_bank hx) hz⟩
  change |z 1| ≤ 0.92 ∧ a z ≤ 1.49
  vbrace [shelf_box hx, hz, a_lip z x]

variable [GenericTheory] {x : V4 K}

theorem ball_solid (x : V4 K) (k : K) : Solid {z | size (z-x) ≤ k} := by
  intro b hb c hc t ht
  rw [mem_ofPred, size_vector_le_iff] at hb hc ⊢
  intro i
  have e := interp_abs (hb i) (hc i) ht
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right] at e
  rw [Pi.sub_apply, Pi.add_apply, add_sub_right_comm]
  exact e

theorem Buffer.subset {S T} (h : Buffer S T) : S ⊆ T :=
  fun _ hx => h hx (by rw [sub_self,size_zero]; brace)

variable [ArcTheory] [IntegrationTheory]

theorem Buffer.lip {Y Y' : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [Reps Y Y'] [AddCommGroup Y'] [Module ℝ Y'] [RepsCart Y Y']
    {S T} (h : Buffer S T) {f : V4 K → Y} (lifts : LiftsOn f T)
    (hol : ∀ x ∈ T, HolAt f x)
    (val : ∀ x ∈ T, size (f x) ≤ 100)
    (bound : ∀ x ∈ T, ∀ v, size v ≤ 1 → size (difZ f x v) ≤ 10^6) :
    SizeLip (10^6) f S := by
  intro x hx z hz
  rcases le_total (size (x-z)) 0.001 with e|e
  · exact (ball_solid z 0.001).lip (lifts.mono (h hz))
      (fun _ p => hol _ (h hz p)) (fun _ p => bound _ (h hz p)) x e z
      (by rw [mem_ofPred, sub_self, size_zero]; brace)
  · refine (size_sub_le ..).trans ?_
    brace [e, val _ (h.subset hx), val _ (h.subset hz)]

variable [ElemTheory]

namespace Seam
variable {F : Fan K} {c : Conduit K} (h : Seam F c) (m : Bool)
include h

theorem cos_lip : SizeLip (10^6) (F.cosine c m) shelf :=
  shelf_buffer.lip (h.lifts_cos m) (fun _ hx => (h.tip_cos m hx 0).hol)
    (fun _ hx => by vbrace [h.circle m hx])
    (fun _ hx v hv => by vbrace [(h.bound m hx v (hv.trans (by brace))).1])

theorem zeta_lip : SizeLip (10^6) (F.zeta c m) shelf :=
  shelf_buffer.lip (h.lifts_zeta m) (fun _ hx => (h.tip_zeta m hx 0).hol)
    (fun _ hx => by vbrace [h.circle m hx])
    (fun _ hx v hv => by vbrace [(h.bound m hx v (hv.trans (by brace))).2])

end Seam

end

namespace Conduit
open ZoomCalc ZoomCalc.Cart
variable [Zoom] {c : Conduit K} {B : Bay K} {x : V4 K}

namespace GoodAt
variable {m : Bool} (h : c.GoodAt B m x)
include h

theorem w_dist : |c.w m x - (a x - 0.25)| ≤ 0.00001 := by
  rw [← Sizes.scalar]
  exact h.depth.val

theorem f_bound (hx : x ∈ trench) : size (c.F m x) ≤ 1 := by
  vbrace [h.field.val,hx.2]

theorem dw (hx : x ∈ trench) (v) (hv : size v ≤ 1) :
    |difZ (c.w m) x v| ≤ 32 := by
  obtain ⟨d,hd,e⟩ := h.normal
  rw [e]
  vbrace [hd, hv, h.f_bound hx]

omit h in
theorem tip (x v : V4 K) :
    Tip x v (fun z => put 0 0 (y z)) (put 0 0 (y v)) :=
  Tip.build (.const 0) (.const 0) (Tip.id x v).tailY

theorem dF [GenericTheory] [ArcTheory] (v) :
    size (difZ (c.F m) x v - put 0 0 (y v)) ≤ 0.00001 * size v := by
  rw [← (tip x v).val]
  exact h.field.dif_bound h.hol_F (tip x v).hol v

end GoodAt

namespace Good
variable [GenericTheory] [ArcTheory] [IntegrationTheory]
variable (h : c.Good B) (m : Bool)
include h

theorem f_lip : SizeLip (10^6) (c.F m) bank :=
  bank_buffer.lip (h.lifts_F m) (fun _ hx => (h.point m _ hx).hol_F)
    (fun _ hx => ((h.point m _ hx).f_bound hx).trans (by brace))
    (fun _ hx v hv => by vbrace [(h.point m _ hx).dF v, hv])

theorem w_lip : SizeLip (10^6) (c.w m) bank :=
  bank_buffer.lip (h.lifts_w m) (fun _ hx => (h.point m _ hx).hol_w)
    (fun _ hx => by rw [Sizes.scalar]; brace [(h.point m _ hx).w_dist, hx.2])
    (fun _ hx v hv => by rw [Sizes.scalar]; exact ((h.point m _ hx).dw hx v hv).trans (by brace))

theorem h_lip [ElemTheory] : SizeLip (10^6) (c.H m) bank := by
  refine bank_buffer.lip (h.lifts_H m) (fun _ hx => (h.point m _ hx).hol_H)
    (fun _ hx => (h.point m _ hx).h_size.trans (by brace)) ?_
  intro z hz v hv
  have k := h.point m _ hz
  vbrace expanding [roll] [k.roll_dif hz.2.1 v (hv.trans (by brace)), Sizes.sign m,
    k.h_size, hz.2, hv]

end Good
end Conduit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

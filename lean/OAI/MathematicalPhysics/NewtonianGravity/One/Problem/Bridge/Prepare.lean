module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge.Site
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section


namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge

open Filter
open scoped RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM

namespace Axial

variable {d' : ℕ}

abbrev e₁ : V d' := axis _ 0
abbrev e₂ : V d' := axis _ 1

/-! ### Linear response and recovery

Velocity and spin fixed, increment the ellipse label by `x`. In units
absorbing the change of scales, and in unshown coordinates (angular momentum,
one more scalar), the response takes the following form.
-/

def step (u x : V d') : Biv d' × ℝ :=
  (wedge (⟪e₁, u⟫⁻¹ • u) (Ell.transverse x), ⟪e₁, x⟫)

def det (u v : V d') :=
  ⟪e₁, u⟫ * ⟪e₂, v⟫ - ⟪e₁, v⟫ * ⟪e₂, u⟫

/-- The `e₁, e₂` contraction of `v ∧ G`; in space, testing an axial constraint. -/
def test (v : V d') (G : Biv d') :=
  ⟪e₁, v⟫ • spin G e₂ - ⟪e₂, v⟫ • spin G e₁ + ⟪e₂, spin G e₁⟫ • v

lemma recover (hd : 0 < d') (u x : V d') (hu : ⟪e₁, u⟫ ≠ 0) :
    spin (step u x).1 e₁ + (step u x).2 • e₁ = x := by
  rw [step, spin_wedge]
  unfold Ell.transverse
  unfold e₁ at *
  have ha : ⟪axis d' 0, axis d' 0⟫ = 1 := by simp [hd]
  vector [ha, hu]

lemma test_step (hd : 0 < d') (u v x : V d') (hu : ⟪e₁, u⟫ ≠ 0) :
    ⟪e₁, u⟫ • test v (step u x).1 =
      ⟪e₂, x⟫ • (⟪e₁, u⟫ • v - ⟪e₁, v⟫ • u) - det u v • Ell.transverse x := by
  simp only [test, step, spin_wedge, Ell.transverse, det]
  unfold e₁ at *
  have ha : ⟪axis d' 0, axis d' 0⟫ = 1 := by simp [hd]
  have he : ⟪e₂, axis d' 0⟫ = 0 := by simp [e₂]
  vector [ha, he, hu]

lemma test_gap (hd : 0 < d') (u v x y : V d') (hu : ⟪e₁, u⟫ ≠ 0) (hv : ⟪e₁, v⟫ ≠ 0) :
    ⟪e₂, x⟫ • (⟪e₁, u⟫ • v - ⟪e₁, v⟫ • u) -
      ⟪e₁, u⟫ • test v ((step u x).1 - (step v y).1) =
    det u v • Ell.transverse x := by
  have self : test v (step v y).1 = 0 := by
    simpa [det, hv] using test_step hd v v y hv
  have hx := test_step hd u v x hu
  unfold test at *
  vector [hx, self]

variable {α : Type} {l : Filter α} {A w : α → ℝ}

lemma lower (hd : 0 < d') {u v x y : α → V d'}
    (hu : Moderate l A u) (hv : Moderate l A v)
    (hu1 : ∀ᶠ i in l, ⟪e₁, u i⟫ ≠ 0) (hv1 : ∀ᶠ i in l, ⟪e₁, v i⟫ ≠ 0)
    (pivot : ModLe l A (fun _ => (1 : ℝ)) (fun i => det (u i) (v i)))
    (key : ModLe l A (fun i => (⟪e₁, x i⟫, ⟪e₂, x i⟫)) w)
    (err : ModLe l A (fun i => step (u i) (x i) - step (v i) (y i)) w) :
    ModLe l A x w ∧ ModLe l A y w := by
  let z i := step (u i) (x i) - step (v i) (y i)
  change ModLe l A z w at err
  -- Without solving, agree to within w on free coordinates.
  have cmp : ModLe l A (fun i => x i - y i) w := by
    have : ModLe l A (fun i => spin (z i).1 e₁ + (z i).2 • e₁) w := by growth [err]
    refine this.congr_left ?_
    filter_upwards [hu1, hv1] with i hi hj
    simp only [z, Prod.fst_sub, Prod.snd_sub, map_sub, sub_apply, sub_smul]
    rw [sub_add_sub_comm, recover hd _ _ hi, recover hd _ _ hj]
  -- The axial test annihilates the response from y.
  have t : ModLe l A (fun i => det (u i) (v i) • Ell.transverse (x i)) w := by
    have r : ModLe l A (fun i => test (v i) (z i).1) w := by
      unfold test
      growth [err, hv]
    have : ModLe l A (fun i =>
        ⟪e₂, x i⟫ • (⟪e₁, u i⟫ • v i - ⟪e₁, v i⟫ • u i) -
        ⟪e₁, u i⟫ • test (v i) (z i).1) w := by growth [key.snd, hu, hv, r]
    exact this.congr_left ((hu1.and hv1).mono fun _ hi => test_gap hd _ _ _ _ hi.1 hi.2)
  have t' : ModLe l A (fun i => Ell.transverse (x i)) w := by growth [t, pivot]
  have small : ModLe l A x w := by
    unfold Ell.transverse at t'
    unfold e₁ at key
    growth [t', key.fst]
  exact ⟨small, small.move cmp.symm_sub⟩

lemma response (J : Biv d') (v x y : V d') (r : ℝ) :
    r • (Ell.mom J v y, ⟪e₁, y⟫) - r • (Ell.mom J v x, ⟪e₁, x⟫) =
      step v (r • (y - x)) := by
  simp only [step, e₁, Ell.mom, Ell.transverse]
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]
  · vector
  · rw [real_inner_smul_right, inner_sub_right, mul_sub]; rfl

end Axial

variable {P : Problem} {α : Type} {l : Filter α}
  {b : α → P.Bridge} {g : α → Gr P.D.d}

local notation "A" => fun i => Query.a (d (b i))

namespace Axial

/-! ### Layout bounds for the response -/

def velocity (b : P.Bridge) (s : Side) := (b.ticket s).1

lemma pos_d (P : Problem) : 0 < P.D.d := by
  rcases P.D.hd with h | h <;> simp [h]

lemma axis_vel (H : Env P) (s : Side) :
    OuterUnit P.queries Query.o (fun q => ⟪axis _ 0, q.vel s⟫) := by
  obtain ⟨d, hv⟩ := H.layouts.vel_unit s
  obtain ⟨k, hc⟩ := H.layouts.clear
  refine ⟨fun o => max (d o) (k o.k), ?_⟩
  have pos : 0 < P.D.d := by have := P.D.two_le; omega
  filter_upwards [hv, hc] with q hd hq
  constructor
  · calc _ ≤ ‖axis P.D.d 0‖ * ‖q.vel s‖ := norm_inner_le_norm ..
         _ ≤ _ := by rw [norm_axis pos, one_mul]; exact hd.1.trans (le_max_left ..)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    rw [← inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le hq.one)]
    exact (hq.cones s (norm_axis pos)
      (by rw [inner_axis_axis, ite_eq_left ⟨rfl, pos⟩]; norm_num)).speed

public lemma axis_ticket (h : Batch l b) (H : Env P) (s : Side) :
    OuterUnit l (fun i => (b i).d.o) (fun i => ⟪axis _ 0, ((b i).ticket s).1⟫) := by
  have t := (axis_vel H s).comp_tendsto (h.tendsto s)
  unfold ticket Half.ticket
  cases s <;> exact t

section

variable (h : Batch l b) (H : Env P)
include h H

lemma moderate (s : Side) : Moderate l A (fun i => velocity (b i) s) :=
  (h.ticket H s).fst

lemma axial (s : Side) : ∀ᶠ i in l, ⟪e₁, velocity (b i) s⟫ ≠ 0 :=
  ((axis_ticket h H s).modUnit h.above).ne_zero

lemma pivot : ModLe l A (fun _ => (1 : ℝ))
    (fun i => det (velocity (b i) .future) (velocity (b i) .past)) := by
  refine ((P.relief_unit.scale P.sep_u_a.subscale).comp_tendsto h.query).2.trans
    (.of_bound ?_)
  obtain ⟨_, hc⟩ := H.layouts.clear
  filter_upwards [h.query.eventually hc] with i hi
  rw [Function.comp_apply, Real.norm_of_nonneg (b i).d.relief_pos.le]
  exact hi.det

end

/-! ### Extracting the response

At each side we can "freeze" the velocity and seat to their reference
values with little effect on the display. Then apply the common unshow
map to pinned displays and reference displays. The changes are exactly the
linear response on rescaled increments.
-/

def freeze (b : P.Bridge) (s : Side) (g : Gr P.D.d) (x : Half.Args P.D) : Half.Args P.D :=
  (x.1, (x.2.1.1, Seat.center _ g), velocity b s, x.ticket.2)

def inc (b : P.Bridge) (s : Side) (x : Half.Args P.D) :=
  (b.gain s).2⁻¹ • (x.ticket.2 - (b.ticket s).2)

def changeLabel (b : P.Bridge) (s : Side) (x : Half.Args P.D) :=
  step (velocity b s) (inc b s x)

lemma change_eq (b : P.Bridge) (s : Side) (g : Gr P.D.d) (x : Half.Args P.D)
    (h : (b.half s).Exact g (freeze b s g x))
    (h' : (b.half s).Exact g ((b.half s).ref g)) :
    changeLabel b s x =
      Half.unshow g ((b.half s).showEllipse (freeze b s g x)) -
      Half.unshow g ((b.half s).showEllipse ((b.half s).ref g)) :=
  (response ((b.half s).spin + (Seat.center _ g).beta).J (velocity b s)
    (b.ticket s).2 x.ticket.2 (b.gain s).2⁻¹).symm.trans
    (congrArg₂ (· - ·) h.unshow_eq.symm h'.unshow_eq.symm)

variable {v : α → ℝ} {x : Side → α → Half.Args P.D}

/-- Lower bound from the key and mismatch of the linear responses. -/
lemma lower_inc (h : Batch l b) (H : Env P)
    (key : ModLe l A (fun i => (b i).mark (x .future i).ticket) v)
    (err : Within l A v
      (fun i => changeLabel (b i) .future (x .future i))
      (fun i => changeLabel (b i) .past (x .past i))) :
    ∀ s, Within l A v (fun i => (x s i).ticket.2) (fun i => ((b i).ticket s).2) := by
  let z s i := inc (b i) s (x s i)
  have key' : ModLe l A
      (fun i => (⟪axis _ 0, z .future i⟫, ⟪axis _ 1, z .future i⟫)) v := by
    simp only [z, inc, gain_future, inv_one, one_smul]
    exact key
  have small (s) : ModLe l A (z s) v := by
    obtain ⟨h₁, h₂⟩ := lower (pos_d P)
      (moderate h H .future) (moderate h H .past)
      (axial h H .future) (axial h H .past)
      (pivot h H) key' (y := z .past) err
    cases s
    · exact h₁
    · exact h₂
  intro s
  have hs := small s
  unfold z inc at hs
  unfold Within
  growth [hs, h.gainUnit s]

end Axial

open Axial in
/-- Recovery estimate for the ellipse labels. We are in a micro tube of
the references at both ends. Up to errors on the scale v:

* the seats and velocity labels are at reference;
* the key readings of the ellipse label are at reference;
* and ellipse displays match.

Then ellipse labels themselves are at reference, up to errors on that scale. -/
public lemma Scene.labels (h : Scene l b g) (H : Env P) {v : α → ℝ} (hv : Tiny l A v)
    (x : Side → α → Half.Args P.D)
    (dx : ∀ s, Adjacent l A (x s) (fun i => ((b i).half s).ref (g i)))
    (seat : ∀ s, Within l A v (fun i => (x s i).c) (fun i => Seat.center _ (g i)))
    (vel : ∀ s, Within l A v (fun i => (x s i).ticket.1) (fun i => ((b i).ticket s).1))
    (key : ModLe l A (fun i => (b i).mark (x .future i).ticket) v)
    (match_ : Within l A v
      (fun i => ((b i).half .future).showEllipse (x .future i))
      (fun i => ((b i).half .past).showEllipse (x .past i))) :
    ∀ s, Within l A v (fun i => (x s i).ticket.2) (fun i => ((b i).ticket s).2) := by
  let y s i := freeze (b i) s (g i) (x s i)
  have dxy (s) : Within l A v (x s) (y s) :=
    Within.refl.prod ((Within.refl.prod (seat s)).prod ((vel s).prod .refl))
  have dy (s) := ((dxy s).symm.adj hv).trans (dx s)
  have data (s) := H.half.estimates (h.near s (dy s).sub)

  -- The displays still match after pinning. Hence also after unshowing.
  have display (s) :=
    ((data s).showEllipse.scale (h.subscale s)).within (dxy s) hv
  have pair := (display .future).symm.trans (match_.trans (display .past))
  have read := ((data .past).unshow.scale (h.subscale .past)).within
    ((Within.refl (x := g)).prod pair) hv

  -- The reference terms in the response formula cancel.
  apply lower_inc h.toBatch H key
  refine read.sub.congr_left ?_
  filter_upwards [(data .future).exact, (data .past).exact, h.agree H,
    (h.estimates H .future).exact, (h.estimates H .past).exact] with i hf hp eq hf' hp'
  rw [change_eq _ _ _ _ hf hf', change_eq _ _ _ _ hp hp', eq, sub_sub_sub_cancel_right]
  rfl


/-! ## The regularity argument -/

@[expose] public section

set_option maxSynthPendingDepth 3

variable {n : α → ℕ}

local notation "W" => fun i => Query.w (d (b i))

variable {e : α → Side → ℝ}

local notation "ε" => fun i => (Query.L (d (b i)))⁻¹

-- Keep the prediction maps etc. abstract for unification.
attribute [local irreducible] mismatch direct Half.straight Half.showEllipse
  Half.ticket Half.refCount Moderate

variable {E : Type} [FastBox E] {s : Side} {z : α → E} {v : α → ℝ}
  {a : α → E → Base P.D} {x : α → E → Vars P.D}

/-- Data for the site problem at count `n`. -/
def pin (b : P.Bridge) (n) (e : Side → ℝ) (a : Base P.D) :=
  given e (b.ωn n) a

variable (l b g n e s z a x) in
/-- Trial inputs near a reference (as a family in parameters `E`).
The components are the given base and the trial unknowns. -/
structure Trial : Prop where
  roster : Roster l b g n
  fuel : Fuel l b e
  base : Tracks 3 l A z a (fun i => base P (g i))
  vars : Tracks 3 l A z x (fun i => (b i).start s (g i))

namespace Trial

variable (t : Trial l b g n e s z a x)
include t

local notation "X" => fun i u => on s (e i) (a i u) (x i u)
local notation "Y" => fun i u => off s (e i) (x i u)

lemma energy (j) :
    Tracks 3 l A z (fun i _ => e i j) (fun _ => 0) :=
  let h := t.fuel.tiny t.roster.toBatch j
  ⟨.const h.moderate, .zero h⟩

lemma here :
    Tracks 3 l A z X (fun i => ((b i).half s).ref (g i)) :=
  (t.energy s).prod (t.base.prod t.vars.fst)

lemma there :
    Tracks 3 l A z Y (fun i => ((b i).half s.flip).ref (g i)) :=
  (t.energy s.flip).prod t.vars.snd

variable (H : Env P)
include H

lemma pin_tracks :
    Tracks 3 l A z (fun i u => (b i).pin (n i) (e i) (a i u)) (fun i => (b i).pin0 (g i)) := by
  have d : Adjacent l A (fun i => (b i).ωn (n i)) (fun i => (b i).wind (g i)) :=
    t.roster.tiny_w.of_modLe t.roster.count
  exact Tracks.prod ⟨.const (d.moderate (t.roster.wind H)), d⟩
    ((t.energy .future).prod (t.base.fst.prod t.base.snd.fst))

omit H in
lemma reply_tracks :
    Tracks 3 l A z (fun i u => reply (x i u)) (fun i => (b i).reply0 s (g i)) :=
  let d := t.vars.snd.fst
  t.vars.fst.fst.prod ((d.fst.prod d.snd.fst).prod t.vars.snd.snd.fst)

variable (b n e s z v a x l) in
/-- Tame mismatch on scale v. -/
def Fits : Prop :=
  Shadows 2 l A z v
    (fun i u => ((b i).half s.flip).middle (n i) ((Y) i u))
    (fun i u => ((b i).half s).middle (n i) ((X) i u))

private def line (b : P.Bridge) (s : Side) (n : ℕ) :=
  (b.half s).straight (b.ωn n / 2)

private lemma line_error (j) {y : α → E → Half.Args P.D}
    (hy : Tracks 3 l A z y (fun i => ((b i).half j).ref (g i))) :
    Shadows 2 l A z ε
      (fun i u => ((b i).half j).middle (n i) (y i u))
      (fun i u => line (b i) j (n i) (y i u)) := by
  have de := t.roster.error H j
  simp only [half_count] at de
  exact (de.comp hy.tame hy.target.sub).of_le (by decide)

private lemma straight (dv : ModLe l A ε v) (f : Fits l b n e s z v a x) :
    Shadows 2 l A z v
      (fun i u => line (b i) s (n i) ((X) i u))
      (fun i u => line (b i) s.flip (n i) ((Y) i u)) :=
  (((t.line_error H s t.here).mono dv).symm.trans (Shadows.symm f)).trans
    ((t.line_error H s.flip t.there).mono dv)

lemma ellipse (dv : ModLe l A ε v) (f : Fits l b n e s z v a x) :
    Shadows 2 l A z v
      (fun i u => ((b i).half s).showEllipse ((X) i u))
      (fun i u => ((b i).half s.flip).showEllipse ((Y) i u)) := by
  have h := (t.straight H dv f).snd
  unfold line Half.straight at h
  exact h

lemma site (dv : ModLe l A ε v) (f : Fits l b n e s z v a x) :
    Tame 2 l A z (fun i u =>
      (b i).mismatch s ((b i).pin (n i) (e i) (a i u)) (reply (x i u))) v := by
  have h := (t.straight H dv f).fst
  have ht : Tame 2 l A z (fun i u =>
      diff s (line (b i) s (n i) ((X) i u)).1 (line (b i) s.flip (n i) ((Y) i u)).1) v := by
    cases s
    · exact h.error
    · exact h.symm.error
  refine ht.congr ?_
  exact (micro_fst.eventually
    ((t.roster.query.eventually H.layouts.exact).and t.fuel.consistent)).mono
    fun _ ⟨h₁, h₂⟩ => (mismatch_eq s _ h₁ h₂ _ _ _).symm

/-- A trial with a tame mismatch on a tiny scale v, no finer than the
Half error scale, follows the straight prediction with errors
tame to order two on v. Here the straight prediction also takes
a possibly perturbed input, with errors of the same class. -/
lemma compare {p} (hv : Tiny l A v) (dv : ModLe l A ε v) (f : Fits l b n e s z v a x)
    (hp : Tracks 3 l A z p (fun i => (b i).pin0 (g i)))
    (dp : Shadows 2 l A z v (fun i u => (b i).pin (n i) (e i) (a i u)) p) :
    Shadows 2 l A z v (fun i u => reply (x i u)) (fun i u => (b i).direct s (p i u)) :=
  t.roster.compare_direct H s hv ((t.pin_tracks H).of_le (by decide)) (hp.of_le (by decide))
    (t.reply_tracks.of_le (by decide)) dp (t.site H dv f)

lemma key : Tame 3 l A z (fun i u => (b i).key s (x i u)) := by
  have ticket : Tame 3 l A z
      (fun i u => if s = .future then (x i u).1 else (x i u).2.2) := by
    cases s
    · exact t.vars.fst.tame
    · exact t.vars.snd.snd.tame
  have d := ticket.snd.sub (Tame.const (t.roster.ticket H .future).snd)
  exact t.vars.snd.fst.snd.snd.tame.prod
    (((Tame.const (.const (innerSL ℝ (axis _ 0)))).clm_apply d).prod
      ((Tame.const (.const (innerSL ℝ (axis _ 1)))).clm_apply d))

lemma tame :
    Tame 3 l A z (fun i u => (b i).constraint s (n i) (e i) (a i u) (x i u)) :=
  (t.key H).prod
    (((t.roster.middle H s.flip).comp t.there.tame t.there.target.sub).sub
      ((t.roster.middle H s).comp t.here.tame t.here.target.sub))

end Trial

/-! ## Lower estimate -/

/-- If the constrained mismatch has small residual, the elided ellipse
labels are recoverable once the other variables are. Here we wrap the
symmetric labels lemma for use in either direction. -/
private lemma labels_pair (h : Scene l b g) (H : Env P) (hv : Tiny l A v)
    {x y : α → Half.Args P.D}
    (dx : Adjacent l A x (fun i => ((b i).half s).ref (g i)))
    (dy : Adjacent l A y (fun i => ((b i).half s.flip).ref (g i)))
    (sx : Within l A v (fun i => (x i).c) (fun i => Seat.center _ (g i)))
    (sy : Within l A v (fun i => (y i).c) (fun i => Seat.center _ (g i)))
    (vx : Within l A v (fun i => (x i).ticket.1) (fun i => ((b i).ticket s).1))
    (vy : Within l A v (fun i => (y i).ticket.1) (fun i => ((b i).ticket s.flip).1))
    (key : ModLe l A
      (fun i => (b i).mark (if s = .future then (x i).ticket else (y i).ticket)) v)
    (de : Within l A v (fun i => ((b i).half s).showEllipse (x i))
      (fun i => ((b i).half s.flip).showEllipse (y i))) :
    Within l A v (fun i => (x i).ticket) (fun i => (b i).ticket s) ∧
    Within l A v (fun i => (y i).ticket) (fun i => (b i).ticket s.flip) := by
  cases s
  · have d := h.labels H hv (fun | .future => x | .past => y)
      (fun | .future => dx | .past => dy)
      (fun | .future => sx | .past => sy)
      (fun | .future => vx | .past => vy) key de
    exact ⟨vx.prod (d .future), vy.prod (d .past)⟩
  · have d := h.labels H hv (fun | .future => y | .past => x)
      (fun | .future => dy | .past => dx)
      (fun | .future => sy | .past => sx)
      (fun | .future => vy | .past => vx) key de.symm
    exact ⟨vx.prod (d .past), vy.prod (d .future)⟩

open Module in
lemma key_dim (D : Three.Dim) :
    finrank ℝ (Key D.d) = finrank ℝ (Ticket D.d) := by
  simp [Key, Spinor, Ticket, V]
  have := D.two_le; omega

namespace Roster

variable (h : Roster l b g n) (H : Env P) (f : Fuel l b e) (s : Side)
include h H f

local notation "a₀" => fun i => Bridge.base P (g i)
local notation "x₀" => fun i => Bridge.start (b i) s (g i)
local notation "F" => fun i => Bridge.constraint (b i) s (n i) (e i)

-- Quantitative injectivity from the site recovery and ellipse labels.
private lemma lower (hv : Tiny l A v) (dw : ModLe l A W v)
    (x : α → Vars P.D) (dx : Adjacent l A x x₀)
    (d : ModLe l A (fun i => (F) i ((a₀) i) (x i)) v) :
    Within l A v x x₀ := by
  -- Regard x as a constant trial to reuse the comparison.
  let z : α → ℝ := fun _ => 0
  have t : Trial l b g n e s z (fun i _ => (a₀) i) (fun i _ => x i) :=
    ⟨h, f, .const h.base, ⟨.const (dx.moderate (h.start H s)), dx⟩⟩
  have fit : Trial.Fits l b n e s z v (fun i _ => (a₀) i) (fun i _ => x i) :=
    Tame.const_weight d.snd
  have dv : ModLe l A ε v := Batch.ε_le.trans (h.w2.trans dw)
  have ds := (t.site H dv fit).modLe
  have dp : Within l A v (fun i => (b i).pin (n i) (e i) ((a₀) i))
      (fun i => (b i).pin0 (g i)) :=
    Within.prod (show Within l A v (fun i => (b i).ωn (n i))
      (fun i => (b i).wind (g i)) from h.count.trans dw)
      (Within.prod (.zero ((f.energy .future).trans (h.w2.trans dw))) .refl)
  have dr := h.reply_bound H s hv dp t.reply_tracks.target ds
  have opp : Within l A v (fun i => (x i).2.1.2) (fun i => Seat.center _ (g i)) :=
    dr.snd.fst.snd.prod (.zero d.fst.fst)
  obtain ⟨here, there⟩ := labels_pair h.toScene H hv t.here.target t.there.target
    .refl opp dr.fst dr.snd.snd d.fst.snd (t.ellipse H dv fit).error.modLe
  exact here.prod ((dr.snd.fst.fst.prod opp).prod there)

omit h H f in
private lemma key_zero (b : P.Bridge) (g) : b.key s (b.start s g) = 0 := by
  cases s <;> simp [key, start, mark, Side.flip, Bridge.base, Seat.center, Seat.beta]

lemma residual : ModLe l A (fun i => (F) i ((a₀) i) ((x₀) i)) W := by
  have dm (j) := h.center_error H j (x := fun i => (e i j, (a₀) i, (b i).ticket j))
    (Within.prod (.zero ((f.energy j).trans h.w2)) .refl)
  have de := (dm s.flip).trans ((Within.of_eventuallyEq (EventuallyEq.symm
    (h.agree_straight H s))).trans (dm s).symm)
  simp only [constraint, key_zero]
  exact ModLe.zero.prod de.sub

omit h H f in
open Module in
private lemma dim (P : Problem) :
    finrank ℝ (Vars P.D) = finrank ℝ (Goal P.D) := by
  rw [finrank_prod, finrank_prod (M' := Middle _ _), key_dim]
  congr 1
  exact Half.middle_dim _ P.hp

/-- Regular constrained system at the reference. -/
lemma family : TameFamily 3 l A (fun i => (a₀ i, x₀ i)) (fun i z => F i z.1 z.2) := by
  have m := h.base.prod (h.start H s)
  have t := Tracks.id (k := 3) m
  have ht := (Trial.mk h f t.fst t.snd).tame H
  have d := h.residual H f s
  refine ⟨by decide, m, ht, ?_⟩
  refine (ht.section_right m).regular_of_lower (dim P) h.tiny_w
    (.of_forall fun _ => Query.w_pos _) d ?_
  intro l' hr y dy v hv dw de
  exact (h.reindex hr).lower H (f.reindex hr) s hv dw y dy de

end Roster
end
end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge

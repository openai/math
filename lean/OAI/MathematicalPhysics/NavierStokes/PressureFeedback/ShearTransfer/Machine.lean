module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Keys
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Basic
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearTransfer.Poisson


open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace
open scoped RibbonResponse OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ShearTransfer
open Analysis.AsymptoticField FirstVariation Set
open scoped FastCol

variable [Scale]

section
variable [RibbonResponse.Blade]

/-!
## Quiet phase space

A scene is a reference shape history in a flag. We use a small
neighborhood of reference on nominal parts of phase space, with
arbitrary test variations.
-/

/-- Nominal values uniformly bounded. -/
def Fits (x : RibbonResponse.Ribbon) (A : ℝ) := ∀ s, ∀ t ∈ RibbonResponse.tape, ‖x.n s t‖ ≤ A

namespace Fits

variable {x y : RibbonResponse.Ribbon} {A B : ℝ}

theorem of_norm (h : ‖x‖ ≤ A) : Fits x A := fun _ _ _ => (x.n_le ..).trans h

theorem mono (h : Fits x A) (e : A ≤ B) : Fits x B :=
  fun s t ht => (h s t ht).trans e

theorem add (h : Fits x A) (k : Fits y A) : Fits (x + y) A := by
  intro s t ht
  rw [RibbonResponse.Ribbon.n_add]
  exact um_add (h s t ht) (k s t ht)

theorem sub (h : Fits x A) (k : Fits y A) : Fits (x - y) A := by
  rw [sub_eq_add_neg]
  exact h.add (fun _ _ ht => by rw [RibbonResponse.Ribbon.n_neg, norm_neg]; exact k _ _ ht)

theorem mul (h : Fits x A) (k : Fits y B) : Fits (x * y) (A * B) := by
  intro s t ht
  rw [RibbonResponse.Ribbon.n_mul]
  exact norm_mul_le_of_le (h s t ht) (k s t ht)

theorem note {r : 𝓡} (h : ‖r‖ ≤ A) : Fits (RibbonResponse.note r) A :=
  fun _ _ _ => by rw [RibbonResponse.note_n]; exact h

theorem smul (h : Fits x A) {r : 𝓡} (k : ‖r‖ ≤ B) : Fits (r • x) (B * A) := by
  rw [← RibbonResponse.note_mul]; exact (note k).mul h

theorem sq (h : Fits x A) : Fits (x^2) (A^2) := by rw [pow_two, pow_two]; exact h.mul h

theorem pump (h : Fits x A) : Fits (RibbonResponse.pump x) A := by
  intro s t ht
  rw [RibbonResponse.pump_n s ht]
  exact RibbonResponse.tape_intervalIntegral_le (x.n_ni s) (h s) RibbonResponse.tape_left ht

end Fits

open PlaneKinematics

/-- Reference shape and cost bound, with a tolerance. -/
structure Scene where
  g : 𝓡 → Shape
  ni : NearlyInternalOn g RibbonResponse.tape
  pos : ∀ t ∈ RibbonResponse.tape, (g t).Pos
  H : ℝ
  ε : ℝ
  hH : 1 ≤ H
  hε : 0 < ε
  small : ε * H^50 < 1
  q_hi : ∀ t ∈ RibbonResponse.tape, ‖(g t).Q‖ ≤ H
  q_lo : ∀ t ∈ RibbonResponse.tape, H⁻¹ ≤ ‖(g t).Q‖
  d_hi : ∀ t ∈ RibbonResponse.tape, ‖(g t).D‖ ≤ H
  d_lo : ∀ t ∈ RibbonResponse.tape, H⁻¹ ≤ ‖(g t).D‖
  e_hi : ∀ t ∈ RibbonResponse.tape, ‖(g t).η‖ ≤ H

namespace Scene

/-- Agrees nominally on the axial length. -/
def Axis (c : Scene) (D : RibbonResponse.Ribbon) :=
  ∀ s, ∀ t ∈ RibbonResponse.tape, D.n s t = (c.g t).D

/-- Close on nominal values. -/
structure Close (c : Scene) (x : Phase) : Prop where
  q : ∀ s, ∀ t ∈ RibbonResponse.tape, ‖x.1.n s t - (c.g t).Q‖ ≤ c.ε
  e : ∀ s, ∀ t ∈ RibbonResponse.tape, ‖x.2.n s t - (c.g t).η‖ ≤ c.ε

abbrev room (c : Scene) := {x | c.Close x}

/-- Agrees on nominal values. -/
structure Ref (c : Scene) (x : Phase) : Prop where
  q : ∀ s, ∀ t ∈ RibbonResponse.tape, x.1.n s t = (c.g t).Q
  e : ∀ s, ∀ t ∈ RibbonResponse.tape, x.2.n s t = (c.g t).η

variable {c : Scene} {D : RibbonResponse.Ribbon} {x y : Phase}

theorem Ref.close (h : c.Ref x) : c.Close x where
  q s _ ht := by rw [h.q s _ ht, sub_self, norm_zero]; exact c.hε.le
  e s _ ht := by rw [h.e s _ ht, sub_self, norm_zero]; exact c.hε.le

theorem Close.add (h : c.Close x) (hq : Fits y.1 c.ε) (he : Fits y.2 c.ε) :
    c.Close (x + y) where
  q s t ht := by
    rw [Prod.fst_add, RibbonResponse.Ribbon.n_add, add_sub_right_comm]
    exact um_add (h.q s _ ht) (hq s t ht)
  e s t ht := by
    rw [Prod.snd_add, RibbonResponse.Ribbon.n_add, add_sub_right_comm]
    exact um_add (h.e s _ ht) (he s t ht)

theorem isOpen (c : Scene) : IsOpen c.room := by
  refine Metric.isOpen_iff.mpr fun x hx => ⟨_, c.hε, fun y hy => ?_⟩
  have le : max ‖(y - x).1‖ ‖(y - x).2‖ ≤ c.ε :=
    (dist_eq_norm ..).symm.trans_le (Metric.mem_ball.mp hy).le
  rw [← add_sub_cancel x y]
  exact Close.add hx (.of_norm (le_of_max_le_left le)) (.of_norm (le_of_max_le_right le))

theorem Axis.bright (h : c.Axis D) : RibbonResponse.Bright D := by
  intro s t ht
  rw [h s t ht]; exact (c.pos t ht).2

theorem Axis.clear (h : c.Axis D) : RibbonResponse.Clear D := h.bright.clear

theorem Axis.inv (h : c.Axis D) : Fits D⁻¹ c.H := by
  intro s t ht
  rw [h.clear.n_inv s ht, h s t ht, norm_inv]
  trop [c.hH, c.d_lo t ht]

namespace Close

theorem q_small (h : c.Close x) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    ‖x.1.n s t - (c.g t).Q‖ < ‖(c.g t).Q‖ := by
  trop [c.small, c.hH, h.q s _ ht, c.q_lo _ ht]

theorem bright (h : c.Close x) : RibbonResponse.Bright x.1 := by
  intro s t ht
  by_contra! k
  apply (h.q_small s ht).not_ge
  rw [norm_sub_rev]
  exact norm_mono (c.pos t ht).1.le (le_sub_iff_add_le.mpr (add_le_of_nonpos_right k))

theorem q_norm (h : c.Close x) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    ‖x.1.n s t‖ = ‖(c.g t).Q‖ := um_eq_of_near (h.q_small s ht)

theorem fq (h : c.Close x) : Fits x.1 c.H :=
  fun s t ht => (h.q_norm s ht).trans_le (c.q_hi t ht)

theorem fe (h : c.Close x) : Fits x.2 c.H := by
  intro s t ht
  trop [h.e s t ht, c.e_hi t ht, c.small, c.hH]

theorem rpos (h : c.Close x) (hd : c.Axis D) : RibbonResponse.Bright (height D x) := by
  intro s t ht
  rw [height, RibbonResponse.Ribbon.n_mul, hd.clear.n_inv s ht]
  exact mul_pos (h.bright s t ht) (inv_pos.mpr (hd.bright s t ht))

theorem fr (h : c.Close x) (hd : c.Axis D) : Fits (height D x) (c.H^2) := by
  rw [sq]; exact h.fq.mul hd.inv

theorem rnorm (h : c.Close x) (hd : c.Axis D) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    ‖(height D x).n s t‖ = ‖(c.g t).r‖ := by
  rw [height, RibbonResponse.Ribbon.n_mul, hd.clear.n_inv s ht, hd s t ht,
    norm_mul, h.q_norm s ht, Shape.r, div_eq_mul_inv, norm_mul]

theorem rlo (h : c.Close x) (hd : c.Axis D) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    (c.H^2)⁻¹ ≤ ‖(height D x).n s t‖ := by
  rw [h.rnorm hd s ht, Shape.r, norm_div]
  trop [c.hH, c.q_lo t ht, c.d_hi t ht, c.d_lo t ht]

end Close

def clock (c : Scene) := Shape.clock c.g RibbonResponse.Blade.a

theorem ni_clock (c : Scene) : NearlyInternalOn c.clock RibbonResponse.tape :=
    RibbonResponse.tape_intervalIntegral_ni c.ni.fst.fst RibbonResponse.tape_left

theorem Close.clock (h : c.Close x) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    ‖(RibbonResponse.pump x.1).n s t - c.clock t‖ ≤ c.ε := by
  have f := x.1.n_ni s
  have g : NearlyInternalOn (fun t => (c.g t).Q) RibbonResponse.tape := c.ni.fst.fst
  have sub := RibbonResponse.subtape RibbonResponse.tape_left ht
  rw [RibbonResponse.pump_n s ht, Scene.clock,
    Shape.clock, ← intervalIntegral_sub (f.mono sub) (g.mono sub)]
  exact RibbonResponse.tape_intervalIntegral_le (f.sub g) (h.q s) RibbonResponse.tape_left ht

theorem Ref.clock (h : c.Ref x) (s) {t} (ht : t ∈ RibbonResponse.tape) :
    (RibbonResponse.pump x.1).n s t = c.clock t := by
  rw [RibbonResponse.pump_n s ht]
  exact intervalIntegral_congr
    (fun _ hu => h.q s _ (RibbonResponse.subtape RibbonResponse.tape_left ht hu))

end Scene

/-!
## Triple move

The exact update by a Darboux triple, written as identity
plus the amplitude times an expression having value at amplitude
zero precisely the triple tangent. This file verifies
denominators and invariance of the quiet neighborhood.
-/

/-- Safe amplitude bound for the kick. -/
def Scene.softLimit (c : Scene) := c.ε / c.H^32

/-- Data of one Darboux triple. `L` is the first shear strength
(opposite for last), `L*z` is pitch, `δ` is kick strength. -/
structure Stroke where
  D : RibbonResponse.Ribbon
  x : Phase
  L : 𝓡
  z : 𝓡
  δ : 𝓡

namespace Stroke

section
variable (p : Stroke)

/-!
`W` = η + L(T−z), `B` = clock in the kick flag after the first shear.
Writing c = W + ir, the kick takes c to

    c / (1 − shift × c),       shift = δ B.

This gives a denominator of `den'` = |1 − shift × c|²,
expressed here via `d` for easy factoring of the increment.
The `pump` term in `inc` accounts for the updated clock used by the last shear.

See Pivot for verification.
-/

def r := height p.D p.x
def W := twist p.x p.L p.z
def den := RibbonResponse.tone p.W p.r
def B := RibbonResponse.pump (dose p.D p.x p.L p.z)
def shift := p.δ • p.B
def d := p.W + p.W - p.shift * p.den
def den' := 1 - p.shift * p.d
def step := p.B * p.den'⁻¹

def diffQ := p.x.1 * (p.d * p.step)

def inc : Phase := (p.diffQ, (p.W * p.d - p.den) * p.step -
    RibbonResponse.note p.L * RibbonResponse.pump p.diffQ)

/-- Exact rational update. -/
def move := p.x + p.δ • p.inc

theorem zero (h : p.δ = 0) : p.move = p.x := by simp [move, h]

theorem tangent (h : p.δ = 0) : p.inc = swipe p.D p.x p.L p.z := by
  have s : p.shift = 0 := by rw [shift, h, zero_smul]
  have d₀ : p.d = p.W + p.W := by rw [d, s, zero_mul, sub_zero]
  have inv : (1 : RibbonResponse.Ribbon)⁻¹ = 1 := by
    have u : RibbonResponse.Bright 1 :=
      fun _ _ _ => by rw [RibbonResponse.Ribbon.n_one]; exact one_pos
    simpa using u.clear.mul_inv
  have st : p.step = p.B := by rw [step, den', s, zero_mul, sub_zero, inv, mul_one]
  have t : p.W * p.d - p.den = p.W^2 - p.r^2 := by rw [den, RibbonResponse.tone, d₀]; ring
  have q : p.diffQ = 2 * p.x.1 * (p.W * p.B) := by rw [diffQ, d₀, st]; ring
  rw [inc, q, t, st]
  rfl

end

structure Quiet (c : Scene) (p : Stroke) : Prop where
  hd : c.Axis p.D
  hx : c.Close p.x
  hL : ‖p.L‖ ≤ c.H
  hz : ‖p.z‖ ≤ c.H
  soft : ‖p.δ‖ ≤ c.softLimit

namespace Quiet

variable {c : Scene} {p : Stroke} (h : Quiet c p)
include h

theorem w : Fits p.W (c.H^2) := by
  rw [sq]
  exact (h.hx.fe.mono (by trop [c.hH])).add
    ((Fits.note h.hL).mul (h.hx.fq.pump.sub (.note h.hz)))

theorem w_close (s) {t} (ht : t ∈ RibbonResponse.tape) :
    ‖p.W.n s t - ((c.g t).η + p.L * (c.clock t - p.z))‖ ≤ c.ε * c.H := by
  rw [W, twist, bend, RibbonResponse.Ribbon.n_add, RibbonResponse.Ribbon.n_mul,
    RibbonResponse.Ribbon.n_sub, RibbonResponse.note_n, RibbonResponse.note_n,
    add_sub_add_comm, ← mul_sub, sub_sub_sub_cancel_right]
  trop [h.hL, c.hH, h.hx.clock s ht, h.hx.e s t ht]

theorem r : RibbonResponse.Bright p.r := h.hx.rpos h.hd

theorem den : RibbonResponse.Bright p.den := h.r.tone _

/-- Norm of denominator constant across quiet neighborhood. -/
theorem norm_den (s) {t} (ht : t ∈ RibbonResponse.tape) :
    ‖p.den.n s t‖ =
      max (‖(c.g t).η + p.L * (c.clock t - p.z)‖^2) (‖(c.g t).r‖^2) := by
  rw [Stroke.den, RibbonResponse.tone_n, Stroke.r, Poisson.norm_denom, ← h.hx.rnorm h.hd s ht]
  trop [h.w_close s ht, c.hH, c.small, h.hx.rlo h.hd s ht]

theorem den_hi : Fits p.den (c.H^4) :=
  (h.w.sq.add (h.hx.fr h.hd).sq).mono (by trop [c.hH])

theorem den_inv : Fits (p.den⁻¹) (c.H^4) := by
  intro s t ht
  rw [h.den.clear.n_inv s ht, norm_inv, h.norm_den s ht, ← h.hx.rnorm h.hd s ht]
  trop [c.hH, h.hx.rlo h.hd s ht]

theorem fB : Fits p.B (c.H^5) :=
  (h.hx.fq.mul h.den_inv).pump.mono (by trop [c.hH])

theorem fshift : Fits p.shift c.ε :=
  (h.fB.smul h.soft).mono (by unfold Scene.softLimit; trop [c.hH, c.hε])

theorem fd : Fits p.d (c.H^2) :=
  (h.w.add h.w).sub ((h.fshift.mul h.den_hi).mono (by trop [c.hH, c.small]))

theorem norm_den' (s) {t} (ht : t ∈ RibbonResponse.tape) : ‖p.den'.n s t‖ = 1 := by
  rw [den', RibbonResponse.Ribbon.n_sub, RibbonResponse.Ribbon.n_one]
  trop [(h.fshift.mul h.fd) s t ht, c.hH, c.small]

theorem clear : RibbonResponse.Clear p.den' := by
  intro s t ht
  exact norm_pos_iff.mp ((h.norm_den' s ht).symm ▸ one_pos)

theorem fstep : Fits p.step (c.H^5) := by
  have j : Fits (p.den'⁻¹) 1 := by
    intro s t ht
    rw [h.clear.n_inv s ht, norm_inv, h.norm_den' s ht, inv_one]
  exact (h.fB.mul j).mono (mul_one _).le

theorem diffQ : Fits p.diffQ (c.H^8) :=
  (h.hx.fq.mul (h.fd.mul h.fstep)).mono (by trop [c.hH])

theorem diffη : Fits p.inc.2 (c.H^9) := by
  have v := ((h.w.mul h.fd).mono (by trop [c.hH])).sub h.den_hi
  exact ((v.mul h.fstep).mono (by trop [c.hH])).sub
    (((Fits.note h.hL).mul h.diffQ.pump).mono (by trop [c.hH]))

theorem close : c.Close p.move :=
  h.hx.add ((h.diffQ.smul h.soft).mono (by unfold Scene.softLimit; trop [c.hH, c.hε]))
    ((h.diffη.smul h.soft).mono (by unfold Scene.softLimit; trop [c.hH, c.hε]))

end Quiet
end Stroke

/-!
## Triple move calculus

The triple formulas on NI families and discs in phase space.
-/

/-- Apply a triple to a state. -/
def brush (D : RibbonResponse.Ribbon) (L z δ : 𝓡) (x : Phase) :=
  Stroke.move ⟨D, x, L, z, δ⟩

variable {c : Scene} {D : RibbonResponse.Ribbon}

theorem ni_brush {A : Type} {A₀ : ℕ → Type} [Model A A₀] {S : Set A}
    {x : A → Phase} {L z δ : A → 𝓡}
    (hx : NearlyInternalOn x S) (hL : NearlyInternalOn L S)
      (hz : NearlyInternalOn z S) (hs : NearlyInternalOn δ S)
    (q : ∀ a ∈ S, Stroke.Quiet c ⟨D, x a, L a, z a, δ a⟩) :
    NearlyInternalOn (fun a => brush D (L a) (z a) (δ a) (x a)) S := by
  let p (a) : Stroke := ⟨D, x a, L a, z a, δ a⟩
  have hr := hx.fst.hmul (NearlyInternalOn.const D⁻¹)
  have w : NearlyInternalOn (fun a => (p a).W) S :=
    hx.snd.hadd (hL.note.hmul (hx.fst.pump.hsub hz.note))
  have t : NearlyInternalOn (fun a => (p a).den) S := w.hsq.hadd hr.hsq
  have b : NearlyInternalOn (fun a => (p a).B) S :=
    (hx.fst.hmul (t.hinv (fun _ h => (q _ h).den.clear))).pump
  have e := hs.hsmul b
  have d : NearlyInternalOn (fun a => (p a).d) S := (w.hadd w).hsub (e.hmul t)
  have v : NearlyInternalOn (fun a => (p a).step) S :=
    b.hmul (((NearlyInternalOn.const 1).hsub (e.hmul d)).hinv (fun _ h => (q _ h).clear))
  have u : NearlyInternalOn (fun a => (p a).diffQ) S := hx.fst.hmul (d.hmul v)
  have inc : NearlyInternalOn (fun a => (p a).inc) S :=
    u.prod ((((w.hmul d).hsub t).hmul v).hsub (hL.note.hmul u.pump))
  exact Asymptotic.NIOn.phase_add hx (Asymptotic.NIOn.phase_smul hs inc)

variable {L z : 𝓡}

private theorem disc_inc {x : 𝓡 → Phase} {δ : 𝓡 → 𝓡}
    (hx : Disc x) (hs : Disc δ)
    (q : ∀ a, ‖a‖ < 1 → Stroke.Quiet c ⟨D, x a, L, z, δ a⟩) :
    Disc (fun a => Stroke.inc ⟨D, x a, L, z, δ a⟩) := by
  have q0 := q 0 (by simp)
  let p (a) : Stroke := ⟨D, x a, L, z, δ a⟩
  have hr := hx.fst.mul (Disc.const D⁻¹)
  have w : Disc (fun a => (p a).W) :=
    hx.snd.add ((Disc.const (RibbonResponse.note L)).mul
      ((hx.fst.map RibbonResponse.pump).sub (Disc.const (RibbonResponse.note z))))
  have t : Disc (fun a => (p a).den) := (w.pow 2).add (hr.pow 2)
  have it := Disc.hinv t (fun _ h => (q _ h).den.clear) (fun _ h s _ ht =>
    (((q _ h).norm_den s ht).trans (q0.norm_den s ht).symm).le)
  have b : Disc (fun a => (p a).B) := (hx.fst.mul it).map RibbonResponse.pump
  have e := hs.smul b
  have d : Disc (fun a => (p a).d) := (w.add w).sub (e.mul t)
  have v : Disc (fun a => (p a).step) :=
    b.mul (Disc.hinv ((Disc.const (1 : RibbonResponse.Ribbon)).sub (e.mul d))
      (fun _ h => (q _ h).clear)
      (fun _ h s _ ht => (((q _ h).norm_den' s ht).trans (q0.norm_den' s ht).symm).le))
  have u : Disc (fun a => (p a).diffQ) := hx.fst.mul (d.mul v)
  exact u.prodMk ((((w.mul d).sub t).mul v).sub
    ((Disc.const (RibbonResponse.note L)).mul (u.map RibbonResponse.pump)))

theorem disc_brush {x : 𝓡 → Phase} {δ : 𝓡 → 𝓡}
    (hx : Disc x) (hs : Disc δ)
    (q : ∀ a, ‖a‖ < 1 → Stroke.Quiet c ⟨D, x a, L, z, δ a⟩) :
    Disc (fun a => brush D L z (δ a) (x a)) :=
  hx.add (hs.smul (disc_inc hx hs q))

/-- Pullback analytic also in varying amplitude.
Derivative at zero: scaled Lie derivative along triple tangent. -/
theorem Responds.brush {g : Phase → 𝓡} (hg : Responds c.room g)
    (hd : c.Axis D) {x : Phase} (hx : c.Close x)
    (hL : ‖L‖ ≤ c.H) (hz : ‖z‖ ≤ c.H) {k : 𝓡} (hk : ‖k‖ < c.softLimit) :
    let F a := g (brush D L z (k * a) x)
    IsTate F ∧ F 0 = g x ∧
      deriv F 0 = k * fderiv 𝓡 g x (ShearTransfer.swipe D x L z) := by
  intro F
  let r := cpowN (Real.log c.softLimit)
  have nr : ‖r‖ = c.softLimit :=
    (norm_cpowN _).trans (Real.exp_log ((norm_nonneg k).trans_lt hk))
  have lt : ‖k / r‖ < 1 := by trop [nr, hk]
  have eq (a) : r * (k / r * a) = k * a := by
    rw [← mul_assoc, mul_comm r, div_mul_cancel₀ _ (cpowN_pos _).ne']
  have q (a) (ha : ‖a‖ < 1) : Stroke.Quiet c ⟨D, x, L, z, r * a⟩ :=
    ⟨hd, hx, hL, hz, by trop [nr, ha]⟩
  have dr : Disc (fun a => r * a) := Disc.mul (.const _) Disc.id
  have zero : ShearTransfer.brush D L z (k * 0) x = x :=
    Stroke.zero _ (mul_zero k)
  refine ⟨?_, congrArg g zero, ?_⟩
  · have d := hg.rig (disc_brush (.const x) dr q) (fun _ ha => (q _ ha).close)
    simpa only [eq] using d _ lt
  have i : IsTate (fun a => Stroke.inc ⟨D, x, L, z, k * a⟩) := by
    simpa only [eq] using (disc_inc (.const x) dr q) _ lt
  have db : HasDerivAt (fun a => ShearTransfer.brush D L z (k * a) x)
    (k • ShearTransfer.swipe D x L z) 0 := by
    refine ((((hasDerivAt_id' (0 : 𝓡)).const_mul k).smul
      (i.differentiableAt (by simp)).hasDerivAt).const_add x).congr_deriv ?_
    rw [Stroke.tangent _ (mul_zero _), mul_zero, zero_smul, zero_add, mul_one]
  rw [← smul_eq_mul, ← map_smul]
  exact ((hg.diff (c.isOpen.mem_nhds hx)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 db zero.symm).deriv

end

/-!
## Single-step machine

All branches and their triples are fixed ahead of programming.
Only the weights vary. We synthesize a vector field and, using
a spike at the pilot key, also the identity action.
-/

open PressureLaw

/-- Derivative quadrature on [1/2,1]. -/
abbrev rack := Quad.slope

theorem rack_eq {f : 𝓡 → 𝓡} (hf : IsTate f) :
    pair (Asymptotic.Quad.wt rack) (fun i => f (Asymptotic.Quad.val rack i)) = deriv f 0 :=
  (Asymptotic.Quad.apply_pair rack f).trans (Quad.apply_slope hf)

/-- Same samples, reproducing evaluation at zero: differentiate z f(z). -/
def read (i : (Asymptotic.Quad.Node rack)) := Asymptotic.Quad.wt rack i * (Asymptotic.Quad.val rack) i

theorem var_read : Varies read := (Asymptotic.Quad.varWt rack).mul (Asymptotic.Quad.varVal rack)

theorem read_eq {f : 𝓡 → 𝓡} (hf : IsTate f) :
    pair read (fun i => f (Asymptotic.Quad.val rack i)) = f 0 := by
  simp only [pair, read, mul_assoc]
  have ht : IsTate (fun z => z * f z) := IsTate.mul IsTate.id hf
  refine (rack_eq ht).trans ?_
  exact (((hasDerivAt_id' _).mul (hf.differentiableAt (by simp)).hasDerivAt).congr_deriv
    (by simp)).deriv

variable [Machine]

/-- Derivative weights for the actual kick strength. -/
def take (i : (Asymptotic.Quad.Node rack)) := kickSize⁻¹ * (Asymptotic.Quad.wt rack) i

theorem var_take : Varies take := (Varies.const _).mul (Asymptotic.Quad.varWt rack)

theorem take_eq {f : 𝓡 → 𝓡} (hf : IsTate f) {x : 𝓡}
    (hd : deriv f 0 = kickSize * x) :
    pair take (fun i => f (Asymptotic.Quad.val rack i)) = x := by
  unfold take
  rw [pair_scale (Asymptotic.Quad.varWt rack)
    ((Asymptotic.Quad.varVal rack).comp (Quad.ni_sample hf) (Asymptotic.Quad.val_mem rack)),
    rack_eq hf, hd, inv_mul_cancel_left₀ kickSize_ne]

open Classical in
def spike (i : Key) : 𝓡 := if i = pilot then 1 else 0

theorem var_spike : Varies spike := by
  classical
  exact (Change.id.select_eq (.const _)).branch_ite (.const _) (.const _)

theorem spike_eq (f : Key → 𝓡) : pair spike f = f pilot := by
  rw [pair, total_single pilot]
  · simp [spike]
  · intro j h; simp [spike, h]

/-- Choices in a single step: slope key and amplitude sample. -/
abbrev Step := Key × (Asymptotic.Quad.Node rack)

/-- Weights to hold the identity. -/
def pad : Step → 𝓡 := tensor spike read

/-- Weights to realize a vector field. -/
def ask (w : Key → 𝓡) : Step → 𝓡 := tensor w take

def amp (i : (Asymptotic.Quad.Node rack)) := kickSize * (Asymptotic.Quad.val rack) i

theorem var_pad : Varies pad := var_spike.tensor var_read
theorem var_amp : Varies amp := (Varies.const _).mul (Asymptotic.Quad.varVal rack)

variable [RibbonResponse.Blade]

/-- Step moves. -/
def action (D : RibbonResponse.Ribbon) (i : Step) :=
  brush D (keyL i.1) (keyZ i.1) (amp i.2)

/-- The machine meets cost limits. -/
structure Ready (c : Scene) : Prop where
  hL (i) : ‖keyL i‖ ≤ c.H
  hz (i) : ‖keyZ i‖ ≤ c.H
  soft : ‖kickSize‖ < c.softLimit

namespace Ready

variable {c : Scene} (h : Ready c) {D : RibbonResponse.Ribbon} (hd : c.Axis D) {x : Phase}
include h hd

theorem quiet (hx : c.Close x) (i : Step) :
    Stroke.Quiet c ⟨D, x, keyL i.1, keyZ i.1, amp i.2⟩ :=
  ⟨hd, hx, h.hL _, h.hz _, by dsimp [amp]; trop [h.soft, Asymptotic.Quad.norm_val rack i.2]⟩

theorem acts : Acts c.room c.room (action D) where
  mem i _ hx := (h.quiet hd hx i).close
  rig i _ hx mx := disc_brush hx (.const _) (fun _ ha => h.quiet hd (mx _ ha) i)
  ni hi hx mx := ni_brush hx ((varL.pull Change.id.fst).joint hi)
    ((varZ.pull Change.id.fst).joint hi) ((var_amp.pull Change.id.snd).joint hi)
    (fun _ hp => h.quiet hd (mx hp) _)

theorem holds : Holds c.room (action D) pad where
  varies := var_pad
  eq hg _ hx := by
    rw [pull, pad, pair_tensor var_spike var_read ((h.acts hd).values hg hx), spike_eq]
    have b := hg.brush hd hx (h.hL pilot) (h.hz pilot) h.soft
    exact (read_eq b.1).trans b.2.1

end Ready

/-- Weights on keys satisfy moment conditions throughout the quiet neighborhood. -/
structure Score (c : Scene) (w : Key → 𝓡) (f : 𝓡 → 𝓡) : Prop where
  varies : Varies w
  tune : Regular f
  chord {D x} : c.Axis D → c.Close x → TunedAt w f D x

variable {c : Scene} {w : Key → 𝓡} {f : 𝓡 → 𝓡} {D : RibbonResponse.Ribbon}

/-- Realize the programmed field with a single step (one triple). -/
theorem Score.realizes (s : Score c w f) (h : Ready c) (hd : c.Axis D) :
    Realizes c.room (action D) (ask w) (play D f) where
  varies := s.varies.tensor var_take
  eq hg _ hx := by
    rw [pull, ask, pair_tensor s.varies var_take ((h.acts hd).values hg hx),
      ← hg.swipe (c.isOpen.mem_nhds hx) hd.clear
        (Scene.Close.rpos hx hd) s.tune s.varies (s.chord hd hx)]
    refine congrArg (pair w) (funext fun i => ?_)
    have b := hg.brush hd hx (h.hL i) (h.hz i) h.soft
    exact take_eq b.1 b.2.2

end PressureFeedback.ShearTransfer

end

end OAI.MathematicalPhysics.NavierStokes

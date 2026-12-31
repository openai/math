module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootFormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieTransfer

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra

/-!
# Comparing the action gradients locally

A Taylor estimate for the plateau comparison in ADS Y leak. Working at
one galaxy, compare the gradient at the actual solution with that at a
smoothed field. The output involves an effective Hessian.

Schematic notation:

* `tied` is the quadratic substitution u ↦ v.
* `rawVar F v` is the gradient in raw variables, `gGrad F u`
  the pullback gradient with principal linear term K u subtracted.
* x in u variables is the actual solution.
* Compare x and y, both within error e of z. Test slot t.
* v models `tied z`.

Claim to order e²:

    gGrad(x) − gGrad(y) ≈
        (D * Q * D − K)(x−y)

where Q is the raw Hessian at v and D the derivative of `tied` at z.
(The stars above just mean matrix multiplication with first D
transposed.) We don't even need x or y to be close to z outside this galaxy.

Elementary points:

* This gets rid of one term since `rawVar F (tied x) = 0`.
* Thus Taylor can be used at the level of the raw gradient.
* We may use a localized version of x−y in the result.

Uses the `Voucher` / `Postage` bookkeeping. Everything in this calculation
can be by crude prices; the *application* of the formula will require
much more careful estimates.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

/-! ## Composing bills

We estimate modulo negligible errors in the post-diagonal setting.
Play two scales off each other:

* costs (typically size of a field) to pay with or be paid,
  at the `faint` level, allowing subpower losses in m;
* structural properties (location and pitch; errors negligible),
  at the `coarse` level.
-/

section
open Ultra Micro RM Years

variable [Request] [Design] [Scene]

theorem faint_coarse : faint ≤ coarse :=
  Budget.subpow_le_poly ..

/-- A scalar bound. -/
def Paid (z : Hy ℂ) (A : Hy ℝ) : Prop := ‖z‖ ≲[faint] A

namespace Paid
variable {x y : Hy ℂ} {A B : Hy ℝ}

theorem bound (h : Paid x A) : ‖x‖ ≲[faint] A := h

theorem weaken (h : Paid x A) (e : A ≲[faint] B) : Paid x B :=
  h.bound.trans e

theorem congr (h : Paid x A) (e : Ev (x = y)) : Paid y A := by
  have h' : Ev (‖x‖ = ‖y‖) := e.mono fun f => congrArg _ f
  unfold Paid at *
  aprice [h, h']

theorem finish (h : Paid x A) (e : Ev (y = x)) (s : A ≲[faint] B) : Paid y B :=
  (h.congr (e.mono Eq.symm)).weaken s

theorem of_negligible (h : ‖x‖ ≺[coarse] 1) (s : 1 ≲[coarse] A) : Paid x A := by
  unfold Paid
  aprice [h, s]

theorem add (h : Paid x A) (g : Paid y A) : Paid (x+y) A := by
  have b : Ev (‖x+y‖ ≤ ‖x‖ + ‖y‖) := .of_forall (norm_add_le x y)
  unfold Paid at *
  aprice [h,g,b]

theorem sub (h : Paid x A) (g : Paid y A) : Paid (x-y) A := by
  have b : Ev (‖x-y‖ ≤ ‖x‖ + ‖y‖) := .of_forall (norm_sub_le x y)
  unfold Paid at *
  aprice [h,g,b]

theorem link {z : Hy ℂ} (h : Paid (x-y) A) (g : Paid (y-z) A) : Paid (x-z) A :=
  (h.add g).congr (.of_forall (sub_add_sub_cancel x y z))

theorem of_sub (h : Paid (x-y) A) (g : Paid y A) : Paid x A :=
  (h.add g).congr (.of_forall (sub_add_cancel x y))

theorem mul_const (h : Paid x A) (c : ℂ) : Paid (c * x) A := by
  have b : Ev (‖c * x‖ = ‖c‖ * ‖x‖) := .of_forall (norm_mul ..)
  unfold Paid at *
  aprice [h,b]
end Paid

theorem negligible_to_faint {I : Type} {x : Hy (CField I)} {A : Hy ℝ}
    (h : Moot x) (hA : 1 ≲[coarse] A) : OBall faint 1 x A := by
  apply RBall.iff.mpr
  refine ⟨h.fits, ?_⟩
  have e := h.norm
  aprice [hA,e]

/-! ### Estimates at a galaxy

The two types are complementary. `Voucher` controls a field when tested
in the galaxy; it doesn't require global smallness. `Postage` controls the
galaxy-localized test. Both include an ambient conormal polynomial bound
to order `k`. Voucher asks for a representative with the indicated price
for derivatives through that order. For postage the price is just for L².

For operating modulo negligible terms it's useful that the price in each
case has to absorb a non-negligible quantity. We use representatives
with reliable costs (comparable to 1 up to a polynomial either way).
-/

structure Voucher {I : Type} (k : ℕ) (i : HPane) (x : Hy (CField I)) (A : Hy ℝ) : Prop where
  whole : Motif k x
  proxy : ∃ y : Hy (CField I), Agree x y i ∧ Around y i ∧
    ∃ B : Hy ℝ, B ≐[coarse] 1 ∧ B ≲[faint] A ∧ MotifOver k faint B y

structure Postage {I : Type} (k : ℕ) (i : HPane) (x : Hy (CField I)) (A : Hy ℝ) : Prop where
  whole : Motif k x
  here : RM.Near x i
  cost : ∃ B : Hy ℝ, B ≐[coarse] 1 ∧ B ≲[faint] A ∧ OBall faint 1 x B

variable {I : Type} {i : HPane} {k : ℕ} {x y : Hy (CField I)} {A B : Hy ℝ}

theorem motifOf (h : MotifOver k faint A x) (s : A ≐[coarse] 1) : Motif k x :=
  (h.mono_budget faint_coarse).mono s.1

private theorem mergeCosts {a b : Hy ℝ}
    (sa : a ≐[coarse] 1) (sb : b ≐[coarse] 1)
    (ha : a ≲[faint] A) (hb : b ≲[faint] A) :
    ∃ c : Hy ℝ, c ≐[coarse] 1 ∧ c ≲[faint] A ∧ a ≲[faint] c ∧ b ≲[faint] c := by
  exact ⟨max |a| |b|, by aprice [sa,sb,ha,hb]⟩

namespace Voucher

theorem covers (h : Voucher k i x A) : 1 ≲[coarse] A := by
  obtain ⟨_, _, _, B, s, b, _⟩ := h.proxy
  exact s.2.trans (b.mono faint_coarse)

theorem proxy' (h : Voucher k i x A) :
    ∃ y : Hy (CField I), Agree x y i ∧ Motif k y ∧ MotifOver k faint A y := by
  obtain ⟨y, e, _, _, s, b, g⟩ := h.proxy
  exact ⟨y, e, motifOf g s, g.mono b⟩

theorem weaken (h : Voucher k i x A) (s : A ≲[faint] B) : Voucher k i x B := by
  obtain ⟨y, e, r, C, g, t, m⟩ := h.proxy
  exact ⟨h.whole, y, e, r, C, g, t.trans s, m⟩

variable [GalaxyAPI]

theorem direct (s : A ≐[coarse] 1) (h : MotifOver k faint A x) (r : Around x i) :
    Voucher k i x A :=
  ⟨motifOf h s, x, .rfl, r, A, s, .refl _, h⟩

theorem replace (h : Voucher k i x A) (e : Agree y x i) (m : Motif k y) :
    Voucher k i y A := by
  obtain ⟨z, g, t⟩ := h.proxy
  exact ⟨m, z, e.trans g, t⟩

theorem congr (h : Voucher k i x A) (e : Ev (x = y)) : Voucher k i y A :=
  h.replace (.of_ev_eq (e.mono Eq.symm)) (h.whole.congr e)

variable [Fintype I] [RoughAPI]

theorem zero (s : A ≐[coarse] 1) : Voucher (I := I) k i 0 A :=
  direct s .zero .zero

theorem add (h : Voucher k i x A) (g : Voucher k i y A) : Voucher k i (x+y) A := by
  obtain ⟨u, e, r, a, sa, ha, m⟩ := h.proxy
  obtain ⟨v, f, t, b, sb, hb, n⟩ := g.proxy
  obtain ⟨c, sc, hc, xa, yb⟩ := mergeCosts sa sb ha hb
  exact ⟨h.whole.add g.whole, u+v, e.add f, r.add t, c, sc, hc, (m.mono xa).add (n.mono yb)⟩

theorem neg (h : Voucher k i x A) : Voucher k i (-x) A := by
  obtain ⟨u, e, r, a, sa, ha, m⟩ := h.proxy
  exact ⟨h.whole.neg, -u, e.neg, r.neg, a, sa, ha, m.neg⟩

theorem sub (h : Voucher k i x A) (g : Voucher k i y A) : Voucher k i (x-y) A :=
  (h.add g.neg).congr (.of_forall (sub_eq_add_neg x y).symm)

end Voucher

namespace Postage

theorem covers (h : Postage k i x A) : 1 ≲[coarse] A := by
  obtain ⟨B, s, b, _⟩ := h.cost
  exact s.2.trans (b.mono faint_coarse)

theorem ball (h : Postage k i x A) : OBall faint 1 x A := by
  obtain ⟨_, _, b, f⟩ := h.cost
  exact f.trans b

theorem weaken (h : Postage k i x A) (s : A ≲[faint] B) : Postage k i x B := by
  obtain ⟨C, u, t, f⟩ := h.cost
  exact ⟨h.whole, h.here, C, u, t.trans s, f⟩

theorem direct (s : A ≐[coarse] 1) (h : Motif k x) (r : RM.Near x i) (b : OBall faint 1 x A) :
    Postage k i x A :=
  ⟨h, r, A, s, .refl _, b⟩

variable [GalaxyAPI]

theorem congr (h : Postage k i x A) (e : Ev (x = y)) : Postage k i y A := by
  obtain ⟨C, u, t, f⟩ := h.cost
  exact ⟨h.whole.congr e, h.here.congr e, C, u, t, f.congr e⟩

variable [Fintype I] [RoughAPI]

theorem add (h : Postage k i x A) (g : Postage k i y A) : Postage k i (x+y) A := by
  obtain ⟨a, sa, ha, m⟩ := h.cost
  obtain ⟨b, sb, hb, n⟩ := g.cost
  obtain ⟨c, sc, hc, xa, yb⟩ := mergeCosts sa sb ha hb
  exact ⟨h.whole.add g.whole, h.here.add g.here, c, sc, hc, (m.trans xa).add (n.trans yb)⟩

theorem neg (h : Postage k i x A) : Postage k i (-x) A := by
  obtain ⟨C, u, t, f⟩ := h.cost
  exact ⟨h.whole.neg, h.here.neg, C, u, t, f.neg⟩

theorem sub (h : Postage k i x A) (g : Postage k i y A) : Postage k i (x-y) A :=
  (h.add g.neg).congr (.of_forall (sub_eq_add_neg x y).symm)

end Postage

end

open Ultra Micro RM Years Action
open Null

/-! ### Price of the tie -/

variable [Request] [Design] [Scene]
  {i : HPane} {A B C T : Hy ℝ}

section

variable [Pace] [Span]

/-- The loss J will cover the tie price at the current window. -/
structure Allowance (i : HPane) (J : Hy ℝ) : Prop where
  large : 1 ≲[faint] J
  sane : J ≐[coarse] 1
  covers : P (mark i) ^ 24 ≲[faint] J

namespace Allowance
variable [GoodSpan] [Tie] [TieTransferAPI]
  {x y : Hy RawField} {J : Hy ℝ} (j : Allowance i J)
include j

theorem tie_bill (hx : Voucher 4 i x A) (hy : Voucher 4 i y B) :
    Voucher 4 i (tie x y) (J*A*B) := by
  obtain ⟨u, ex, rx, a, sa, ba, mx⟩ := hx.proxy
  obtain ⟨v, ey, ry, b, sb, bb, my⟩ := hy.proxy
  have ax := hx.whole.ball
  have ay := hy.whole.ball
  have ax' := (motifOf mx sa).ball
  have ay' := (motifOf my sb).ball
  refine
    ⟨tie_transfer.motif ax ay 4,
    tie u v,
    tie_transfer.agree ax ay ax' ay' ex ey,
    tie_transfer.around ax' ay' (.inl rx),
    J*a*b, ?_, ?_,
    (tie_transfer.crude mx.ball my.ball sa sb (.inl rx) 4).mono ?_⟩
  · aprice [sa,sb,j.sane]
  · exact (Budget.Bound.mul ((Budget.Bound.refl _).mul ba) bb)
  · aprice [j.covers]

variable [GalaxyAPI]

theorem tie_postage (hx : Voucher 4 i x A) (hy : Postage 4 i y B) :
    Postage 4 i (tie x y) (J*A*B) := by
  obtain ⟨u, ex, rx, a, sa, ba, mx⟩ := hx.proxy
  obtain ⟨b, sb, bb, my⟩ := hy.cost
  have ax := hx.whole.ball
  have ay := hy.whole.ball
  have ax' := (motifOf mx sa).ball
  have near₁ := tie_transfer.near ax ay (.inr hy.here)
  have near₂ := tie_transfer.near ax' ay (.inr hy.here)
  have agree := tie_transfer.agree ax ay ax' ay ex .rfl
  have cmp : J*a*b ≐[coarse] 1 := by aprice [sa,sb,j.sane]
  refine ⟨tie_transfer.motif ax ay 4, near₁,
    J*a*b, cmp, by aprice [ba,bb], ?_⟩
  have err := negligible_to_faint ((near₁.sub near₂).moot agree.sub_zero_right) cmp.2
  have model := (tie_transfer.crude mx.ball my sa sb (.inl rx) 4).ball
  exact (err.add (model.trans (by aprice [j.covers]))).congr (.of_forall (sub_add_cancel ..))

variable [RoughAPI]

theorem dr_bill (hx : Voucher 4 i x J) (hy : Voucher 4 i y A) :
    Voucher 4 i (tieDeriv x y) (J^2*A) := by
  have b : Voucher 4 i (tie x y) (J^2*A) :=
    (j.tie_bill hx hy).weaken (by aprice [])
  exact ((hy.weaken (by aprice [j.large])).add (b.add b)).congr
    (.of_forall (by intro; rw [tieDeriv, two_smul]))

theorem dr_postage (hx : Voucher 4 i x J) (hy : Postage 4 i y A) :
    Postage 4 i (tieDeriv x y) (J^2*A) := by
  have b : Postage 4 i (tie x y) (J^2*A) :=
    (j.tie_postage hx hy).weaken (by aprice [])
  exact ((hy.weaken (by aprice [j.large])).add (b.add b)).congr
    (.of_forall (by intro; rw [tieDeriv, two_smul]))

theorem dr_postage_diff {t : Hy RawField} (hx : Voucher 4 i (x-y) A) (ht : Postage 4 i t T) :
    Postage 4 i (tieDeriv x t - tieDeriv y t) (J*A*T) := by
  have b := j.tie_postage hx ht
  exact (b.add b).congr (.of_forall (by
    intro
    rw [tieDeriv, tieDeriv, add_sub_add_left_eq_sub, ← smul_sub, two_smul,
      linear_tie.one.map_sub]))
end Allowance

end

lemma tieTaylor [Tie] [TieAPI] [UIdx] [Horizon] (x z : RawField) :
    tied x - tied z - tieDeriv z (x-z) = tie (x-z) (x-z) := by
  simp only [tied, tieDeriv, two_smul, linear_tie.one.map_sub, linear_tie.two.map_sub,
    TieAPI.tie_comm x z]
  abel

section

namespace Allowance

variable [Pace] [Span] [GoodSpan] [Tie] [TieTransferAPI] [GalaxyAPI] [RoughAPI]
  {x z : Hy RawField} {J E : Hy ℝ} (j : Allowance i J)
include j

theorem tied_bill (hz : Voucher 4 i z J) :
    Voucher 4 i (tied z) (J^3) :=
  (hz.weaken (by aprice [j.large])).add ((j.tie_bill hz hz).weaken (by aprice []))

variable [TieAPI]

omit [RoughAPI] in
theorem tied_quadratic (hx : Voucher 4 i (x-z) E) :
    Voucher 4 i (tied x - tied z - tieDeriv z (x-z)) (J*E^2) :=
  ((j.tie_bill hx hx).congr (.of_forall (tieTaylor x z).symm)).weaken (by aprice [])

theorem tied_diff (hz : Voucher 4 i z J)
    (s : E ≲[faint] J) (hx : Voucher 4 i (x-z) E) :
    Voucher 4 i (tied x - tied z) (J^2*E) :=
  (((j.tied_quadratic hx).weaken (by aprice [s])).add (j.dr_bill hz hx)).congr
    (.of_forall (sub_add_cancel ..))

end Allowance
end

/-! ### Local prices for raw forms

To use crude estimates at a galaxy:
replace arguments by global representatives that agree there.
-/

lemma Paid.patch {x y : Hy ℂ} (s : 1 ≲[coarse] A)
    (z : Hy ℂ) (h : ‖z‖ ≺[coarse] 1) (e : Ev (z = x - y)) (g : Paid y A) :
    Paid x A :=
  ((Paid.of_negligible h s).congr e).of_sub g

section
variable [RawKit] [Stage] [RawFormAPI] [RoughAPI]
  {x y z t : Hy RawField}

lemma payCubic (hx : Voucher 4 i x A) (hy : Voucher 4 i y B) (ht : Postage 4 i t T) :
    Paid (cubic x y t) (A * B * T) := by
  obtain ⟨u, ax, ux, un⟩ := hx.proxy'
  obtain ⟨v, ay, vy, vn⟩ := hy.proxy'
  have s : 1 ≲[coarse] A * B * T := by aprice [hx.covers, hy.covers, ht.covers]
  refine .patch s _
    (RawFormAPI.cubic_near_zero (hx.whole.sub ux) hy.whole ht.whole
      ax.sub_zero_right ht.here)
    (.of_forall (linear_cubic.one.map_sub ..)) ?_
  refine .patch (y := cubic u v t) s _
    (RawFormAPI.cubic_near_zero (hy.whole.sub vy) ux ht.whole
      ay.sub_zero_right ht.here) ?_ ?_
  · filter_upwards [RawFormAPI.cubic_swap01] with _ e
    rw [e (y-v), linear_cubic.two.map_sub]
  exact RawFormAPI.cubic_crude un vn ht.whole.conorm ht.ball

lemma payQuartic (hx : Voucher 4 i x A) (hy : Voucher 4 i y B) (hz : Voucher 4 i z C)
    (ht : Postage 4 i t T) :
    Paid (quartic x y z t) (A * B * C * T) := by
  obtain ⟨u, ax, ux, un⟩ := hx.proxy'
  obtain ⟨v, ay, vy, vn⟩ := hy.proxy'
  obtain ⟨w, az, wz, wn⟩ := hz.proxy'
  have s : 1 ≲[coarse] A * B * C * T := by aprice [hx.covers, hy.covers, hz.covers, ht.covers]
  refine .patch s _
    (RawFormAPI.quartic_near_zero (hx.whole.sub ux) hy.whole hz.whole ht.whole
      ax.sub_zero_right ht.here)
    (.of_forall (linear_quartic.one.map_sub ..)) ?_
  refine .patch (y := quartic u v z t) s _
    (RawFormAPI.quartic_near_zero (hy.whole.sub vy) ux hz.whole ht.whole
      ay.sub_zero_right ht.here) ?_ ?_
  · filter_upwards [RawFormAPI.quartic_swap01] with _ e
    rw [e (y-v), linear_quartic.two.map_sub]
  refine .patch (y := quartic u v w t) s _
    (RawFormAPI.quartic_near_zero (hz.whole.sub wz) ux vy ht.whole
      az.sub_zero_right ht.here) ?_ ?_
  · filter_upwards [RawFormAPI.quartic_swap01, RawFormAPI.quartic_swap12] with _ e f
    rw [e (z-w), f u (z-w), linear_quartic.three.map_sub]
  exact RawFormAPI.quartic_crude un vn wn ht.whole.conorm ht.ball

end

omit [Request] [Design] [Scene] in
theorem cbOne {b : Budget} {I : Type} [Swap I] {x : Hy (CField I)}
    (h : OBall b 1 x A) : OBall b 1 (cbar x) A := by
  obtain ⟨t, g, s⟩ := h
  refine ⟨t, g.mono fun p => ?_, s⟩
  rw [cbar]
  exact Signed.bar_ball _ (fun _ => rfl) p

omit [Request] [Design] [Scene] in
lemma bar_raw (x : RawField) : cbar x = barOp x :=
  funext fun p => cbar_apply x p

lemma payK [RoughAPI] [Kit] [KitCost] [GalaxyAPI] [BrightSky] {x t : Hy RawField}
    (hx : Voucher 4 i x A) (ht : Postage 4 i t T) :
    Paid (cbra t (opK x)) (A * T) := by
  obtain ⟨u, ax, ux, un⟩ := hx.proxy'
  have mf : OMB faint 1 1 opK 1 :=
    RMB.mono (by simpa only [add_zero, Lane.wt_zero] using KitCost.k.shift.bound 0)
      (Budget.base_le _)
  have mc := mf.mono faint_coarse
  have e := ax.op KitCost.k_deep mc (hx.whole.ball.sub ux.ball)
  have near : RM.Near (cbar t) i := ht.here.bar.congr (.of_forall (bar_raw t).symm)
  have poly : OBall coarse 1 (opK x - opK u) 1 :=
    ((mc.ap hx.whole.ball).sub (mc.ap ux.ball)).trans (by aprice [])
  have n : ‖cbra t (opK x - opK u)‖ ≺[coarse] 1 :=
    e.pair near poly (cbOne ht.whole.ball)
  refine .patch (by aprice [hx.covers, ht.covers]) _ n
    (.of_forall (linear_cbra.two.map_sub ..)) ?_
  have p : Paid (cbra t (opK u)) (T * (1 * A)) :=
    (cbOne ht.ball).pair_one (mf.ap un.ball)
  exact p.weaken (by aprice [])

section

omit [Request] [Design] [Scene]
variable [Period] [RawKit] [KitPt] [StagePt]

/-- Raw Hessian. -/
def hess (v d t : RawField) : ℂ :=
  cbra t (opK d) + rawB v d t

lemma hess_expand (v d t) :
    hess v d t = cbra t (opK d) + 6 * cubic v d t + 12 * quartic v v d t := by
  unfold hess rawB cubic quartic
  ring

lemma linear_hess (v) : Laws₂ (hess v) where
  one := (linear_cbra.two.comp linear_ap).add linear_rawB.one
  two := linear_cbra.one.add linear_rawB.two

lemma rawVar_expand (F v t) :
    rawVar F v t =
      (cbra t (opK v) - cbra t F) + 3 * cubic v v t + 4 * quartic v v v t := by
  unfold rawVar cubic quartic
  rw [linear_cbra.two.map_sub]
  ring

end

variable [RawKit] [Stage] [Kit] [RawFormAPI]

/-! ### Elementary raw Taylor formula -/

lemma taylor :
    Ev (∀ (F x v t : RawField),
      rawVar F x t - rawVar F v t - hess v (x-v) t =
        3 * cubic (x-v) (x-v) t +
        12 * quartic v (x-v) (x-v) t +
        4 * quartic (x-v) (x-v) (x-v) t) := by
  filter_upwards [RawFormAPI.cubic_swap01,
    RawFormAPI.quartic_swap01, RawFormAPI.quartic_swap12] with _ c a b
  intro F x v t
  obtain ⟨d, rfl⟩ : ∃ d, x = v+d := ⟨x-v, (add_sub_cancel v x).symm⟩
  rw [add_sub_cancel_left, hess_expand, rawVar_expand, rawVar_expand,
      linear_ap.map_add, linear_cbra.two.map_add]
  simp only [linear_cubic.one.map_add, linear_cubic.two.map_add, linear_quartic.one.map_add,
    linear_quartic.two.map_add, linear_quartic.three.map_add,
    c d v, a d v, b _ d v]
  ring

variable [RoughAPI]

lemma payTaylor {F x v t : Hy RawField}
    (hx : Voucher 4 i (x-v) A) (hv : Voucher 4 i v B)
    (l : 1 ≲[faint] B) (s : A ≲[faint] B) (ht : Postage 4 i t T) :
    Paid (rawVar F x t - rawVar F v t - hess v (x-v) t) (B*A^2*T) := by
  refine Paid.congr ?_ (taylor.mono fun g => (g ..).symm)
  apply Paid.add
  · apply Paid.add
    · exact ((payCubic hx hx ht).mul_const 3).weaken (by aprice [l])
    exact ((payQuartic hv hx hx ht).mul_const 12).weaken (by aprice [])
  exact ((payQuartic hx hx hx ht).mul_const 4).weaken (by aprice [s])

variable [KitCost] [GalaxyAPI] [BrightSky]

lemma payHess {v d t : Hy RawField}
    (hv : Voucher 4 i v B) (l : 1 ≲[faint] B)
    (hd : Voucher 4 i d A) (ht : Postage 4 i t T) :
    Paid (hess v d t) (B^2*A*T) := by
  refine Paid.congr ?_ (.of_forall (hess_expand ..).symm)
  apply Paid.add
  · apply Paid.add
    · exact (payK hd ht).weaken (by aprice [l])
    exact ((payCubic hv hd ht).mul_const 6).weaken (by aprice [l])
  exact ((payQuartic hv hv hd ht).mul_const 12).weaken (by aprice [])

/-! ### Local comparison -/

/-- Formula for the change in the action gradient from y to x
(at the actual solution x, against the same force).

`hz`: reference z.
`hv`: raw representative v that's close to the tied z.
`hd`: a local version d of the direction x−y.
`hx`, `hy`: both x and y within E of z.
`hx₀`: raw gradient vanishes.
`ht`: the test is postageed for this galaxy.

The main term comes from applying the raw Hessian at v and
the tie derivative at z. -/
theorem Allowance.secant [Pace] [Span] [GoodSpan] [Tie] [TieAPI] [TieTransferAPI]
    {J E : Hy ℝ} (j : Allowance i J) (hE : E ≐[coarse] 1) (s : E ≲[faint] J)
    {F x y z v d t : Hy RawField}
    (hz : Voucher 4 i z J)
    (hv : Voucher 4 i (v - tied z) (J^2*E))
    (md : Motif 4 d) (hd : Agree (x-y) d i)
    (hx : Voucher 4 i (x-z) E)
    (hy : Voucher 4 i (y-z) E)
    (hx₀ : ∀ a : Hy RawField, Conorm a → Ev (rawVar F (tied x) a = 0))
    (ht : Postage 4 i t T) :
    Paid ((gGrad F x t - gGrad F y t) -
      (hess v (tieDeriv z d) (tieDeriv z t) - cbra t (opK d)))
      (J^10 * E^2 * T) := by
  have l := j.large
  have s1 : J^2*E ≲[faint] J^3 := by aprice [s]
  have l1 : 1 ≲[faint] J^3 := by aprice [l]
  have xt := j.dr_postage (((hx.weaken s).add hz).congr (.of_forall (sub_add_cancel ..))) ht
  have yt := j.dr_postage (((hy.weaken s).add hz).congr (.of_forall (sub_add_cancel ..))) ht
  have yt' := j.dr_postage_diff hy ht

  -- Bills for directions.
  have a := (hx.sub hy).congr (.of_forall (sub_sub_sub_cancel_right ..))
  have zd := j.dr_bill hz (a.replace hd.symm md)
  have da : Voucher 4 i (x-y-d) (E^2) :=
    (Voucher.zero (by aprice [hE])).replace hd.sub_zero_right (a.whole.sub md)
  have delta : Voucher 4 i (tied x - tied y - tieDeriv z d) (J^2*E^2) := by
    have b := (j.tied_quadratic hx).sub (j.tied_quadratic hy)
    refine ((b.weaken (by aprice [l])).add (j.dr_bill hz da)).congr (.of_forall ?_)
    intro
    simp only [linear_tieDeriv.map_sub]
    abel

  -- Bills for base points.
  have vb := ((hv.weaken s1).add (j.tied_bill hz)).congr (.of_forall (sub_add_cancel ..))
  have vx := ((j.tied_diff hz s hx).sub hv).congr (.of_forall (sub_sub_sub_cancel_right ..))
  have vy := ((j.tied_diff hz s hy).sub hv).congr (.of_forall (sub_sub_sub_cancel_right ..))

  -- Combine the raw Taylor errors and the direction/test changes.
  have p₁ := payTaylor (F := F) vx vb l1 s1 yt
  have p₂ := payTaylor (F := F) vy vb l1 s1 yt
  have p₃ := payHess vb l1 delta yt
  have p₄ := payHess vb l1 zd yt'
  have p₅ := payK da ht
  have h := (p₁.sub p₂).weaken (B := J^10 * E^2 * T) (by aprice [l])
  have k := h.add (p₃.weaken (by aprice []))
  have q := k.add (p₄.weaken (by aprice [l]))
  refine (q.sub (p₅.weaken (by aprice [l]))).congr ?_

  -- Algebra: the raw gradient vanishes at x against both tests!
  filter_upwards [hx₀ _ xt.whole.conorm, hx₀ _ yt.whole.conorm] with _ rx ry
  simp only [gGrad, rx, ry,
    (linear_hess v).one.map_sub, (linear_hess v).two.map_sub,
    linear_ap.map_sub, linear_cbra.two.map_sub]
  abel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau

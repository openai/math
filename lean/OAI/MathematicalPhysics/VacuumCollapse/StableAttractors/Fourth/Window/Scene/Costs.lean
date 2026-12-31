module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Laws
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.RelaySpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Relay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRounding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.RadBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Gal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RadSolver
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Generator estimates

Costs measured on torus signals, in the wave strip. We prove L²
estimates with transverse derivative budgets; periodic Hardy argument
for singular weights; apply to longitudinal and circuit lower layers.

The generators themselves are `side` (diagonal block), `stream`
(reference evolution), `swift` (packet model). All act on ordinary
fields, are linear everywhere (using `Dop` derivatives as in Axial),
and are built in the same general form. We prove

* `swift_err` and `stream_err` comparing them on the appropriate
  responses: this is how we'll gain a power at every feedback step;
* `check_bill` and `Synced.equation` for limit passage in
  the full equation and reading off axial residuals.

Finally, we give the specification `Splits` for the splitter, to be
proved in Packets. This involves only the simple generator `swift`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene

set_option autoImplicit false

open StableAttractors StableAttractors.Torus
open scoped StableAttractors.Accelerate StableAttractors.FastAdditive

open scoped StableAttractors.Dominance StableAttractors.Est StableAttractors.Price

open Axial

/-!
## A transverse Hardy estimate

The singular weight multiplier needs only one derivative. Here is a
short divergence proof (avoids anisotropic Fourier counting). A log
loss is fine in our gauge. Essentially test divergence of
`(1 + log(r²/ℓ²)) y/r²`, with a periodic radius based on cosines.
-/

namespace Hardy
open scoped StableAttractors.PD

open Real MeasureTheory
variable (d : Deck)

/-- Coordinates relative to the center of concentration. -/
def Y (i : Fin 2) (x : X 4) := x i.succ.succ - d.mid i

/-- Periodic analogue of ℓ² + |Y|². -/
def q (x : X 4) := d.ℓ ^ 2 + (2*(1-cos (Y d 0 x)) + 2*(1-cos (Y d 1 x)))

def L (x : X 4) := 1 + log (q d x) - log (d.ℓ^2)
def A := 1 + log 9 - log (d.ℓ^2)

/-- Vector field used in the divergence test. -/
def F (i : Fin 2) (x : X 4) := sin (Y d i x) * L d x / q d x

/-- Periodic Hardy weight. -/
def W (x : X 4) := (√(q d x))⁻¹

lemma sinSq (x : X 4) : sin (Y d 0 x)^2 + sin (Y d 1 x)^2 ≤ q d x := by
  unfold q
  price! [sin_sq_add_cos_sq (Y d 0 x), sin_sq_add_cos_sq (Y d 1 x),
    sq_nonneg (1 - cos (Y d 0 x)), sq_nonneg (1 - cos (Y d 1 x))]

lemma cY (x) (i) : CAt 1 (Y d i) x := by unfold Y; est

lemma cq (x : X 4) : CAt 1 (q d) x := by unfold q Y; est

lemma dq (x : X 4) (i : Fin 2) : pd i.succ.succ (q d) x = 2*sin (Y d i x) := by
  unfold q Y
  pdiff
  fin_cases i <;> simp [X]

variable {d} (h : 0 < d.ℓ ∧ d.ℓ ≤ 1) (x : X 4)
include h

lemma range : d.ℓ^2 ≤ q d x ∧ q d x ≤ 9 := by
  dsimp only [q]
  price! [abs_cos_le_one (Y d 0 x), abs_cos_le_one (Y d 1 x)]

lemma pos : 0 < q d x := by price! [range h x]

lemma levels : 1 ≤ L d x ∧ L d x ≤ A d := by
  unfold L A
  price! [Real.log_le_log (by price) (range h x).1, Real.log_le_log (pos h x) (range h x).2]

lemma bound (i : Fin 2) : |F d i x| ≤ W d x * A d := by
  have : sin (Y d i x)^2 ≤ q d x := by
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> price! [sinSq d x]
  unfold F W
  price! +logs [levels h x, pos h x]

lemma smooth (i) : CAt 1 (F d i) x := by
  unfold F L
  est [cq d x, cY d x i] <;> exact (pos h x).ne'

lemma derivative (i : Fin 2) : pd i.succ.succ (F d i) x =
    (cos (Y d i x) * L d x - 2 * (sin (Y d i x)^2) * (L d x - 1) / q d x) / q d x := by
  have hq := cq d x
  have hY := cY d x i
  have hn := (pos h x).ne'
  have hm : pd i.succ.succ (Y d i) x = 1 := by unfold Y; pdiff; simp [X]
  unfold F L
  pdiff
  · rw [dq, hm]
    field_simp
    ring
  all_goals exact hn

abbrev Y₀ := (0 : Fin 2).succ.succ
abbrev Y₁ := (1 : Fin 2).succ.succ

lemma divergence : 2 * W d x ^ 2 ≤
    pd Y₀ (F d 0) x + pd Y₁ (F d 1) x + A d := by
  rw [derivative h, derivative h, W, inv_pow, Real.sq_sqrt (pos h x).le]
  have hc : 2 - q d x ≤ cos (Y d 0 x) + cos (Y d 1 x) := by
    unfold q; price! [cos_le_one (Y d 0 x), cos_le_one (Y d 1 x)]
  have hp := pos h x
  have hl : 0 ≤ L d x - 1 := sub_nonneg.mpr (levels h x).1
  have : 0 ≤ L d x := le_trans zero_le_one (levels h x).1
  -- The cosine lower bound absorbs the main L-term from differentiating q⁻¹
  -- up to an O(A) remainder; positivity comes from differentiating the log.
  field_simp
  linear_combination L d x * q d x * hc + 2 * (L d x - 1) * sinSq d x
    + q d x ^ 2 * (levels h x).2

def flux (d : Deck) (f : Signal) (i : Fin 2) (x : X 4) :=
  F d i x * ‖f x‖ ^ 2

variable {f : X 4 → ℂ} (hf : ∀ y, CAt 1 f y)
include hf

lemma flux_c (i) : CAt 1 (flux d f i) x :=
  (smooth h x i).mul ((hf x).norm_sq ℝ)

lemma test (i) :
    pd i.succ.succ (F d i) x * ‖f x‖ ^ 2 ≤
    pd i.succ.succ (flux d f i) x +
      W d x ^ 2 * ‖f x‖ ^ 2 / 2 + 2 * A d ^ 2 * ‖pd i.succ.succ f x‖ ^ 2 := by
  -- Bound the cross term from differentiating |f|² by Young's inequality.
  have der (j) : pd j (fun z => ‖f z‖ ^ 2) x = 2 * inner ℝ (f x) (pd j f x) := by
    unfold pd
    rw [(hf x).diff1.hasFDerivAt.norm_sq.fderiv]
    rw [two_smul, two_mul]; rfl
  unfold flux
  rw [pd_mul _ (smooth h x i).diff1 ((hf x).diff1.norm_sq ℝ), der]
  have he := calc
    |F d i x * inner ℝ (f x) (pd i.succ.succ f x)| =
      |F d i x| * |inner ℝ (f x) (pd i.succ.succ f x)| := abs_mul ..
    _ ≤ _ := mul_le_mul (bound h x i) (abs_real_inner_le_norm _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (bound h x i))
  price! only [he, sq_nonneg (W d x * ‖f x‖ - 2 * A d * ‖pd i.succ.succ f x‖)]

lemma integral (pf : Per f) (i : Fin 2) :
    (∫ y, pd i.succ.succ (flux d f i) y ∂μ 4) = 0 := by
  refine Per.integral_pd ?_ (contDiff_iff_contDiffAt.mpr fun y => flux_c h y hf i) _
  intro y k
  have key (j) : Y d j (y + step k) = Y d j y + (k j.succ.succ : ℝ) * (2 * π) := by
    simp only [Y, step, lat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    price
  simp only [flux, F, L, q, key, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, pf y k]

omit hf in
/-- Continuity of periodic weight. -/
lemma continuousW : Continuous (W d) :=
  (continuous_iff_continuousAt.mpr fun x => (cq d x).continuousAt).sqrt.inv₀
    (fun x => (sqrt_pos_of_pos (pos h x)).ne')

lemma point :
    ‖W d x • f x‖ ^ 2 ≤ pd Y₀ (flux d f 0) x + pd Y₁ (flux d f 1) x +
      (A d * ‖f x‖ ^ 2 + 2 * A d ^ 2 * (‖pd Y₀ f x‖ ^ 2 + ‖pd Y₁ f x‖ ^ 2)) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  price! only [test h x hf 0, test h x hf 1,
    mul_le_mul_of_nonneg_right (divergence h x) (sq_nonneg ‖f x‖)]

/-- Testing the divergence inequality against |f|². -/
lemma estimate (pf : Per f) :
    n2t (fun x => W d x • f x) ^ 2 ≤
      A d * n2t f ^ 2 + 2 * A d ^ 2 * (n2t (pd Y₀ f) ^ 2 + n2t (pd Y₁ f) ^ 2) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have df (j) : Continuous (pd j f) :=
    continuous_iff_continuousAt.mpr fun x => ((hf x).pd (l := 0) j (by simp)).continuousAt
  have cw := continuousW h
  have dg (i) (j) : Continuous (pd j (flux d f i)) := continuous_iff_continuousAt.mpr
    fun x => ((flux_c h x hf i).pd (l := 0) j (by simp)).continuousAt
  simp only [n2t, norm2_sq]
  refine (integral_mono ?_ ?_ (fun x => point h x hf)).trans ?main
  case' main =>
    rw [integral_add, integral_add, integral h hf pf, integral h hf pf, zero_add, zero_add,
      integral_add, integral_const_mul, integral_const_mul, integral_add]
  all_goals apply integrable_μ; fun_prop

omit hf in
lemma weight : |Opt.weight d x| ≤ 5 * W d x := by
  have row (i) : 2 * (1 - cos (Y d i x)) ≤ d.radius x ^ 2 := by
    have a : |Y d i x| ≤ d.radius x := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (X.tail (X.tail x) - d.mid) i
    price! [one_sub_sq_div_two_le_cos (x := Y d i x)]
  have hr : 0 ≤ d.radius x := norm_nonneg _
  have hq := pos h x
  have hnear : √(q d x) ≤ 2 * (d.ℓ + d.radius x) := by
    rw [Real.sqrt_le_iff]; unfold q; price! [row 0, row 1]
  have hfar : √(q d x) ≤ 3 := by price! [range h x]
  have hp := h.1
  unfold Opt.weight W
  rw [abs_of_nonneg (by positivity), show (5 : ℝ) = 3 + 2 by norm_num, add_mul]
  apply add_le_add
  · field_simp; exact hfar
  · field_simp; price! [mul_le_mul_of_nonneg_left hnear hp.le]

end Hardy

variable {W : ℋ Window} (s : Scene W)

include s in
lemma waist_small : Ev (0 < W.deck.ℓ ∧ W.deck.ℓ ≤ 1) :=
  Ev.and_iff.mpr ⟨s.pos_ℓ, by dominance only [s.waist, s.hpos]⟩

lemma A_bd : s.K.Bd 0 (Hardy.A W.deck) :=
  (s.K.const_bd _).sub (s.waist.pow 2).log

variable {s} {f g : ℋ Signal} {a b : ℝ}

lemma l2_dom {K : Scale} (hf : K.L2T a f) (cf : Ev (Continuous f))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ cube 4) → K.g.Dom (g x) (K.val ^ b * ‖f x‖)) :
    K.L2T (b+a) g := by
  obtain ⟨c, hc, hb⟩ := Gauge.Dom.uniform (x := g) (a := fun x => K.val ^ b * ‖f x‖) h
  have hh := (((Scale.Bd.zero_iff.mpr hc).mul (K.pow_mag b).bd).mul hf.bd).mono
    (show 0+b+a ≤ b+a by price)
  refine hh.mono_left ?_
  evt [hb, cf]
  have hk := Real.rpow_nonneg K.pos.le b
  rw [Real.norm_of_nonneg (show 0 ≤ n2t g from norm2_nonneg _ _)]
  refine le_trans ?_ (le_abs_self _)
  refine norm2_le_mul_ae (by price [hb.1]) (memLp_μ cf _) ((ae_cube 4).mono fun x hx => ?_)
  rw [mul_assoc]
  simpa only [abs_of_nonneg (mul_nonneg hk (norm_nonneg _))] using hb.2 x hx

/-- The singular-coefficient estimate. Hardy losses are subpower. -/
lemma waist_mul (hf : s.K.RegT f) (hf₀ : s.K.L2T a f)
    (hf₁ : ∀ i : Fin 2, s.K.L2T a (pd i.succ.succ f))
    (hg : s.Waist b g) :
    s.K.L2T (b + a) (g * f) := by
  have he : Ev (∀ x, CAt 1 f x) := Ev.forall_iff.mpr fun x => hf.uc x 1 le_top
  have hl : s.K.L2T a (fun x => Hardy.W W.deck x • f x) := by
    refine Scale.l2_le_sq (r := Hardy.A W.deck * n2t f ^ 2 + 2 * Hardy.A W.deck ^ 2 *
      (n2t (pd Hardy.Y₀ f)^2 + n2t (pd Hardy.Y₁ f)^2)) ?_ ?_
    · est_core [s.A_bd, hf₀.bd, fun i => (hf₁ i).bd]
      price
    · evt [s.waist_small, he, hf.per] with hp he hf'
      exact Hardy.estimate hp he hf'
  apply l2_dom hl
  · evt [hf.contDiff 1, s.waist_small] with h hp
    exact (Hardy.continuousW hp).smul h.continuous
  · intro x hx
    change s.K.g.Dom (g x * f x) _
    have hz := s.waist_small.mono fun hp => Hardy.weight hp x
    dominance only [hz, hg.bound x hx]

/-! ## L² accounting and transverse budgets -/

@[expose] public section
variable (s)

/-- Band and L². -/
structure Cost (a : ℝ) (f : ℋ Signal) : Prop where
  band : s.strip.Band f
  l2 : s.K.L2T a f

abbrev Yop (i : Fin 2) := Dop i.succ.succ

/-- Including one Y derivative. -/
structure Stock (a : ℝ) (f : ℋ Signal) : Prop where
  val : s.Cost a f
  y (i) : s.Cost (a + s.m) (Yop i f)

/-- Including two Y derivatives. -/
structure Budget (a : ℝ) (f : ℋ Signal) : Prop extends s.Stock a f where
  yy (i j) : s.Cost (a + 2*s.m) (Yop i (Yop j f))

variable {s}

namespace Cost

lemma reg (hf : s.Cost a f) : s.K.RegT f := hf.band.reg

lemma pay (hf : s.Cost a f) (hab : a ≤ b) : s.Cost b f :=
  ⟨hf.band, hf.l2.mono hab⟩

lemma congr (hf : s.Cost a f) (he : Ev (f = g)) : s.Cost a g :=
  ⟨hf.band.congr he, hf.l2.congr he⟩

lemma zero : s.Cost a 0 := by
  refine ⟨.zero, ?_⟩
  unfold Scale.L2T n2t
  simp only [norm2_zero]
  exact .zero

lemma add (hf : s.Cost a f) (hg : s.Cost a g) : s.Cost a (f+g) :=
  ⟨hf.band.add hg.band, hf.l2.add hg.l2 hf.reg hg.reg⟩

lemma sub (hf : s.Cost a f) (hg : s.Cost a g) : s.Cost a (f-g) :=
  ⟨hf.band.sub hg.band, hf.l2.sub hg.l2 hf.reg hg.reg⟩

lemma neg (hf : s.Cost a f) : s.Cost a (-f) :=
  ⟨hf.band.neg, hf.l2.neg⟩

lemma tri {k : ℋ Signal} (h : s.Cost a (f-g)) (h' : s.Cost a (g-k)) :
    s.Cost a (f-k) :=
  (h.add h').congr (Ev.all (sub_add_sub_cancel ..))

lemma symm (h : s.Cost a (f-g)) : s.Cost a (g-f) :=
  h.neg.congr (Ev.all (neg_sub ..))

lemma sum {ι : Type*} [Fintype ι] {q : ℋ (ι → Signal)}
    (hf : ∀ i, s.Cost a (q i)) : s.Cost a (∑ i, q i) :=
  ⟨.sum fun i => (hf i).band, .sum (fun i => (hf i).l2) fun i => (hf i).reg⟩

lemma smul (hf : s.Cost a f) {z : ℋ ℂ} (hz : s.K.Bd b z) : s.Cost (b+a) (z • f) :=
  ⟨hf.band.smul hz.modt, hf.l2.smul hz⟩

lemma half (hf : s.Cost a f) : s.Cost a ((1/2 : ℂ) • f) :=
  (hf.smul (s.K.const_bd _)).pay (by price)

lemma by_mult (hf : s.Cost a f) (hm : s.strip.Mult g) (hs : s.K.SupT b g) :
    s.Cost (b+a) (g*f) :=
  ⟨hm.mul hf.band, hs.mul_l2 hf.l2 hf.reg⟩

lemma mul (hf : s.Cost a f) (hg : s.Field b g) : s.Cost (b+a) (g*f) :=
  hf.by_mult hg.toSoft.mult hg.sup

lemma times (hf : s.Cost a f) (hg : s.Field 0 g) : s.Cost a (g*f) :=
  (hf.mul hg).pay (by price)

lemma dop (hf : s.Cost a f) (i)
    (hi : ∀ k : ℋ (Z 4), s.K.Spec f k → s.K.Bd b (lat k i)) :
    s.Cost (a+b) (Dop i f) := by
  refine congr ?_ ((dop_eq hf.reg i).mono Eq.symm)
  exact ⟨hf.band.pd _, hf.l2.pd hf.reg i hi⟩

lemma t (hf : s.Cost a f) : s.Cost (a+s.m) (Dop 1 f) :=
  hf.dop 1 fun _ hk => (hf.band.on_spec hk).mag.bd

/-- General Y derivative costs `q` (as opposed to `m` in `Stock`). -/
lemma y (hf : s.Cost a f) (i) : s.Cost (a+s.strip.q) (Yop i f) :=
  hf.dop _ fun _ hk => (hf.band.on_spec hk).y i

lemma u (hf : s.Cost a f) : s.Cost (a+s.strip.w) (Dop 0 f) :=
  hf.dop 0 fun _ hk => (hf.band.on_spec hk).u

end Cost

section
variable {K : Scale}

lemma dop_dop (hf : K.RegT f) (i j) :
    Ev (Dop i (Dop j f) = pd i (pd j f)) := by
  evt [dop_eq hf j, dop_eq (hf.pd j) i] with e h; rw [e, h]

lemma dop_comm (hf : K.RegT f) (i j) :
    Ev (Dop i (Dop j f) = Dop j (Dop i f)) := by
  evt [hf.contDiff 2, dop_dop hf i j, dop_dop hf j i] with hc a b
  rw [a, b]
  exact funext fun _ => pd_comm _ _ hc.contDiffAt

lemma dop_mul (hf : K.RegT f) (hg : K.RegT g) (i) :
    Ev (Dop i (f*g) = pd i f * g + f * Dop i g) := by
  evt [dop_eq (hf.mul hg) i, dop_eq hg i, pd_product hf hg i] with a b c
  rw [a, b, c]

end

namespace Stock

lemma congr (hf : s.Stock a f) (he : Ev (f = g)) : s.Stock a g :=
  ⟨hf.val.congr he, fun i => (hf.y i).congr (he.mono fun h => by rw [h])⟩

lemma pay (hf : s.Stock a f) (hab : a ≤ b) : s.Stock b f :=
  ⟨hf.val.pay hab, fun i => (hf.y i).pay (by price)⟩

lemma zero : s.Stock a 0 :=
  ⟨.zero, fun _ => Cost.zero.congr (Ev.all (map_zero _).symm)⟩

lemma add (hf : s.Stock a f) (hg : s.Stock a g) : s.Stock a (f+g) :=
  ⟨hf.val.add hg.val, fun i => ((hf.y i).add (hg.y i)).congr (Ev.all (map_add _ _ _).symm)⟩

lemma neg (hf : s.Stock a f) : s.Stock a (-f) :=
  ⟨hf.val.neg, fun i => (hf.y i).neg.congr (Ev.all (map_neg _ _).symm)⟩

lemma sub (hf : s.Stock a f) (hg : s.Stock a g) : s.Stock a (f-g) :=
  (hf.add hg.neg).congr (Ev.all (sub_eq_add_neg _ _).symm)

lemma sum {ι : Type*} [Fintype ι] {q : ℋ (ι → Signal)}
    (hf : ∀ i, s.Stock a (q i)) : s.Stock a (∑ i, q i) :=
  ⟨.sum fun i => (hf i).val, fun j =>
    (Cost.sum fun i => (hf i).y j).congr (Ev.all (map_sum _ _ _).symm)⟩

lemma smul (hf : s.Stock a f) {z : ℋ ℂ} (hz : s.K.Bd b z) : s.Stock (b+a) (z • f) :=
  ⟨hf.val.smul hz, fun i =>
    (((hf.y i).smul hz).pay (by price)).congr (Ev.all (map_smul _ _ _).symm)⟩

lemma t (hf : s.Stock a f) : s.Stock (a+s.m) (Dop 1 f) :=
  ⟨hf.val.t, fun i => (hf.y i).t.congr (dop_comm hf.val.reg _ _)⟩

/-- Product rule estimate for `g * f`. In particular, if we can't pay
a Y derivative on f at usual cost `m`, we allow excess cost offset by
the smallness of g. -/
lemma prod {a' c : ℝ}
    (hf : s.Cost a f) (df : ∀ i, s.Cost a' (Yop i f)) (hg : s.Field b g)
    (dg : ∀ i : Fin 2, s.K.SupT c (pd i.succ.succ g))
    (hb : b ≤ 0) (h' : b + a' ≤ a + s.m) (hc : c ≤ s.m) : s.Stock a (g*f) := by
  refine ⟨(hf.mul hg).pay (by price), fun i =>
    Cost.congr ?_ ((dop_mul hg.reg hf.reg _).mono Eq.symm)⟩
  exact ((hf.by_mult (hg.toSoft.mult.pd _) (dg i)).pay (by price)).add (((df i).mul hg).pay h')

lemma mul {c} (hf : s.Stock a f) (hg : s.Field 0 g)
    (dg : ∀ i : Fin 2, s.K.SupT c (pd i.succ.succ g))
    (hc : c ≤ s.m) : s.Stock a (g*f) :=
  prod hf.val hf.y hg dg le_rfl (by price) hc

end Stock

namespace Budget

lemma ystock (hf : s.Budget a f) (i) : s.Stock (a+s.m) (Yop i f) :=
  ⟨hf.y i, fun j => (hf.yy j i).pay (by price)⟩

lemma of_cost (hf : s.Cost a f) : s.Budget (a + 2*s.c) f :=
  ⟨⟨hf.pay (by wp s), fun i => (hf.y i).pay (by wp s)⟩,
    fun i j => ((hf.y j).y i).pay (by wp s)⟩

end Budget

/-! ## Transport cost and inversion -/

abbrev Wind := Fin 2 → X 4 → ℝ

/-- Transverse transport. -/
def blow (β : Wind) : Signal →ₗ[ℂ] Signal :=
  Lin.lm (f := fun f => ∑ i, cx (β i) * Yop i f)
    (.sum_fn _ fun _ => (Lin.mul_const_left _).comp (Dop_lin _))

lemma blow_apply (β : Wind) (f : Signal) :
    blow β f = ∑ i, cx (β i) * Yop i f := rfl

/-- Longitudinal transport `D`. -/
def ride (β : Wind) : Signal →ₗ[ℂ] Signal :=
  Dop 1 + blow β

lemma ride_apply (β : Wind) (f : Signal) :
    ride β f = Dop 1 f + blow β f := rfl

end

lemma transport_eq {K : Scale} (hf : K.RegT f) (β : ℋ Wind) :
    Ev (transport β f = ride β f) := by
  have h : Ev (∀ j, Dop j f = pd j f) := Ev.forall_finite.mpr (dop_eq hf)
  evt [h] with h
  simp only [transport, ride_apply, blow_apply, Yop, h]

variable {β : ℋ Wind}

abbrev Breeze (s : Scene W) (β : ℋ Wind) :=
  Gal.Drift s.strip (s.h - s.σ) β

lemma Cost.inv (hf : s.Cost a f) (h : s.Breeze β) :
    s.Cost (a-s.m) (W.gal.inv β f) :=
  ⟨s.fits.inv_band h hf.band, s.fits.inv_l2 h hf.band hf.l2⟩

public lemma bd_iτ (s : Scene W) : s.K.Bd (-s.m) ((Complex.I * W.τ)⁻¹) :=
  s.carrier.lo.inv.mono_left (by evt []; simp)

variable {S : ℋ (Supply W)} (v : s.Synced S)
include v

/-- Longitudinal transport estimate with one Y derivative.
When differentiating `β * ∂Y f`, the case of two Y derivatives on f
uses β small to pay any excess cost of the second derivative. -/
lemma Stock.transport (hf : s.Stock a f) :
    s.Stock (a+s.m) (transport S.P.β f) := by
  refine congr ?_ ((transport_eq hf.val.reg S.P.β).mono Eq.symm)
  simp only [ride_apply, blow_apply]
  refine hf.t.add <| .sum fun i => ?_
  have hp := (v.β i).full
  exact Stock.prod (hf.y i) (hf.y i).y
    ⟨hp.toSoft, v.drift.sup i⟩ hp.dy (by wp s) (by wp s) (by wp s)

namespace Synced

lemma d_stock {z} (hz : z.In .d) (hf : s.Stock a f) :
    s.Stock a (S.M.ops.mul z f) :=
  hf.mul (v.d hz) (v.dd hz) (by wp s)

variable {n : ℕ}

lemma pot (M : DMat n) :
    Gal.Potential s.strip (S.M.potential M) :=
  ⟨fun i j => (v.d (M.good i j)).toSoft.mult, fun i j => (v.d (M.good i j)).sup⟩

variable {u : ℋ (Fin n → Signal)}

lemma sol (M : DMat n) (hu : ∀ i, s.Cost a (u i)) (i) :
    s.Cost (a-s.m) (S.M.ops.sol M u i) :=
  ⟨s.fits.sol_band v.drift (v.pot M) (fun j => (hu j).band) i,
    s.fits.sol_l2 v.drift (v.pot M) (fun j => (hu j).band) (fun j => (hu j).l2) i⟩

lemma integral (hf : s.Cost a f) :
    s.Cost (a-s.m) (S.M.ops.int f) :=
  v.sol 0 (fun _ => hf) (0 : Fin 1)

lemma op (M : DMat n) (hu : ∀ i, s.Stock a (u i)) (i) :
    s.Stock (a+s.m) (Gal.op S.P.β (S.M.potential M) u i) := by
  unfold Gal.op
  exact ((hu i).transport v).sub <| .sum fun j =>
    (v.d_stock (M.good i j) (hu j)).pay (by wp s)

/-- The transport inverse gains one power of the carrier in L² even
with one screen derivative. Apply `op` to show the corresponding condition
is invariant along the (auxiliary) Neumann iteration; take the limit by
paying a crude cost on the remainder. -/
lemma sol_stock (M : DMat n) (hu : ∀ i, s.Stock a (u i)) (i) :
    s.Stock (a-s.m) (S.M.ops.sol M u i) := by
  obtain ⟨z, _, hz, hd⟩ := s.fits.sol_closure v.drift (v.pot M) (fun j => (hu j).val.band)
    (s.Stock (a-s.m)) .zero (fun y _ hy j =>
      (hy j).add <| (((hu j).sub <| (v.op M hy j).pay (by price)).smul s.bd_iτ).pay (by price))
    (a-s.m-2*s.c) i
  have c := v.sol M (fun j => (hu j).val) i
  have err := (Budget.of_cost ⟨c.band.sub hz.val.band, hd.l2⟩).toStock
  exact ((err.pay (by price)).add hz).congr (Ev.all (sub_add_cancel ..))

end Synced

omit v

/-!
## Tagged lower layers

Costs for evaluating circuits in diagonal lower terms.
Variables in `Budget` at exponent a. Spend up to two derivatives on
the variables, only as allowed by circuit syntax (`Fits`).
At layer 0 we maintain control of one screen derivative;
only on such expressions do we allow multiplication by singular
coefficients. Layers "mild" and "tail" cost one power of the carrier;
one final integration removes this.
-/

lemma E_eq (M : Medium) (i) (f : Signal) : M.ops.E i f = blow (M.e i) f := by
  simp only [Medium.E, screen.eq_succ, blow_apply, Yop]

def level (s : Scene W) (a : ℝ) : Layer → ℝ
  | .w0 | .i1 => a
  | .w1 | .mild | .tail | .i2 => a+s.m
  | .w2 => a+2*s.m

def Paid (s : Scene W) (a : ℝ) (l : Layer) (f : ℋ Signal) :=
  s.Cost (level s a l) f ∧ (l = .w0 → s.Stock a f)

/-- The singular-multiplier bound on fields with Y-derivative control. -/
lemma Stock.waist (hf : s.Stock a f) (hg : s.Waist b g) :
    s.Cost (b + (a+s.m)) (g*f) := by
  refine ⟨hg.mult.mul hf.val.band,
    waist_mul hf.val.reg (hf.val.l2.mono (by wp s)) (fun i => ?_) hg⟩
  exact (hf.y i).l2.congr (dop_eq hf.val.reg _)

namespace Synced
include v

lemma mul {k l l'} (r : Layer.Mul k l l') {z} (hz : z.In k) (hf : Paid s a l f) :
    Paid s a l' (S.M.ops.mul z f) := by
  rcases hf with ⟨hf, hf'⟩
  constructor
  · cases r <;> dsimp only [level] at *
    case d0 | d1 | d2 | tail2 => exact hf.times (v.d hz)
    case B0 | B1 | tail1 => exact (hf.mul (v.tagged_B hz)).pay (by wp s)
    case mild1 => exact hf.times (v.tagged_b hz)
    case S0 => exact ((hf' rfl).waist (v.heavy hz)).pay (by wp s)
    case mild0 => exact ((hf' rfl).waist (v.mild hz)).pay (by wp s)
  · rintro rfl
    cases r
    exact v.d_stock hz (hf' rfl)

lemma paid_sol {n l l'} (r : Layer.Sol l l') (M : DMat n) {u : ℋ (Fin n → Signal)}
    (hu : ∀ i, Paid s a l (u i)) (i) : Paid s a l' (S.M.ops.sol M u i) := by
  refine ⟨(v.sol M (fun j => (hu j).1) i).pay ?_, ?_⟩
  · cases r <;> simp only [level] <;> wp s
  · rintro rfl
    cases r
    exact (v.sol_stock M (fun j => (hu j).2 rfl) i).pay (by wp s)

lemma scr (hf : s.Stock a f) (i) : s.Cost (a+s.m) (S.M.ops.E i f) := by
  simp only [E_eq, blow_apply]
  exact .sum fun j => (hf.y j).times (v.e i j).toField

lemma scr_stock (hf : s.Budget a f) (i) : s.Stock (a+s.m) (S.M.ops.E i f) := by
  simp only [E_eq, blow_apply]
  exact .sum fun j => (hf.ystock j).mul (v.e i j).toField (v.e i j).dy (by wp s)

lemma paid {ι : Type} {u : ℋ (ι → Signal)} (hu : ∀ i, s.Budget a (u i))
    {l x} (hx : Fits l x) : Paid s a l (S.M.ops.eval u x) := by
  induction hx with
  | var i =>
    simp only [Ops.eval_var]
    exact ⟨(hu i).val, fun _ => (hu i).toStock⟩
  | screen b i =>
    simp only [Ops.E, Ops.eval_der, Ops.eval_var]
    exact ⟨v.scr (hu i).toStock b, nofun⟩
  | screen2 b c i =>
    simp only [Ops.E, Ops.eval_der, Ops.eval_var]
    exact ⟨(v.scr (v.scr_stock (hu i) c) b).pay (by simp only [level]; price), nofun⟩
  | zero =>
    simp only [Ops.eval_zero]
    exact ⟨.zero, fun _ => .zero⟩
  | add _ _ x y =>
    simp only [Ops.eval_add]
    exact ⟨x.1.add y.1, fun h => (x.2 h).add (y.2 h)⟩
  | neg _ x =>
    simp only [Ops.eval_neg]
    exact ⟨x.1.neg, fun h => (x.2 h).neg⟩
  | mul r hc _ x =>
    simp only [Ops.eval_mul]
    exact v.mul r hc x
  | sol r A _ i x =>
    simp only [Ops.eval_sol]
    exact v.paid_sol r A x i

/-- Diagonal lower layer estimate: no power loss on budgeted input. -/
lemma lower {n} (B : Block n) {u : ℋ (Fin n → Signal)} (hu : ∀ i, s.Budget a (u i)) (i) :
    s.Cost a (B.lower S.M.ops u i) := by
  unfold Block.lower CMat.mv
  apply Cost.add
  · exact .sum fun j => (hu j).val.times (v.tagged_b (B.direct.good i j))
  · have h₁ : s.Cost (a+s.m) _ := (v.paid hu (B.fits_mild i)).1
    have h₂ : s.Cost (a+s.m) _ := (v.paid hu (B.fits_tail i)).1
    exact (v.integral (h₁.add h₂)).pay (by price)

end Synced
omit v

/-! ## Generators

Every generator has the form `seat P f T Z`, where

* P: principal coefficients used,
* T stands in for the longitudinal derivative of f,
* Z stands in for the D-integral of the Hessian contraction.
-/

@[expose] public section

/-- Principal cut Laplacian. -/
def hess (P : Principal) (f : Signal) :=
  ∑ i, ∑ j, cx (P.γ i j) * Yop i (Yop j f)

/-- General form: transport plus a lapse-scaled RHS. Here `T` stands
for D applied to f. -/
def seat (P : Principal) (f T Z : Signal) :=
  -blow P.c f - cx P.v * T + (1/2 : ℂ) • (cx P.b * Z)

/-- The generator used in the reference evolution. -/
def stream (w : Window) (P : Principal) (f : Signal) :=
  seat P f (ride P.β f) (w.gal.inv P.β (hess P f))

def carrierInv (w : Window) := (Complex.I * w.τ)⁻¹

/-- The simple differential generator used in packets. -/
def swift (w : Window) (P : Principal) (f : Signal) :=
  seat P f (Dop 1 f) (carrierInv w • hess P f)

/-- Full diagonal generator on a block. -/
def side {w : Window} (S : Supply w) {n} (B : Block n)
    (u : Fin n → Signal) (i : Fin n) :=
  seat S.P (u i) (ride S.P.β (u i)) (B.rhs S.M.ops u i)

section

lemma lm_lin {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℂ X] [Module ℂ Y]
    (L : X →ₗ[ℂ] Y) : Lin ℂ L := by
  intro a b x y
  simp only [map_add, map_smul]

lemma scalar_lin (a : ℂ) : Lin ℂ (fun f : Signal => a • f) :=
  lm_lin (a • LinearMap.id : Signal →ₗ[ℂ] Signal)

variable (w : Window) (P : Principal)

lemma hess_lin : Lin ℂ (hess P) :=
  .sum_fn _ fun _ => .sum_fn _ fun _ =>
    (Lin.mul_const_left _).comp ((Dop_lin _).comp (Dop_lin _))

lemma seat_lin {X : Type} [AddCommGroup X] [Module ℂ X]
    {f T Z : X → Signal} (lf : Lin ℂ f) (lT : Lin ℂ T) (lZ : Lin ℂ Z) :
    Lin ℂ (fun x => seat P (f x) (T x) (Z x)) :=
  (((lm_lin _).comp lf).neg_fn.sub_fn ((Lin.mul_const_left _).comp lT)).add_fn
    ((scalar_lin _).comp ((Lin.mul_const_left _).comp lZ))

lemma stream_lin : Lin ℂ (stream w P) :=
  seat_lin P .id (lm_lin _) ((lm_lin _).comp (hess_lin P))

lemma swift_lin : Lin ℂ (swift w P) :=
  seat_lin P .id (lm_lin _) ((scalar_lin _).comp (hess_lin P))

lemma side_lin {w : Window} (S : Supply w) {n} (B : Block n) : Lin ℂ (side S B) :=
  .pi fun i =>
    seat_lin _ (.app .id i) ((lm_lin _).comp (.app .id i)) ((S.M.linear.rhs B).app i)

end

/-- On regular fields, recovers exactly the generator used for
`Evolved` (whose definition uses calculus derivatives). -/
lemma stream_eq (P : ℋ Principal) (hf : s.K.RegT f) :
    Ev (P.gen W f = stream W P f) := by
  have d : Ev (∀ i, Dop i f = pd i f) := Ev.forall_finite.mpr (dop_eq hf)
  have dd : Ev (∀ i j, Dop i (Dop j f) = pd i (pd j f)) :=
    Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr (dop_dop hf i)
  evt [transport_eq hf P.β, d, dd] with t d dd
  have h : hess P f = P.lap f := by simp only [hess, Yop, dd, Principal.lap]
  simp only [stream, h, seat, blow_apply, Yop, d, Principal.gen, t]

end

variable {P : ℋ Principal}

/-! ### Preservation of laws -/

variable {J : s.Stamp}

namespace Law

lemma sum {ι : Type*} [Fintype ι] {F : ℋ (ι → Signal)}
    (h : ∀ i, Law J (F i)) : Law J (∑ i, F i) :=
  Law.finsetSum Finset.univ h

lemma blow (hf : Law J f) (hβ : ∀ i, Pass J (cx (β i))) :
    Law J (blow β f) := by
  simp only [blow_apply]
  exact .sum fun i => (hβ i).mul (hf.dop _)

lemma ride (hf : Law J f) (hβ : ∀ i, Pass J (cx (β i))) :
    Law J (ride β f) :=
  (hf.dop 1).add (hf.blow hβ)

/-- Stability through Gal inversion. We use this even to propagate a
simple law `burst` (radiative spectra), in estimating the reference Z-term. -/
lemma inv (hf : Law J f) (h : s.Breeze β) (hβ : ∀ i, Pass J (cx (β i))) :
    Law J (W.gal.inv β f) := by
  apply limit (s.fits.inv_band h hf.band).reg
  intro a
  obtain ⟨z, _, hz, hd⟩ := s.fits.inv_closure h hf.band (Law J) .zero (fun y _ hy =>
    hy.add <| (hf.sub ((hy.ride hβ).congr ((transport_eq hy.reg β).mono Eq.symm))).smul
      s.bd_iτ.modt) a
  exact ⟨z, hz, hd⟩

lemma hess (hf : Law J f) (hγ : ∀ i j, Pass J (cx (P.γ i j))) :
    Law J (hess P f) := by
  unfold Scene.hess
  exact .sum fun i => .sum fun j => (hγ i j).mul ((hf.dop _).dop _)

lemma half (hf : Law J f) : Law J ((1/2 : ℂ) • f) :=
  hf.smul (s.K.const_bd _).modt

end Law

namespace Firm
variable (hj : Firm J)
include hj v

public lemma stream (hf : Law J f) : Law J (stream W S.R f) := by
  have hβ i := hj.pass (v.β i).ref.toSoft
  have hq : Law J (hess S.R f) :=
    hf.hess fun i j => hj.pass (v.γ i j).ref.toSoft
  unfold Scene.stream seat
  apply Law.add
  · exact (hf.blow (fun i => hj.pass (v.c i).ref.toSoft)).neg.sub
      ((hj.pass v.v.ref.toSoft).mul (hf.ride hβ))
  · exact ((hj.pass v.b.ref.toSoft).mul (hq.inv v.drift_ref hβ)).half

lemma side {n} (B : Block n) {u : ℋ (Fin n → Signal)}
    (hu : ∀ i, Law J (u i)) (i) :
    Law J (side S B u i) := by
  unfold Scene.side seat
  apply Law.add
  · exact ((hu i).blow (fun i => hj.pass (v.c i).full.toSoft)).neg.sub
      ((hj.pass v.v.full.toSoft).mul ((hu i).ride fun i => hj.pass (v.β i).full.toSoft))
  · exact ((hj.pass v.b.full.toSoft).mul ((hj.closed v).rhs B hu i)).half

end Firm

/-! ## Comparing generators

We want the cost of replacing `side` with each of the two simpler
generators. We first prove estimates for each component, then assemble
a general comparison lemma for a given choice of P, T, Z. In
particular we'll want T close to `ride` applied to our input and
`ride` applied to Z close to a Hessian expression.

### Ingredients
-/

lemma cost_vanish (hf : s.strip.Band f) (h : s.K.VanishT f) : s.Cost a f :=
  ⟨hf, Scale.SupT.l2 (fun x => h x _)⟩

lemma inv_ride (hf : s.strip.Band f) (h : s.Breeze β) :
    s.Cost a (W.gal.inv β (ride β f) - f) := by
  have ht : s.strip.Band (transport β f) := h.transport_band hf
  exact (cost_vanish ((s.fits.inv_band h ht).sub hf) (s.fits.inv_transport h hf)).congr
    ((transport_eq hf.reg β).mono fun e => by rw [e])

lemma ride_inv (hf : s.strip.Band f) (h : s.Breeze β) :
    s.Cost a (ride β (W.gal.inv β f) - f) := by
  have hb := s.fits.inv_band h hf
  exact (cost_vanish ((h.transport_band hb).sub hf) (s.fits.transport_inv h hf)).congr
    ((transport_eq hb.reg β).mono fun e => by rw [e])

lemma inv_est (h : s.Breeze β)
    (hf : s.Cost a (f - ride β g)) (hg : s.strip.Band g) :
    s.Cost (a-s.m) (W.gal.inv β f - g) := by
  have z := hf.inv h
  simp only [map_sub] at z
  exact z.tri (inv_ride hg h)

lemma Stock.blow_cost (hf : s.Stock a f) (h : ∀ i, s.Field b (cx (β i))) :
    s.Cost (b+(a+s.m)) (blow β f) := by
  simp only [blow_apply]
  exact .sum fun i => (hf.y i).mul (h i)

lemma Stock.blow_err {α : ℋ Wind} (hf : s.Stock a f)
    (h : ∀ i, s.Field b (cx (α i) - cx (β i))) :
    s.Cost (b+(a+s.m)) (blow α f - blow β f) := by
  simp only [blow_apply, ← Finset.sum_sub_distrib, ← sub_mul]
  exact .sum fun i => (hf.y i).mul (h i)

lemma Budget.hess_cost (hf : s.Budget a f) (h : ∀ i j, s.Field 0 (cx (P.γ i j))) :
    s.Cost (a+2*s.m) (hess P f) := by
  unfold Scene.hess
  exact .sum fun i => .sum fun j => (hf.yy i j).times (h i j)

lemma Budget.hess_err {Q : ℋ Principal} (hf : s.Budget a f)
    (h : ∀ i j, s.Field b (cx (Q.γ i j) - cx (P.γ i j))) :
    s.Cost (b+(a+2*s.m)) (hess Q f - hess P f) := by
  simp only [hess, ← Finset.sum_sub_distrib, ← sub_mul]
  exact .sum fun i => .sum fun j => (hf.yy i j).mul (h i j)

lemma Stock.ride_err {α : ℋ Wind} (hf : s.Stock a f)
    (h : ∀ i, s.Field b (cx (α i) - cx (β i))) :
    s.Cost (b+(a+s.m)) (ride α f - ride β f) := by
  simp only [ride_apply, add_sub_add_left_eq_sub]
  exact hf.blow_err h

/-! ### Comparison lemma -/

lemma hess_eq {w : Window} (S : Supply w) (f : Signal) :
    hess S.P f = ∑ a, ∑ i, ∑ j, cx (S.M.e a i) * (cx (S.M.e a j) * Yop i (Yop j f)) := by
  have e (i j) : cx (S.P.γ i j) = ∑ a, cx (S.M.e a i) * cx (S.M.e a j) := by
    funext x
    simp only [cx, Supply.γ_screen, Finset.sum_apply, Pi.mul_apply]
    push_cast
    rfl
  simp only [hess, e, Finset.sum_mul, mul_assoc]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

namespace Synced
include v

/-- The axial screen Laplacian is `hess` plus a lower term: derivative
hits a screen coefficient with no power loss. -/
lemma lap (hf : s.Stock a f) : s.Cost (a+s.m) (S.M.ops.lap f - hess S.P f) := by
  simp only [hess_eq, Ops.lap, E_eq, blow_apply]
  -- Expand the inner Laplacian wind without swapping its summation
  -- index with that of the outer wind.
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_sub]
  refine .sum fun j => .sum fun i => .sum fun k => ?_
  have ek := v.e j k
  refine Cost.times ?_ (v.e j i).toField
  have c := (hf.y k).by_mult (ek.toSoft.mult.pd i.succ.succ) (ek.dy i)
  refine (c.pay (by price)).congr ?_
  evt [dop_mul ek.reg (hf.y k).reg i.succ.succ] with h
  unfold Yop
  rw [h, add_sub_cancel_right]

variable {r : ℝ} {n} (B : Block n) {u : ℋ (Fin n → Signal)} {T Z : ℋ Signal}

lemma rhs_err (hr : -s.m ≤ r)
    (hγ : ∀ i j, s.Field r (cx (S.P.γ i j) - cx (P.γ i j)))
    (hu : ∀ i, s.Budget a (u i)) (i) (zb : s.strip.Band Z)
    (ze : s.Cost (r+(a+2*s.m)) (hess P (u i) - ride S.P.β Z)) :
    s.Cost (r+(a+s.m)) (B.rhs S.M.ops u i - Z) := by
  have t : s.Cost (r+(a+2*s.m)) (S.M.ops.lap (u i) - ride S.P.β Z) :=
    ((v.lap (hu i).toStock).pay (by price)).tri (((hu i).hess_err hγ).tri ze)
  have t' := inv_est v.drift t zb
  refine ((t'.pay (by price)).add ((v.lower B hu i).pay (by price))).congr ?_
  evt [v.czero] with hz
  rw [Block.rhs, S.M.int _ hz, add_sub_right_comm]
  rfl

/-- General comparison. On input level `a` (with budget), generator
size level is `a+m`; here `r` bounds relative error costs.

* `hc hb hγ`: shift, lapse and screen quadratic form approximated;
* `te`: transport approximated;
* `tv`: v-coefficient approximated when multiplied by T;
* `ze`: Z solves approximately `ride Z = hess` (using actual transport
  but the model Hessian). -/
lemma compare (hr : -s.m ≤ r)
    (hc : ∀ i, s.Field r (cx (S.P.c i) - cx (P.c i)))
    (hb : s.Field r (cx S.P.b - cx P.b))
    (hγ : ∀ i j, s.Field r (cx (S.P.γ i j) - cx (P.γ i j)))
    (hu : ∀ i, s.Budget a (u i)) (i)
    (z : s.Cost (a+s.m) Z)
    (ze : s.Cost (r+(a+2*s.m)) (hess P (u i) - ride S.P.β Z))
    (te : s.Cost (r+(a+s.m)) (ride S.P.β (u i) - T))
    (tv : s.Cost (r+(a+s.m)) ((cx S.P.v - cx P.v) * T)) :
    s.Cost (r+(a+s.m)) (side S B u i - seat P (u i) T Z) := by
  have move := (hu i).toStock.blow_err hc
  have rhs := v.rhs_err B hr hγ hu i z.band ze
  have time := (te.times v.v.full.toField).add tv
  have lapse := (rhs.times v.b.full.toField).add (z.mul hb)
  refine ((move.neg.sub time).add lapse.half).congr ?_
  evt []
  simp only [side, seat, mul_sub, sub_mul, sub_add_sub_cancel, smul_sub]
  abel

end Synced
omit v

/-! ### Swift comparison

The packet generator has no drift transport and uses scalar division
in place of longitudinal integration. Relative gain comes in
particular from the narrow t-frequency band.
-/

lemma Trio.ph {y : ℝ} {r : ℋ Signal} (h : s.Trio y f g r) :
    s.Field (- (s.δ/100)) (g-f) :=
  ⟨(h.full.toField.sub h.host.toField).toSoft, h.close.mono (by wp s)⟩

lemma ride_center (hf : s.Cost a f) (h : s.Breeze β) :
    s.Cost (a+s.m-s.δ/100) (ride β f - (Complex.I * W.τ) • f) := by
  have hk : s.K.Bd s.m (Complex.I * W.τ) := s.carrier.bd.mono_left (by evt []; simp)
  simp only [ride_apply, blow_apply, add_sub_right_comm]
  apply Cost.add
  · refine ⟨hf.t.band.sub (hf.smul hk).band, ?_⟩
    refine ((hf.l2.pd_shift hf.reg 1 s.carrier.bd.modt
      (fun _ hk => (hf.band.on_spec hk).t)).mono (by wp s)).congr ?_
    evt [dop_eq hf.reg 1] with he; rw [he]
  · exact .sum fun i => ((hf.y i).by_mult (h.mult i) (h.sup i)).pay (by wp s)

lemma center_error (hf : s.Cost a f) (h : s.Breeze β) :
    s.Cost (a-s.δ/100) (f - ride β (carrierInv W • f)) := by
  refine (((ride_center hf h).smul s.bd_iτ).neg.pay (by price)).congr ?_
  have hτ : Ev (W.τ ≠ 0) := by dominance only [s.carrier]
  evt [hτ] with hτ'
  unfold carrierInv
  rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀, one_smul, neg_sub]
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hτ')

namespace Synced
include v

variable {n} (B : Block n) {u : ℋ (Fin n → Signal)}

/-- Comparison for elliptic responses (packet split). -/
public theorem swift_err (hu : ∀ i, s.Budget a (u i)) (i) :
    s.Cost (a + s.m - s.δ/100) (side S B u i - swift W S.H (u i)) := by
  have hf := hu i
  have hh : s.Cost (a+2*s.m) (hess S.H (u i)) :=
    hf.hess_cost (fun j k => (v.γ j k).host.toField)
  rw [show a + s.m - s.δ/100 = -(s.δ/100) + (a+s.m) by price]
  refine v.compare B (by wp s) (fun i => (v.c i).toTrio.ph) v.b.toTrio.ph
    (fun i j => (v.γ i j).toTrio.ph) hu i ((hh.smul s.bd_iτ).pay (by price))
    ((center_error hh v.drift).pay (by price)) ?_ (hf.val.t.mul v.v.toTrio.ph)
  simp only [ride_apply, add_sub_cancel_left]
  refine hf.toStock.blow_cost (fun i => ?_)
  exact ⟨(v.β i).full.toSoft, (v.drift.sup i).mono (by wp s)⟩

lemma swift_cost (hf : s.Budget a f) : s.Cost (a+s.m) (swift W S.H f) := by
  have hh : s.Cost (a+2*s.m) (hess S.H f) :=
    hf.hess_cost (fun j k => (v.γ j k).host.toField)
  unfold swift seat
  refine Cost.add (Cost.sub (Cost.neg ?_) (hf.val.t.times v.v.host.toField)) (Cost.half ?_)
  · exact (hf.toStock.blow_cost (fun i => (v.c i).host.toField)).pay (by price)
  · exact ((hh.smul s.bd_iτ).pay (by price)).times v.b.host.toField

lemma side_cost (hu : ∀ i, s.Budget a (u i)) (i) :
    s.Cost (a+s.m) (side S B u i) :=
  (((v.swift_err B hu i).pay (by wp s)).add (v.swift_cost (hu i))).congr
    (Ev.all (sub_add_cancel _ _))

end Synced
omit v

/-! ### Stream comparison

Compare on radiative responses. At level a, error has cost a:
insensitive to lower terms. The gain in the feedback loop comes
from the radiative evolution itself, which gains half the shutter
exponent in spacetime L². There is one special coefficient error
(v applied to the longitudinal derivative) which can require the
dispersion result, in the middle regime.
-/

lemma First.pr {r : ℋ Signal} (h : s.First f g r) :
    s.Field (-s.m) (g-r) :=
  ⟨(h.full.toField.sub h.ref.toField).toSoft, h.error.mono (by wp s)⟩

/-- Good input for stream comparison. -/
public structure Served (s : Scene W) (S : ℋ (Supply W)) (a : ℝ) (f : ℋ Signal) : Prop where
  budget : s.Budget a f
  rad : s.Radiative f
  time : s.Cost a ((cx S.P.v - cx S.R.v) * ride S.R.β f)

lemma Cost.space (hf : s.Cost a f) (rad : s.Radiative f) (i : Fin 3) :
    s.Cost (a+s.m) (Dop i.succ f) :=
  hf.dop _ fun k hk => (rad.space k hk).coord i

lemma Cost.stock (hf : s.Cost a f) (rad : s.Radiative f) : s.Stock a f :=
  ⟨hf, fun i => hf.space rad i.succ⟩

lemma Cost.budget (hf : s.Cost a f) (rad : s.Radiative f) : s.Budget a f :=
  ⟨hf.stock rad, fun i j => ((hf.space rad j.succ).space
    (burst_iff.mp ((burst_iff.mpr rad).dop _)) i.succ).pay (by price)⟩

lemma Evolved.cost {d} (e : s.Evolved d f P g)
    (hd : s.K.L2T a d) (hf : s.K.L2T a f) :
    s.Cost (a-s.δ/2) g :=
  ⟨e.rad.band, e.l2 a hd hf⟩

lemma Veer.pd {h p r : ℋ Signal} (t : s.Veer h p r)
    {d : ℋ (X 3 → ℂ)} (e : s.Evolved d f P g)
    (hd : s.K.L2T a d) (hf : s.K.L2T a f) (i : Fin 3) :
    s.Cost (a-s.δ/2) ((p-r) * Dop i.succ g) := by
  have c := e.cost hd hf
  have dc := c.space e.rad i
  have z := (t.full.toField.sub t.ref.toField).toSoft
  rcases t.error with he | ⟨low, high, loc⟩
  · exact (dc.mul ⟨z, he⟩).pay (by wp s)
  refine ⟨z.mult.mul dc.band, ?_⟩
  have sup : s.K.SupT (s.σ-s.h) (p-r) := by
    intro x
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using (t.close x).sub (t.rclose x)
  refine (((e.disperse low high a hd hf (-s.m-s.δ) (p-r) (sup.mono (by wp s)) loc).2 i).mono
    (by wp s)).congr ?_
  evt [dop_eq c.reg i.succ] with h
  rw [h]

namespace Synced
include v

/-- Radiative response, suitable for stream comparison with gain. -/
public lemma served {d} (e : s.Evolved d f S.R g)
    (hd : s.K.L2T a d) (hf : s.K.L2T a f) :
    s.Served S (a-s.δ/2) g := by
  refine ⟨(e.cost hd hf).budget e.rad, e.rad, ?_⟩
  simp only [ride_apply, blow_apply, mul_add, Finset.mul_sum]
  refine (v.v.pd e hd hf 0).add <| .sum fun i => ?_
  exact ((v.v.pd e hd hf i.succ).times (v.β i).ref.toField).congr (Ev.all (mul_left_comm ..))

/-- Comparison on radiative responses. -/
public theorem stream_err {n} (B : Block n) {u : ℋ (Fin n → Signal)}
    (hu : ∀ j, s.Served S a (u j)) (i) :
    s.Cost a (side S B u i - stream W S.R (u i)) := by
  have hi := hu i
  have q : s.Cost (a+2*s.m) (hess S.R (u i)) :=
    hi.budget.hess_cost fun i j => (v.γ i j).ref.toField
  have z : s.Cost (a+s.m) (W.gal.inv S.R.β (hess S.R (u i))) :=
    (q.inv v.drift_ref).pay (by price)
  have te := hi.budget.toStock.ride_err fun i => (v.β i).pr
  refine (v.compare B le_rfl (fun i => (v.c i).pr) v.b.pr (fun i j => (v.γ i j).pr)
    (fun j => (hu j).budget) i z ?_ te (hi.time.pay (by price))).pay (by price)
  -- Changing reference transport to actual transport on Z:
  -- pay a screen derivative at rate m since Z itself is radiative.
  have w := ((burst_iff.mpr hi.rad).hess (P := S.R) fun i j => (v.γ i j).toTrio.burst).inv
    v.drift_ref fun i => (v.β i).toTrio.burst
  have st := z.stock (burst_iff.mp w)
  exact (ride_inv q.band v.drift_ref).symm.tri
    ((st.ride_err (fun i => (v.β i).pr)).symm.pay (by price))

end Synced

/-! ## Full block evolution and cross-block costs -/

@[expose] public section
open scoped StableAttractors.EvRW
variable {k : Shape}

abbrev Wire (k : Shape) := Wave.LinearEq k.Idx

section

variable {w : Window} (supply : Supply w) (A : Wire k)

/-- Wire from lower blocks. -/
def cross (u : Signals k) : Signals k :=
  fun b i => (1/2 : ℂ) • (cx supply.P.b *
    (design k).feed2 supply.M.ops (supply.M.ops.couple A) 0 u b i)

/-- Full system operator. The solver must asymptotically zero this
in the phases. -/
def check (u : Signals k) : Signals k :=
  fun b i => Dop 0 (u b i) - side supply ((design k).diag b.2) (u b) i - cross supply A u b i

lemma cross_lin : Lin ℂ (cross supply A) := by
  have h := supply.M.linear
  exact .pi fun b => .pi fun i => (scalar_lin _).comp ((Lin.mul_const_left _).comp
    ((((h.feed2 (design k) (h.couple A)).app b).app i).comp (.pair .zero_fn .id)))

lemma check_lin : Lin ℂ (check supply A) := by
  refine .pi fun b => .pi fun i => ?_
  have h := side_lin supply ((design k).diag b.2)
  have pr : Lin ℂ (fun u : Signals k => u b) := .app .id b
  exact .sub_fn (.sub_fn ((Dop_lin _).comp (pr.app i)) ((h.app i).comp pr))
    (((cross_lin supply A).app b).app i)

end

variable {A : ℋ (Wire k)} {u : ℋ (Signals k)}

namespace Firm
variable (hj : Firm J) (l : s.Linked A)
include v hj l

lemma feed (hu : ∀ b i, Law J (u b i)) (b i) :
    Law J ((design k).feed2 S.M.ops (S.M.ops.couple A) 0 u b i) :=
  (hj.closed v).feed2 (design k) (hj.linked l)
    (u := 0) (fun _ => .zero) (fun a _ => hu a) i

lemma check (hu : ∀ b i, Law J (u b i)) (b i) :
    Law J (check S A u b i) :=
  (((hu b i).dop _).sub (hj.side v ((design k).diag b.2) (hu b) i)).sub
    ((hj.pass v.b.full.toSoft).mul (hj.feed v l hu b i)).half

end Firm

def fund := penalty + 5

lemma fund_one : 1 ≤ fund := by unfold fund; price [one_le_penalty]

/-- Block levels with room to spare for cross-coupling. -/
def Ramp (s : Scene W) (r : k.Pair → ℝ) : Prop :=
  ∀ b b', b < b' → r b + fund * (s.m + s.c) ≤ r b'

/-- Componentwise accounting, at block levels `r`. -/
def Bill (s : Scene W) (r : k.Pair → ℝ) (u : ℋ (Signals k)) : Prop :=
  ∀ b i, s.Cost (r b) (u b i)

variable {r : k.Pair → ℝ}

lemma Ramp.add (hr : s.Ramp r) (a : ℝ) : s.Ramp (fun b => r b + a) :=
  fun b b' h => by price [hr b b' h]

lemma Ramp.sub (hr : s.Ramp r) (a : ℝ) : s.Ramp (fun b => r b - a) :=
  fun b b' h => by price [hr b b' h]

lemma Cost.sup (hf : s.Cost a f) :
    s.K.SupT (a+2*(s.m+s.c)) f :=
  (hf.band.sup_of_l2 hf.l2).mono (by wp s)

namespace Synced
variable (l : s.Linked A) (hr : s.Ramp r)
include v l hr

/-- At ramp levels, cross-coupling has a power gain. -/
lemma cross_cost (hu : s.Bill r u) (b i) :
    s.Cost (r b - (s.m+s.c)) (cross S A u b i) := by
  apply Cost.half
  refine Cost.times ?_ v.b.full.toField
  refine ⟨(s.blank_firm.feed v l (fun d j => blank_law (hu d j).band) b i).band, ?_⟩
  let a := r b - (1+penalty)*(s.m+s.c)
  have paid (d) (h : d < b) (j) : s.K.SupT a (u d j) := by
    have t := hr d b h
    unfold fund at t
    exact (hu d j).sup.mono (by unfold a; wp s)
  have fed := v.ok.prices.feed_sup l.link (fun d _ j => (hu d j).band) paid i
  exact fed.l2.mono (by unfold a; rw [show s.strip.m = s.m from rfl]; price)

/-- A continuity bound; to be used for limit passage. -/
lemma check_bill (hu : s.Bill r u) :
    s.Bill (fun b => r b + 2*(s.m+s.c)) (check S A u) := by
  intro b i
  exact (((hu b i).u.pay (by wp s)).sub
    ((v.side_cost _ (fun j => Budget.of_cost (hu b j)) i).pay (by wp s))).sub
    ((v.cross_cost l hr hu b i).pay (by wp s))

end Synced

/-! ## Interpretation on the patch -/

include v in
private lemma residual (b i) (x : ℋ (X 4)) (hx : Ev (x ∈ W.patch)) :
    Ev ((design k).resid2 S.M.ops (S.M.ops.couple A) 0 u b i x =
        2 * cx (S.M.l 0) x * check S A u b i x) := by
  evt [hx, v.agrees, v.used] with hx hag hp
  have hl (j) : S.M.l j x = W.deck.act.L x j := hag.l j hx
  have hd (j) : S.P.β j x = W.deck.act.beta j x := hag.beta j hx
  have h₁ (i) : S.P.c i x = W.deck.act.shift i x := hp x hx (·.shift i)
  have h₂ : S.P.v x = W.deck.act.v x := hp x hx Box.v
  have h₃ : S.P.b x = W.deck.act.lapse x := hp x hx Box.lapse
  have hn : (W.deck.act.L x 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hag.valid.L_U _ (hag.sub hx)).ne'
  simp only [Plan.resid2, Pi.sub_apply, Block.op]
  rw [Medium.L, sum_frame]
  simp only [check, side, cross, seat, ride_apply, blow_apply, Pi.mul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, cx, Fin.sum_univ_two, hl, hd,
    h₁, h₂, h₃, Box.shift, Box.v, Box.lapse, screen.eq_succ, Yop]
  push_cast
  field_simp
  ring

include v in
/-- Vanishing of `check` implies vanishing of the axial residual. -/
lemma Synced.equation (b i) (x : ℋ (X 4)) (hx : Ev (x ∈ W.patch))
    (h : s.K.Negl (check S A u b i x)) :
    s.K.Negl ((design k).resid2 S.M.ops (S.M.ops.couple A) 0 u b i x) := by
  evrw [residual (A := A) (u := u) v b i x hx]
  have t : s.K.Bd s.c (cx (S.M.l 0) x) := (v.ok.l 0).sup x
  dominance only [h, t]

/-! ## Specification of the elliptic/radiative split -/

/-- Exponent gain targeted per iteration step. -/
def coin (s : Scene W) := s.δ / 1000

def fee (s : Scene W) := -s.m + s.coin

def defect (w : Window) (P : Principal) (f g e : Signal) :=
  f - g - (Dop 0 e - swift w P e)

/-- Source splitter into radiative source and elliptic response. -/
abbrev Splitter := (Signal →ₗ[ℂ] Signal) × (Signal →ₗ[ℂ] Signal)

/-- Split of a source f (cost level a): mapping broad waves to

* radiative waves g, no cost loss;
* elliptic responses e, broad and vanishing on buffers;
  these have budget with gain essentially m;
* with f recovered up to a power gain, by applying
  the simple model operator to e and adding g. -/
structure Split (S : ℋ (Supply W)) (l : s.Lens) (a : ℝ) (f g e : ℋ Signal) : Prop where
  rad : Law l.rad g
  wave : Law l.broad e
  cost : s.Cost a g
  budget : s.Budget (a + s.fee) e
  buffer (t : ℋ ℝ) : Ev (t ∈ W.buffers) → Ev (atU t e = 0)
  error : s.Cost (a - s.coin) (defect W S.H f g e)

/-- Specification of a splitter, across all wave laws (lenses).
Used step after step to correct residuals. -/
def Splits (s : Scene W) (S : ℋ (Supply W)) (m : ℋ Splitter) : Prop :=
  ∀ (l : s.Lens) (a : ℝ) (f : ℋ Signal),
    Law l.broad f → s.Cost a f → Split S l a f (m.1 f) (m.2 f)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene

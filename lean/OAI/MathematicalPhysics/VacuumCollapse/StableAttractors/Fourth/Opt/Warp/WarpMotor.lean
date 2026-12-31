module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp.WarpPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp.WarpHJ
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Optical Hamiltonian and its scales

We adjust the chart by a scalar shift. In normalized metric slots
the desired null condition becomes a scalar quadratic for the time
derivative. Here we implement this Hamiltonian (Gate), show generic
symbol bounds, and prepare the specific scales and tube arithmetic.

Then we implement the graph and its lift to periodic envelopes,
using the characteristic solver of `WarpHJ`. Main conclusions:
`Setup.solves`, `Setup.graph_smooth`, `Setup.off`, `Setup.splitGraph`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp

set_option autoImplicit false

open scoped Dominance EO Est PD Price
open scoped Accelerate FastAdditive

open Gauge Set Filter Topology
open scoped EstAuto

/-! ## Gate: the quadratic

Eliminate the screen block (after pullback). Denote by r the time
derivative. We need C + 2Br + Ar² = 0. Here is the small-root
formula (B negative); `Safe.solve` is already in slot form. -/

/-- Ingredients for computing the Hamiltonian: relevant normalized
metric slots and normalized p (`slope`). The lifted slots away
from the actual graph needn't arise from geometry. -/
structure Gate where
  m00 : ℝ
  m01 : ℝ
  m11 : ℝ
  m0 : X 2
  m1 : X 2
  scr : Mat 2
  slope : X 2

namespace Gate

section
variable (a : Gate)

/-- Correction in normalized cut metric under the pullback. -/
def adjust : Mat 2 := fun i j =>
  a.m0 j * a.slope i + a.m0 i * a.slope j + a.m00 * a.slope i * a.slope j

def metric := a.scr + a.adjust

/-- Mixed 1-screen slot after pulling back has form v + time-derivative • w. -/
def v := a.m1 + a.m01 • a.slope
def w := a.m0 + a.m00 • a.slope

def A := a.m00 - a.metric.inv.bil a.w a.w
def cross := (a.metric.inv.bil a.v a.w + a.metric.inv.bil a.w a.v) / 2
def B := a.m01 - a.cross
def C := a.m11 - a.metric.inv.bil a.v a.v

def disc := a.B ^ 2 - a.A * a.C
def den := -a.B + Real.sqrt a.disc
def root := a.C / a.den

structure Safe : Prop where
  det : a.metric.det ≠ 0
  pos : 0 < a.disc
  ne : a.den ≠ 0

end

lemma Safe.solve {a : Gate} (h : a.Safe) :
    a.m11 + 2 * a.m01 * a.root + a.m00 * a.root ^ 2 =
      a.metric.inv.bil (a.v + a.root • a.w) (a.v + a.root • a.w) := by
  have hd : a.den ^ 2 + 2 * a.B * a.den + a.A * a.C = 0 := by
    unfold den
    have he : a.disc = a.B ^ 2 - a.A * a.C := rfl
    linear_combination Real.sq_sqrt h.pos.le + he
  have eq : a.C + 2 * a.B * a.root + a.A * a.root ^ 2 = 0 := by
    unfold root
    field_simp [h.ne]
    linear_combination a.C * hd
  unfold A B C cross at eq
  simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right,
    smul_eq_mul]
  linear_combination eq

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Smooth (a : E → Gate) (x : E) : Prop where
  m00 : CAt ⊤ (fun y => (a y).m00) x
  m01 : CAt ⊤ (fun y => (a y).m01) x
  m11 : CAt ⊤ (fun y => (a y).m11) x
  m0 : CAt ⊤ (fun y => (a y).m0) x
  m1 : CAt ⊤ (fun y => (a y).m1) x
  scr : CAt ⊤ (fun y => (a y).scr) x
  slope : CAt ⊤ (fun y => (a y).slope) x
  safe : (a x).Safe

namespace Smooth

variable {a : E → Gate} {x : E} (h : Smooth a x)
include h

lemma v : CAt ⊤ (fun y => (a y).v) x := h.m1.add (h.m01.smul h.slope)

lemma w : CAt ⊤ (fun y => (a y).w) x := h.m0.add (h.m00.smul h.slope)

lemma matrix : CAt ⊤ (fun y => (a y).metric.inv) x := by
  refine CAt.matInv (h.scr.add ?_) h.safe.det
  have hm := contDiffAt_pi.mp h.m0
  have hs := contDiffAt_pi.mp h.slope
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (((hm j).mul (hs i)).add ((hm i).mul (hs j))).add
      ((h.m00.mul (hs i)).mul (hs j))

lemma C : CAt ⊤ (fun y => (a y).C) x := h.m11.sub (h.matrix.bil h.v h.v)

lemma den : CAt ⊤ (fun y => (a y).den) x := by
  have ha : CAt ⊤ (fun y => (a y).A) x := h.m00.sub (h.matrix.bil h.w h.w)
  have hb : CAt ⊤ (fun y => (a y).B) x :=
    h.m01.sub (((h.matrix.bil h.v h.w).add (h.matrix.bil h.w h.v)).div_const _)
  exact hb.neg.add (((hb.pow 2).sub (ha.mul h.C)).sqrt h.safe.pos.ne')

lemma root : CAt ⊤ (fun y => (a y).root) x := h.C.div h.den h.safe.ne

/-- With no m11 term and v vanishing, the root vanishes to second
order. Hence the zero characteristic velocity off the pulse. -/
lemma stationary {ι : Type} [Axes E ι] (hm : ∀ᶠ y in 𝓝 x, (a y).m11 = 0)
    (hv : (a x).v = 0) :
    (a x).root = 0 ∧ ∀ i, pd i (fun y => (a y).root) x = 0 := by
  have hc : (a x).C = 0 := by simp [Gate.C, hv, hm.self_of_nhds]
  refine ⟨by simp [Gate.root, hc], fun i => ?_⟩
  have hd : pd i (fun y => (a y).C) x = 0 := by
    have hm' : (fun y => (a y).m11) =ᶠ[𝓝 x] fun _ => 0 := hm
    let M := fun y => (a y).metric.inv
    change pd i (fun y => (a y).m11 - (M y).bil (a y).v (a y).v) x = 0
    delta Mat.bil
    have h1 : CAt ⊤ M x := h.matrix
    have h2 := h.v
    have h3 := h.m11
    pdiff
    simp [hv, pd, hm'.fderiv_eq]
  simp only [Gate.root, div_eq_mul_inv]
  have hi : CAt ⊤ (fun y => (a y).den⁻¹) x := h.den.inv h.safe.ne
  rw [pd_mul _ (h.C.diff le_top) (hi.diff le_top), hc, hd]
  simp

end Smooth
end Smooth

section Symbols

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]

/-- Slot symbol sizes so that the root has size S². -/
structure Feed (G : Gauge) (k : ℕ∞) (a : ℋ (E → Gate)) (x : ℋ E) (c : ℋ (I → ℝ))
    (S : ℋ ℝ) : Prop where
  m00 : G.Sym k (fun y => (a y).m00) x c 1
  m01 : G.Sym k (fun y => (a y).m01) x c 1
  m11 : G.Sym k (fun y => (a y).m11) x c (S ^ 2)
  m0 : G.Sym k (fun y => (a y).m0) x c 1
  m1 : G.Sym k (fun y => (a y).m1) x c S
  scr : G.Sym k (fun y => (a y).scr) x c 1
  slope : G.Sym k (fun y => (a y).slope) x c S
  tiny : ¬ G.Dom (1 : ℋ ℝ) S
  neg : Ev ((a x).m01 < 0)
  lapse : G.Dom (1 : ℋ ℝ) (a x).m01
  det : G.Dom (1 : ℋ ℝ) (a x).scr.det

lemma sign {G : Gauge} {x y : ℋ ℝ} (hx : G.Dom (1 : ℋ ℝ) x)
    (hy : ¬ G.Dom (1 : ℋ ℝ) (y - x)) :
    G.Dom (1 : ℋ ℝ) y ∧ Ev (0 < x * y) := by
  have h : Ev (|y-x| < |x|) := by dominance
  have : Ev (x = y - (y-x)) := by evt []; ring
  exact ⟨by dominance, h.mono fun h => by price!⟩

lemma Feed.root {G : Gauge} {k : ℕ∞} {a : ℋ (E → Gate)} {x : ℋ E} {c : ℋ (I → ℝ)}
    {S : ℋ ℝ} (h : Feed G k a x c S) :
    Ev (a x).Safe ∧ G.Sym k (fun y => (a y).root) x c (S ^ 2) := by
  -- Screen metric and inverse are well-controlled.
  have ht := h.tiny
  have hadj : G.Sym k (fun y => (a y).adjust) x c S := by
    delta adjust
    est [h.m0, h.m00, h.slope]
  have hm : G.Sym k (fun y => (a y).metric) x c 1 := h.scr.add (hadj.mono (by dominance only [ht]))
  have hd : G.Dom (1 : ℋ ℝ) (a x).metric.det := by
    have he : G.Dom ((a x).metric - (a x).scr) S := by simpa [metric] using hadj.val
    exact (sign h.det (by dominance only [ht, hm.val.det_sub h.scr.val he])).1
  have hn : Ev ((a x).metric.det ≠ 0) := by dominance only [hd]
  have hi : G.Sym k (fun y => (a y).metric.inv) x c 1 :=
    hm.mat_inv hn ((hm.val.mat_inv (b := 1) (by dominance only [hd])).trans (by dominance only))
  -- Quadratic coefficients; B is close to m01.
  have hv : G.Sym k (fun y => (a y).v) x c S := by delta v; est [h.m1, h.m01, h.slope]
  have hw : G.Sym k (fun y => (a y).w) x c 1 := by delta w; est [h.m0, h.m00, h.slope]
  have hA : G.Sym k (fun y => (a y).A) x c 1 := by delta A; est [h.m00]
  have hC : G.Sym k (fun y => (a y).C) x c (S ^ 2) := by delta C; est [h.m11]
  have hc : G.Sym k (fun y => (a y).cross) x c S := by delta cross; est
  have hB : G.Sym k (fun y => (a y).B) x c 1 := h.m01.sub (hc.mono (by dominance only [ht]))
  obtain ⟨hBl, hsg⟩ := sign h.lapse (y := (a x).B) (by
    have he : Ev ((a x).B - (a x).m01 = -(a x).cross) := by evt []; unfold B; ring
    dominance! only [he, hc.val, ht])
  -- Discriminant close to B².
  have hd : G.Sym k (fun y => (a y).disc) x c 1 := by delta disc; est
  obtain ⟨hdl, hdsg⟩ := sign (x := (a x).B ^ 2) (G := G) (y := (a x).disc)
    (by dominance only [hBl]) (by
      have he : Ev ((a x).disc - (a x).B ^ 2 = -((a x).A * (a x).C)) := by
        evt []; unfold disc; ring
      dominance! only [he, hA.val, hC.val, ht])
  have hp : Ev (0 < (a x).disc ∧ 0 ≤ -(a x).B ∧ -(a x).B ≤ (a x).den) := by
    evt [h.neg, hsg, hdsg]
    unfold den; price!
  have hpos := hp.mono fun h => h.1
  have hden : G.Sym k (fun y => (a y).den) x c 1 :=
    hB.neg.add ((hd.drift.sqrt hdl hpos).mono (by dominance only [hd.val, hpos]))
  have hlo : G.Dom (1 : ℋ ℝ) (a x).den := by
    dominance only [hBl, hp.mono fun h => h.2.1, hp.mono fun h => h.2.2]
  have hne : Ev ((a x).den ≠ 0) := by dominance only [hlo]
  refine ⟨?_, ?_⟩
  · evt [hn, hpos, hne] with hd hp hn; exact ⟨hd, hp, hn⟩
  · simpa only [div_one] using! hC.div hden (by dominance only [hlo]) hne

end Symbols
end Gate

open Opt.Frame

variable {K : Scale} {p : ℋ Panel} {k : ℕ∞} {x : ℋ (X 4)}

/-! ## Geometry of our HJ boxes

Recall: Full variables are (time t, parameters, transverse y,
graph value, transverse gradient). Parameters here are the label,
phase θ and a knob κ controlling carrier amplitude. `place` is where
the coefficients are evaluated (label plus graph value, t, y).

`base θ κ x` specifies everything but graph value and gradient.
The HJ tube will be anchored there. We check all hypotheses in
fixed-width boxes for parameter, y, graph value and gradient;
t ranges from the auxiliary start up to x's time.

We permit:

* D between the gain d(x) and 1 (normally D=d(x); also D=1
  for the coarse estimates). Width for the graph value involves D².
* Label cost U ranging upwards of R³ (to include the expensive
  `fast` cost needed for the raw graph).
-/

def tail2 (x : X 4) := X.tail (X.tail x)

def base (θ κ : ℝ) (x : X 4) : HJ.Base := (x 1, (x 0, θ, κ), tail2 x)

def place (w : HJ.Full) : X 4 :=
  X.cons (w.2.1.1 + w.2.2.2.1) (X.cons w.1 w.2.2.1)

lemma tail2_apply (x) (i) : tail2 x i = x (screen i) := by rw [screen.eq_succ]; rfl

lemma place_u (w) : place w 0 = w.2.1.1 + w.2.2.2.1 := rfl
lemma place_t (w) : place w 1 = w.1 := rfl
lemma place_tail (w) : tail2 (place w) = w.2.2.1 := by simp [place, tail2]
lemma place_y (w) (i) : place w (screen i) = w.2.2.1 i := by
  rw [← tail2_apply (place w), place_tail]

lemma b_diff (p : Pack) (x y) :
    |b p y - b p x| ≤ ‖p.χ‖ * ‖tail2 y - tail2 x‖ := by
  have e := abs_norm_sub_norm_le (p.χ * (tail2 y - p.mid)) (p.χ * (tail2 x - p.mid))
  rw [← mul_sub, sub_sub_sub_cancel_right] at e
  have h := e.trans (norm_mul_le _ _)
  unfold tail2 at *
  unfold b
  price!

section
variable (p : Panel) (x : X 4) (D : ℝ)

/-- Width for the graph unknown. -/
def width := p.R ^ 6 * D ^ 2 * p.ℓ * b p x ^ 2

/-- Gate slot m11 size is paid by `ticket` squared. -/
def ticket := p.R * D * Real.sqrt p.ℓ * b p x

def frame (U : ℝ) : HJ.Frame :=
  ⟨p.R ^ 3, Sum.elim (fun _ => U) (Sum.elim (fun _ => p.R ^ 3) fun _ => Real.sqrt p.ℓ),
    ycost p x, (width p x D)⁻¹, (width p x D)⁻¹ / ycost p x⟩
end

attribute [price_unfold] width ticket

variable {D U θ κ : ℋ ℝ} {w : ℋ HJ.Full}

abbrev Currency (K : Scale) (p : ℋ Panel) (x : ℋ (X 4)) (D U : ℋ ℝ) :=
  Setup.Wallet K p x ∧ Ev (0 < D) ∧ K.g.Dom (p.d x) D ∧ K.g.Dom D 1 ∧
    Ev (0 < U) ∧ K.g.Dom (p.R ^ 3) U

/-- Choice of an anchor and the above scales. -/
structure Run (K : Scale) (p : ℋ Panel) (k : ℕ∞)
    (x : ℋ (X 4)) (D U : ℋ ℝ) : Prop extends Setup K p k where
  target : Ev (x ∈ p.target)
  facts : Currency K p x D U

namespace Run

variable (h : Run K p k x D U)
include h

lemma pos :
    Ev (0 < ycost p x) ∧ Ev (0 < width p x D) ∧
    Ev (∀ i, 0 < (frame p x D U).full i) := by
  rcases h.facts with ⟨⟨⟨hl, hr, _⟩, _, _, hb, _⟩, hd, _, _, hu, _⟩
  have hyp : Ev (0 < ycost p x) := by evt [hr, hb]; unfold ycost; positivity
  have hz : Ev (0 < width p x D) := by evt [hr, hb, hd, hl]; unfold width; positivity
  refine ⟨hyp, hz, ?_⟩
  evt [hr, hl, hu, hyp, hz]
  rintro (_ | (_ | _ | _) | _ | _ | _) <;>
    simp only [HJ.Frame.full, HJ.Frame.state, Sum.elim_inl, Sum.elim_inr, frame] <;> positivity

lemma tiny : ¬ K.g.Dom (1 : ℋ ℝ) (ticket p x D) := by dominance only [h.facts]

end Run

/-- Also a test point in the tube (with some conditions dropped). -/
structure Here (K : Scale) (p : ℋ Panel) (k : ℕ∞)
    (x : ℋ (X 4)) (D U : ℋ ℝ) (w : ℋ HJ.Full) : Prop extends Run K p k x D U where
  time : Ev (w.1 ∈ Icc p.start (x 1))
  label : K.g.Dom (w.2.1.1 - x 0) U⁻¹
  knob : K.g.Dom w.2.1.2.2 (Real.sqrt p.ℓ)⁻¹
  y : K.g.Dom (w.2.2.1 - tail2 x) (ycost p x)⁻¹
  z : K.g.Dom w.2.2.2.1 (width p x D)
  slope : K.g.Dom w.2.2.2.2 (width p x D * ycost p x)

lemma Run.here (h : Run K p k x D U)
    (hw : HJ.Region K.g p.start (base θ κ x) (frame p x D U) w)
    (hk : K.g.Dom κ 1) :
    Here K p k x D U w := by
  obtain ⟨hy, hz, hp⟩ := h.pos
  obtain ⟨ht, hs⟩ := hw
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · evt [ht, h.valid, h.target] with ht hv hx
    simpa [base, uIcc_of_le (hv.start x hx).le] using ht
  · simpa [frame, HJ.start, base] using
      (Box.iso (t := U) (by dominance [h.facts])).mp hs.fst.fst
  · have hb : K.g.Dom (w.2.1.2.2 - κ) (Real.sqrt p.ℓ)⁻¹ := by
      simpa [frame, HJ.start, base] using
        (Box.iso (t := Real.sqrt p.ℓ) (by dominance [h.facts])).mp hs.fst.snd.snd
    have : Ev (w.2.1.2.2 = w.2.1.2.2 - κ + κ) := by evt []; ring
    dominance [h.facts]
  · simpa [frame, HJ.start, base] using
      (Box.iso (t := ycost p x) (by dominance)).mp hs.snd.fst
  · simpa [frame, HJ.start, base] using
      (Box.iso (t := (width p x D)⁻¹) (by dominance)).mp hs.snd.snd.fst
  · simpa [frame, HJ.start, base, div_eq_mul_inv, mul_comm] using
      (Box.iso (t := (width p x D)⁻¹ / ycost p x) (by dominance)).mp hs.snd.snd.snd

namespace Here

variable (h : Here K p k x D U w)
include h

lemma serv : Ev (place w ∈ service p x) := by
  have hu : Ev (place w 0 - x 0 = w.2.1.1 - x 0 + w.2.2.2.1) := by
    evt []; rw [place_u]; ring
  have hp : Ev (0 < p.R⁻¹) := h.limits.2.1.mono fun _ => by positivity
  have hl : Ev (‖place w 0 - x 0‖ ≤ p.R⁻¹) := by dominance [h.label, h.z, h.facts]
  have hy : Ev (‖w.2.2.1 - tail2 x‖ ≤ p.R⁻¹) := by dominance [h.y, h.facts]
  evt [h.time, hl, hy] with ht hl hy
  refine ⟨ht, by rw [dist_eq_norm]; exact hl, ?_⟩
  change dist (tail2 _) (tail2 _) ≤ _
  rw [place_tail, dist_eq_norm]
  exact hy

lemma land : Ev (place w ∈ p.dom) := by
  evt [h.valid, h.target, h.serv] with hv hx hw; exact hv.fits x hx hw

lemma compare : Ev (b p (place w) ≤ 2 * b p x ∧ b p x ≤ 2 * b p (place w)) := by
  have hx : K.g.Dom p.χ 1 := .pi fun i => ((h.gain x (h.dom h.target)).2 i).2.1
  have hb := h.facts.1.2.2.2.1
  have hs : Ev (0 < b p x / 2) := hb.mono fun _ => by positivity
  have ha : Ev (‖p.χ‖ * ‖w.2.2.1 - tail2 x‖ ≤ b p x / 2) := by
    dominance [h.y, h.facts]
  evt [hb, ha] with hb ha
  have he := b_diff p x (place w)
  rw [place_tail] at he
  constructor <;> price!

abbrev Purse (K : Scale) (p : ℋ Panel)
    (x : ℋ (X 4)) (D U : ℋ ℝ) (w : ℋ HJ.Full) :=
  Currency K p x D U ∧
    K.g.Dom (p.d (place w)) (p.d x) ∧ Ev (0 < b p (place w)) ∧
    K.g.Dom (b p (place w)) (b p x) ∧ K.g.Dom (b p x) (b p (place w))

lemma purse : Purse K p x D U w := by
  refine ⟨h.facts, h.prior _ _ h.target h.serv, (h.wallet h.land).2.2.2.1, ?_, ?_⟩ <;>
    dominance only [h.wallet h.land, h.facts, h.compare.mono And.left, h.compare.mono And.right]

end Here

section Projection

variable {n : ℕ∞}

lemma Run.label_drift (h : Run K p k x D U) :
    K.g.Drift n (fun q => q.2.1.1) w (frame p x D U).full U⁻¹ :=
  Fits.id.snd.fst.fst.drift (by dominance [h.facts])

lemma Run.rise (h : Run K p k x D U) :
    K.g.Drift n (fun q => q.2.2.2.1) w (frame p x D U).full (width p x D) :=
  (Fits.id.snd.snd.snd.fst.drift (s := (width p x D)⁻¹)
    (by dominance [h.facts])).mono (by dominance)

lemma Here.place_fits (h : Here K p k x D U w) :
    K.g.Fits n place w (frame p x D U).full (price p (place w)) := by
  refine .of_inv fun i => ?_
  change K.g.Drift n (fun q => place q i) _ _ _
  cases i using Axial.frameCases
  · simp only [place_u, price_u]
    exact (h.label_drift.mono (by dominance only [h.facts])).add
      (h.rise.mono (by dominance only [h.facts]))
  · simp only [place_t, price_t]
    exact Fits.id.fst.drift (s := p.R ^ 3) (by dominance only [h.limits])
  · rename_i i
    simp only [place_y, price_y]
    exact ((Fits.id.snd.snd.fst.drift (s := ycost p x) (by dominance only [h.pos.1])).apply i).mono
      (by dominance only [h.purse])

end Projection

/-! ## Metric symbols

We verify smallness on these boxes for **two** Hamiltonians:

* `ham` with raw slots (`raw`) for the actual construction (large U),
* `ham` with envelope slots (`lifted`) to get sharp bounds (U=R³).

`Here.live_raw`, `Here.live_lifted` verify the same slot estimates.
`Here.feed`, `Run.tube` turn that condition into Gate hypotheses and
HJ tube hypotheses. -/

inductive Slot where
  | m00
  | m11
  | m0 (i : Fin 3)
  | m1 (i : Fin 2)
  | scr (i j : Fin 2)
  deriving Fintype

namespace Slot

def pair : Slot → Fin 4 × Fin 4
  | .m00 => (0, 0)
  | .m11 => (1, 1)
  | .m0 i => (0, i.succ)
  | .m1 i => (1, screen i)
  | .scr i j => (screen i, screen j)

def val (p : Panel) (B : Box) (i : Slot) := m p B i.pair.1 i.pair.2

def tariff : Slot → Tariff
  | .m11 => .deep
  | .m1 _ => .trace
  | .m0 _ | .scr .. => .strong
  | .m00 => .std

/-- A slightly weakened envelope after spending √ℓ in lifting. -/
def weight (p : Panel) : Slot → X 4 → ℝ
  | .m11 => fun x => p.ℓ * b p x ^ 2
  | .m1 _ => fun x => p.ℓ * b p x
  | _ => fun _ => p.ℓ

end Slot

/-- Choice of envelope splits of the actual-minus-host slots. -/
structure Lift where
  g : Slot → X 4 → ℝ
  h : Slot → X 4 × ℝ → ℝ

def Lifted (K : Scale) (p : ℋ Panel) (k : ℕ∞) (L : ℋ Lift) :=
  ∀ i : Slot, Supply K p k i.tariff (Slot.val p p.act i - Slot.val p p.host i)
    (L.g i) (L.h i)

lemma Setup.allow (h : Setup K p k) (i : Slot) :
    Edge K p (k+8) (Slot.val p p.act i - Slot.val p p.host i)
      (i.tariff.edge p) (i.tariff.carrier p) := by
  cases i with
  | m00 => exact h.m00
  | m11 => exact h.m11
  | m0 i => exact h.m0 i
  | m1 i => exact h.m1 i
  | scr i j => exact h.scr i j

lemma Setup.lift (h : Setup K p k) : ∃ L : ℋ Lift, Lifted K p k L := by
  choose g l he using fun i => h.acquire _ (h.allow i)
  exact ⟨Lift.mk (fun i => g i) (fun i => l i), he⟩

lemma Lifted.exactness {L : ℋ Lift} (hL : Lifted K p k L) :
    Ev (∀ i, SplitAt p p.dom (p.R * p.ℓ)
      (Slot.val p p.act i - Slot.val p p.host i) (L.g i) (L.h i)) :=
  Filter.eventually_all.mpr fun i => (hL i).exactness

abbrev Data := HJ.Full → Slot → ℝ

section

variable (p : Panel)

def host : Data := fun w i => Slot.val p p.host i (place w)

def raw : Data := fun w i => Slot.val p p.act i (place w)

def angle (w : HJ.Full) := w.2.1.2.1 + p.Ω * w.2.2.2.1

def knob (w : HJ.Full) := w.2.1.2.2

/-- Lifted slots: carrier at phase translated by Ω times graph value.
The phase parameter replaces Ω times label; knob controls amplitude. -/
def lifted (L : Lift) : Data :=
  fun w i => host p w i + (L.g i (place w) + knob w * L.h i (place w, angle p w))

def gate (w : HJ.Full) (v : Slot → ℝ) : Gate where
  m00 := v .m00
  m01 := v (.m0 0)
  m11 := v .m11
  m0 i := v (.m0 i.succ)
  m1 i := v (.m1 i)
  scr i j := v (.scr i j)
  slope i := unit p (screen i) (place w) * w.2.2.2.2 i

def ham (a : Data) : HJ.Ham := fun w => (gate p w (a w)).root

end

def Live (K : Scale) (p : ℋ Panel) (k : ℕ∞)
    (x : ℋ (X 4)) (D U : ℋ ℝ) (w : ℋ HJ.Full) (a : ℋ Data) :=
  ∀ i, K.g.Sym (k+8) (fun q => a q i - host p q i) w (frame p x D U).full
    (p.R * D ^ 2 * Slot.weight p i x)

lemma place_smooth (w : HJ.Full) : CAt ⊤ place w := by
  delta place
  est

namespace Here
variable (h : Here K p k x D U w)
include h

lemma local_place : Ev (∀ᶠ u in 𝓝 w, place u ∈ p.dom) := by
  evt [h.land, h.valid] with hw hv
  exact (place_smooth _).continuousAt.eventually (hv.open_dom.mem_nhds hw)

lemma small_width (ha : Ev (b p (place w) ≤ p.R * p.ℓ)) :
    K.g.Dom (p.Ω * width p x D) (p.R ^ 3)⁻¹ := by dominance only [ha, h.purse, h.phase]

variable {L : ℋ Lift}

/-- Slot bound for a low envelope + amplitude times carrier at
variable phase. In the core, the graph width is so small we still
have Ω times width ≲ R⁻³ (`small_width`); outside the core we
needn't bound phase drift. -/
private lemma env (hL : Lifted K p k L) (i : Slot)
    {f : ℋ (HJ.Full → ℝ)} (g θ : ℋ (HJ.Full → ℝ))
    (hg : K.g.Sym (k+8) g w (frame p x D U).full (Real.sqrt p.ℓ)⁻¹)
    (ht : Ev (b p (place w) ≤ p.R * p.ℓ) →
      K.g.Drift (k+8) θ w (frame p x D U).full (p.R ^ 3)⁻¹)
    (hf : Ev (∀ᶠ u in 𝓝 w, f u = L.g i (place u) + g u * L.h i (place u, θ u))) :
    K.g.Sym (k+8) f w (frame p x D U).full (p.R * D ^ 2 * Slot.weight p i x) := by
  obtain ⟨he, hw⟩ := (hL i).small _ h.land
  have he := he.comp (f := place) h.place_fits
  have he : K.g.Sym (k+8) (L.g i ∘ place) w (frame p x D U).full
      (p.R * D ^ 2 * Slot.weight p i x) := he.mono (by
    cases i <;> simp only [Slot.tariff, Tariff.edge, Slot.weight] <;> dominance only [h.purse])
  by_cases ha : Ev (b p (place w) ≤ p.R * p.ℓ)
  · have hw := (hw (θ w)).comp (f := fun u => (place u, θ u))
      (h.place_fits.prodMk (ht ha).fits_inv)
    refine (he.add ((hg.mul hw).mono ?_)).congr hf
    cases i <;> simp only [Slot.tariff, Tariff.carrier, Slot.weight] <;> dominance only [h.purse]
  · refine he.congr ?_
    evt [Ev.not_iff.mpr ha, hL.exactness, h.local_place, hf] with ha hL hu hf
    have far : ∀ᶠ u in 𝓝 w, p.R * p.ℓ < b p (place u) :=
      ((continuous_b p).continuousAt.comp (place_smooth _).continuousAt).eventually
        (lt_mem_nhds (lt_of_not_ge ha))
    filter_upwards [far, hu, hf] with u ha hu hf
    rw [hf, (hL i _ hu).2.2 ha, mul_zero, add_zero]
    rfl

lemma live_lifted (hL : Lifted K p k L) :
    Live K p k x D U w (lifted p L) := by
  intro i
  refine h.env hL i Warp.knob (angle p) ?_ ?_ ?_
  · exact (Fits.id.snd.fst.snd.snd.drift (by dominance [h.facts])).sym h.knob
  · intro ha
    exact (Fits.id.snd.fst.snd.fst.drift (s := p.R ^ 3) (by dominance only [h.limits])).add
      ((scale_drift h.rise p.Ω).mono (h.small_width ha))
  · evt []
    exact .of_forall fun _ => add_sub_cancel_left _ _

variable {a : ℋ Data}

lemma host_slot (i : Slot) :
    K.g.Sym (k+8) (fun u => host p u i) w (frame p x D U).full 1 :=
  (h.quiet_m _ _ _ h.land).comp (f := place) h.place_fits

lemma delta_slot (ha : Live K p k x D U w a) (i : Slot) :
    K.g.Sym (k+8) (fun u => a u i - host p u i) w (frame p x D U).full (p.R * p.ℓ) :=
  (ha i).mono (by cases i <;> simp only [Slot.weight] <;> dominance only [h.facts])

lemma slot (ha : Live K p k x D U w a) (i : Slot) :
    K.g.Sym (k+8) (fun u => a u i) w (frame p x D U).full 1 := by
  simpa only [sub_add_cancel] using
    ((h.delta_slot ha i).mono (by dominance [h.facts])).add (h.host_slot i)

lemma slope_sym :
    K.g.Sym (k+8) (fun u => (gate p u (a u)).slope) w (frame p x D U).full (ticket p x D) := by
  have hd : K.g.Drift (k+8) (fun u => u.2.2.2.2) w (frame p x D U).full
      ((width p x D)⁻¹ / ycost p x)⁻¹ := Fits.id.snd.snd.snd.snd.drift
        (s := (width p x D)⁻¹ / ycost p x)
        (by dominance [h.facts])
  have hs := hd.sym (by dominance! [h.slope])
  exact .pi fun i => (((h.quiet_unit (screen i) _ h.land).comp (f := place)
    h.place_fits).mul (hs.apply i)).mono (by dominance only [h.facts])

lemma feed (ha : Live K p k x D U w a) :
    Gate.Feed K.g (k+8) (fun w => gate p w (a w)) w (frame p x D U).full (ticket p x D) := by
  obtain ⟨hl, hn⟩ := Gate.sign (x := host p w (.m0 0)) (y := a w (.m0 0))
    (h.mild _ h.land).lapse (by dominance! only [(h.delta_slot ha (.m0 0)).val, h.facts])
  refine ⟨h.slot ha _, h.slot ha _, ?_, .pi (fun _ => h.slot ha _), ?_,
    .pi (fun _ => .pi fun _ => h.slot ha _), h.slope_sym, h.tiny, ?_, hl, ?_⟩
  · refine ((ha .m11).mono ?_).congr ?_
    · simp only [Slot.weight]
      dominance only [h.facts]
    · evt [h.valid, h.local_place] with hv hu
      filter_upwards [hu] with q hq
      rw [show host p q .m11 = 0 from (hv.flat _ hq).2.1 0, sub_zero]; rfl
  · refine .pi fun i => ((ha (.m1 i)).mono ?_).congr ?_
    · simp only [Slot.weight]
      dominance only [h.facts]
    · evt [h.valid, h.local_place] with hv hu
      filter_upwards [hu] with q hq
      have : host p q (.m1 i) = 0 := by
        simp only [host, Slot.val, Slot.pair, screen.eq_succ]
        exact (hv.flat _ hq).2.1 i.succ
      rw [this, sub_zero]; rfl
  · evt [hn, h.valid, h.land] with hn hv hw
    have : host p w (.m0 0) < 0 := (hv.flat _ hw).1
    change a w (.m0 0) < 0
    price!
  · have hx : K.g.Dom (cut p p.host (place w)) 1 :=
      .pi fun i => .pi fun j => (h.host_slot (.scr i j)).val
    have hy : K.g.Dom (gate p w (a w)).scr 1 :=
      .pi fun i => .pi fun j => (h.slot ha (.scr i j)).val
    have hd : K.g.Dom ((gate p w (a w)).scr - cut p p.host (place w)) (p.R * p.ℓ) :=
      .pi fun i => .pi fun j => (h.delta_slot ha (.scr i j)).val
    exact (Gate.sign (h.mild _ h.land).cutdet
      (by dominance only [hy.det_sub hx hd, h.facts])).1

end Here

lemma Run.tube (h : Run K p k x D U) {a : ℋ Data} (hk : K.g.Dom κ 1)
    (ha : ∀ w : ℋ HJ.Full, Here K p k x D U w → Live K p k x D U w a) :
    HJ.Tube K.g (k+7) (ham p a) p.start (base θ κ x) (frame p x D U) p.R⁻¹ := by
  refine ⟨by enat_omega, h.pos.2.2, Ev.all rfl, by dominance [h.facts], ?_,
    h.duration x h.target, ?_⟩
  · change K.g.Dom (1 : ℋ ℝ) (p.R ^ 3)
    dominance [h.facts]
  intro w hw
  have he := h.here hw hk
  rw [show k+7+1 = k+8 from add_assoc k 7 1]
  refine (he.feed (ha w he)).root.2.mono ?_
  simp only [frame]
  dominance [h.facts]

/-! ## Physical graph

With `fast` label cost we can operate with raw slots. Thus we obtain
full smoothness, vanishing off, and exact HJ equation. -/

/-- Graph displacement from characteristics with raw slots.
Only needed on the target; define as zero outside. -/
def graph (p : Panel) :=
  p.target.indicator (HJ.graph (ham p (raw p)) p.start ∘ base 0 0)

def bump (x : X 4) (s : ℝ) := x + s • axis (X 4) 0

def shift (p : Panel) (x : X 4) : X 4 := bump x (graph p x)

/-- Normalized slopes of the shift. -/
def r (p : Panel) (i : Fin 4) (x : X 4) := pd i (graph p) x * unit p i x

def finalGate (p : Panel) (x : X 4) : Gate where
  m00 := m p p.act 0 0 (shift p x)
  m01 := m p p.act 0 1 (shift p x)
  m11 := m p p.act 1 1 (shift p x)
  m0 i := m p p.act 0 (screen i) (shift p x)
  m1 i := m p p.act 1 (screen i) (shift p x)
  scr := cut p p.act (shift p x)
  slope i := r p (screen i) x

def fast (p : Panel) := p.ℓ⁻¹ ^ 3

attribute [price_unfold] fast

lemma Here.live_raw (h : Here K p k x D (fast p) w) :
    Live K p k x D (fast p) w (raw p) := by
  have hu : K.g.Dom (p.Ω * (fast p)⁻¹) (p.R ^ 3)⁻¹ := by
    dominance only [h.limits, h.phase]
  obtain ⟨L, hL⟩ := h.lift
  intro i
  refine h.env hL i (fun _ => 1) (fun w => p.Ω * place w 0)
    (.const (by dominance [h.facts])) ?_ ?_
  · intro ha
    simp only [place_u, mul_add]
    exact ((scale_drift h.label_drift p.Ω).mono hu).add
      ((scale_drift h.rise p.Ω).mono (h.small_width ha))
  · evt [hL.exactness, h.local_place] with hL hu
    filter_upwards [hu] with q hq
    rw [one_mul]
    exact (hL i _ hq).1

lemma Here.safe (h : Here K p k x D (fast p) w) : Ev (gate p w (raw p w)).Safe :=
  (h.feed h.live_raw).root.1

lemma Run.raw_tube (h : Run K p k x D (fast p)) :
    HJ.Tube K.g (k+7) (ham p (raw p)) p.start (base 0 0 x) (frame p x D (fast p)) p.R⁻¹ :=
  h.tube .zero fun _ hw => hw.live_raw

namespace Setup
variable (h : Setup K p k)
include h

lemma sharp_raw (hx : Ev (x ∈ p.target)) : Run K p k x (p.d x) (fast p) := by
  have c := h.cash hx
  refine ⟨h, hx, c, c.2.1, .refl, c.2.2.1, ?_, by dominance only [c]⟩
  evt [h.limits.1]; unfold fast; positivity

end Setup

namespace Valid

variable {p : Panel} (h : Valid p) {x : X 4}
include h

lemma unit_smooth (hx : x ∈ p.dom) (i) : CAt ⊤ (unit p i) x := by
  unfold unit
  est [(h.scales x hx).1]

lemma metric_smooth (hx : x ∈ p.dom) : CAt ⊤ p.act.metric x := by
  have hy := h.act.smooth_y x hx
  have hd := h.act.smooth_depth x hx
  have hg := h.act.smooth_g _ ⟨x, hx, rfl⟩
  have hj : CAt ⊤ p.act.J x := by
    change CAt ⊤ (fun z i j => pd j p.act.y z i) x
    est
  have ht : CAt ⊤ (fun z => ER.tensor p.act.g (p.act.y z)) x := by
    delta ER.tensor ER.unpack
    est
  exact (hd.inv (h.act.depth_pos x hx).ne').smul (ht.pull hj)

lemma m_smooth (hx : x ∈ p.dom) (i j) : CAt ⊤ (m p p.act i j) x := by
  delta m
  est [h.metric_smooth hx, h.unit_smooth hx]

lemma gate_smooth {w} (hw : place w ∈ p.dom) (hs : (gate p w (raw p w)).Safe) :
    Gate.Smooth (fun u => gate p u (raw p u)) w := by
  have hm (i) : CAt ⊤ (fun u => raw p u i) w := (h.m_smooth hw _ _).comp w (place_smooth w)
  constructor
  · exact hm _
  · exact hm _
  · exact hm _
  · dsimp only [gate]; est
  · dsimp only [gate]; est
  · dsimp only [gate]; est
  · dsimp only [gate]
    est [h.unit_smooth hw, place_smooth w]
  · exact hs

lemma m_agree (hx : x ∈ p.dom) (ho : p.act = p.host ∨ p.w < |x 0|) (i j) :
    m p p.act i j x = m p p.host i j x := by
  rcases ho with he | hw
  · rw [he]
  obtain ⟨_, hy, _, _, hd⟩ := h.same
  simp [m, Box.metric, Box.J, ER.tensor, hy, hd, h.off x hx hw]

lemma stationary {w} (hw : place w ∈ p.dom) (hs : (gate p w (raw p w)).Safe)
    (ho : p.act = p.host ∨ p.w < |place w 0|) (hp : w.2.2.2.2 = 0) :
    HJ.vel (ham p (raw p)) w = 0 := by
  have he : ∀ᶠ u in 𝓝 w, p.act = p.host ∨ p.w < |place u 0| := by
    rcases ho with he | hw'
    · exact .of_forall fun _ => .inl he
    · exact (((continuous_apply _).continuousAt.comp (place_smooth w).continuousAt).abs.eventually
        (lt_mem_nhds hw')).mono fun _ => Or.inr
  have hm : ∀ᶠ u in 𝓝 w, (gate p u (raw p u)).m11 = 0 := by
    filter_upwards [he, (place_smooth w).continuousAt.eventually (h.open_dom.mem_nhds hw)]
      with u ho hw
    exact (h.m_agree hw ho 1 1).trans ((h.flat _ hw).2.1 0)
  have hv : (gate p w (raw p w)).v = 0 := by
    have hs : (gate p w (raw p w)).slope = 0 := by ext i; simp [gate, hp]
    rw [Gate.v, hs, smul_zero, add_zero]
    exact funext fun i => (h.m_agree hw ho 1 (screen i)).trans (by
      rw [screen.eq_succ]; exact (h.flat _ hw).2.1 i.succ)
  obtain ⟨hz, hd⟩ : ham p (raw p) w = 0 ∧ ∀ i, pd i (ham p (raw p)) w = 0 :=
    (h.gate_smooth hw hs).stationary hm hv
  have hp : HJ.Hp (ham p (raw p)) w = 0 := funext fun _ => hd _
  have hy : HJ.Hy (ham p (raw p)) w = 0 := funext fun _ => hd _
  simp [HJ.vel, hz, hp, hy, HJ.Hz, hd]

end Valid

namespace Setup
variable (h : Setup K p k)
include h

lemma graph_eq (hx : Ev (x ∈ p.target)) :
    Ev (graph p =ᶠ[𝓝 x] HJ.graph (ham p (raw p)) p.start ∘ base 0 0) := by
  evt [hx, h.valid] with hx hv
  filter_upwards [hv.open_target.mem_nhds hx] with y hy using indicator_of_mem hy _

lemma graph_joint (hx : Ev (x ∈ p.target)) :
    Ev (CAt ⊤ (HJ.graph (ham p (raw p)) p.start) (base 0 0 x)) := by
  have hr := h.sharp_raw hx
  apply hr.raw_tube.smooth
  intro w hw
  have he := hr.here hw .zero
  evt [h.valid, he.safe, he.land] with hv hs hw
  exact (hv.gate_smooth hw hs).root

lemma off (ho : Ev (p.act = p.host ∨ p.w < |x 0|)) : Ev (graph p x = 0) := by
  by_cases hx : Ev (x ∈ p.target)
  swap
  · evt [Ev.not_iff.mpr hx] with hx; exact indicator_of_notMem hx _
  have hr := h.sharp_raw hx
  suffices hz : Ev (HJ.graph (ham p (raw p)) p.start (base 0 0 x) = 0) by
    evt [hz, h.graph_eq hx] with hz he; exact he.self_of_nhds.trans hz
  refine hr.raw_tube.zero (Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun ht => ?_)
  have hw : HJ.Region K.g p.start (base 0 0 x) (frame p x (p.d x) (fast p))
      (r, HJ.start (base 0 0 x).2.1 (base 0 0 x).2.2) := ⟨ht, by simpa using Box.zero⟩
  have he := hr.here hw .zero
  evt [h.valid, he.safe, he.land, ho] with hv hs hw ho
  exact hv.stationary hw hs (by simpa [place_u, HJ.start, base]) rfl

end Setup

lemma base_smooth (θ κ : ℝ) (x) : CAt ⊤ (base θ κ) x := by
  delta base tail2
  est

lemma pd_base (θ κ : ℝ) (x) (i) :
    pd i (base θ κ) x =
      (axis (X 4) i 1, (axis (X 4) i 0, 0, 0), tail2 (axis (X 4) i)) := by
  delta base tail2
  pdiff
  rfl

lemma base_t (x) : pd 1 (base 0 0) x = (1, 0, 0) := by
  rw [pd_base]
  rfl

lemma base_y (x) (i) : pd (screen i) (base 0 0) x = (0, 0, axis (X 2) i) := by
  rw [pd_base]
  fin_cases i <;> refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  all_goals fin_cases j <;> rfl

lemma bump_u (x s) : bump x s 0 = x 0 + s := by simp [bump]
lemma bump_tail (x s) : X.tail (bump x s) = X.tail x := by ext; simp [bump, X.tail]
lemma bump_t (x s) : bump x s 1 = x 1 := by simp [bump]
lemma bump_y (x s) (i) : bump x s (screen i) = x (screen i) := by simp [bump, screen.eq_succ]

lemma shift_unit (p : Panel) (i) (x) : unit p i (shift p x) = unit p i x := by
  simp only [unit, shift, bump_t]

namespace Setup
variable (h : Setup K p k)
include h

lemma graph_smooth (hx : Ev (x ∈ p.target)) : Ev (CAt ⊤ (graph p) x) := by
  evt [h.graph_joint hx, h.graph_eq hx] with hc he
  exact (hc.comp x (base_smooth _ _ _)).congr_of_eventuallyEq he

/-- Read the HJ equation in slots at the final point of the shift. -/
lemma solves (hx : Ev (x ∈ p.target)) :
    Ev (shift p x ∈ p.dom ∧ (finalGate p x).Safe ∧ Warp.r p 1 x = (finalGate p x).root) := by
  have hr := h.sharp_raw hx
  have ht := hr.raw_tube
  have he := hr.here ht.arrival_region .zero
  evt [he.safe, he.land, h.graph_joint hx, h.graph_eq hx, ht.pde] with hs hw hc eg hp
  let b := base 0 0 x
  let H := ham p (raw p)
  let z := HJ.arrival H p.start b
  let w := (b.1, z)
  have e : place w = shift p x := by
    rw [shift, eg.self_of_nhds]
    funext i
    cases i using Axial.frameCases
    · rw [place_u, bump_u, show w.2.1 = b.2.1 from hp.1]
      rfl
    · rw [bump_t]; rfl
    · rename_i i
      rw [place_y, bump_y, show w.2.2.1 = tail2 x from hp.2.1, tail2_apply]
  have hd (i) : pd i (graph p) x =
      fderiv ℝ (HJ.graph H p.start) b (pd i (base 0 0) x) := by
    rw [pd_congr _ eg]
    exact DFunLike.congr_fun
      (fderiv_comp x (hc.diff le_top) ((base_smooth _ _ _).diff le_top)) (axis (X 4) i)
  have hy (i) : pd (screen i) (graph p) x = w.2.2.2.2 i := by
    rw [hd, base_y]
    simpa only [zero_mul, zero_add, axis_pi, dotProduct_single, mul_one] using!
      hp.2.2 0 (axis (X 2) i)
  have ht : pd 1 (graph p) x = H w := by
    rw [hd, base_t]
    simpa using! hp.2.2 1 0
  have eg : finalGate p x = gate p w (raw p w) := by
    simp only [finalGate, gate, raw, Slot.val, Slot.pair, e, shift_unit,
      Warp.r, ← screen.eq_succ, hy, mul_comm]
    rfl
  rw [← e, eg]
  exact ⟨hw, hs, by simpa only [Warp.r, unit_t, mul_one] using! ht⟩

end Setup

/-! ## Sharp bounds via lifted graphs

The sheet equation is using envelope slots. Because of `glue`,
its graph too has the right periodicity and support properties,
and recovers the physical graph on substituting θ = Ω times label
and κ = 1. Taking differences for knob values 1 and 0 gives a
further gain √ℓ in carrier size (`gap`). -/

def sheet (p : Panel) (L : Lift) (θ κ : ℝ) (x : X 4) :=
  HJ.graph (ham p (lifted p L)) p.start (base θ κ x)

namespace Setup
variable (h : Setup K p k) (hx : Ev (x ∈ p.target))
include h hx

lemma sharp : Run K p k x (p.d x) (p.R ^ 3) := by
  have c := h.cash hx
  refine ⟨h, hx, c, c.2.1, .refl, c.2.2.1, ?_, .refl⟩
  evt [h.limits.2.1]; positivity

variable {L : ℋ Lift} (hL : Lifted K p k L)
include hL

lemma tube (θ : ℋ ℝ) (hk : K.g.Dom κ 1) :
    HJ.Tube K.g (k+7) (ham p (lifted p L)) p.start (base θ κ x)
      (frame p x (p.d x) (p.R ^ 3)) p.R⁻¹ :=
  (h.sharp hx).tube hk fun _ hw => hw.live_lifted hL

private lemma glue (θ : ℋ ℝ) (hk : K.g.Dom κ 1)
    {a : ℋ Data} {θ' κ' : ℋ ℝ}
    (ht : HJ.Tube K.g (k+7) (ham p a) p.start (base θ' κ' x)
      (frame p x (p.d x) U) p.R⁻¹)
    (ha : Ev (∀ r z,
      let w : HJ.Full := (r, (x 0, θ, κ), z)
      place w ∈ p.dom → b p x < 3 * b p (place w) →
        lifted p L w = a (r, (x 0, θ', κ'), z))) :
    Ev (sheet p L θ κ x = HJ.graph (ham p a) p.start (base θ' κ' x)) := by
  refine (h.tube hx hL θ hk).glue (q := (x 0, θ', κ'))
    (c := (frame p x (p.d x) U).q) ht ?_
  intro w hw hq
  have he := (h.sharp hx).here hw hk
  evt [h.valid, he.land, he.compare, (h.cash hx).2.2.2.1, ha, hq] with hv hw hc hb ha hq
  have hc' : ContinuousAt (fun z => place (w.1, w.2.1, z)) w.2.2 :=
    (place_smooth w).continuousAt.comp (f := fun z => (w.1, w.2.1, z)) (by fun_prop)
  have lt : ∀ᶠ z in 𝓝 w.2.2, b p x < 3 * b p (place (w.1, w.2.1, z)) :=
    (continuousAt_const.mul ((continuous_b p).continuousAt.comp hc')).eventually
      (lt_mem_nhds (by change b p x < 3 * b p (place w); price))
  filter_upwards [hc'.eventually (hv.open_dom.mem_nhds hw), lt] with z hw hb
  change w.2.1 = (x 0, θ, κ) at hq
  rw [hq] at hw hb ⊢
  unfold ham
  rw [ha w.1 z hw hb]
  rfl

lemma actual :
    Ev (sheet p L (p.Ω * x 0) 1 x = graph p x) := by
  suffices e : Ev (sheet p L (p.Ω * x 0) 1 x = HJ.graph (ham p (raw p)) p.start (base 0 0 x)) by
    evt [e, h.graph_eq hx] with e eg; exact e.trans eg.self_of_nhds.symm
  refine h.glue hx hL _ .refl (h.sharp_raw hx).raw_tube ?_
  evt [hL.exactness] with he
  intro r z w hw _
  funext i
  change lifted p L w i = Slot.val p p.act i (place w)
  have e := (he i _ hw).1
  rw [Pi.sub_apply] at e
  rw [← sub_add_cancel (Slot.val p p.act i _) (Slot.val p p.host i (place w)), e]
  simp only [lifted, knob, angle, w, place_u, mul_add, host, one_mul]
  exact add_comm ..

lemma independent (θ : ℋ ℝ) :
    Ev (sheet p L θ 0 x = sheet p L 0 0 x) := by
  refine h.glue hx hL _ .zero (h.tube hx hL _ .zero) ?_
  evt []
  intro r z w _ _
  funext i
  simp only [lifted, knob, w, zero_mul]; rfl

lemma periodic (θ : ℋ ℝ) :
    Ev (sheet p L (θ + 2 * Real.pi) 1 x = sheet p L θ 1 x) := by
  refine h.glue hx hL _ .refl (h.tube hx hL _ .refl) ?_
  evt [hL.exactness] with he
  intro r z w hw _
  funext i
  let w' : HJ.Full := (r, (x 0, θ, 1), z)
  have ha : angle p w = angle p w' + 2 * Real.pi := add_right_comm ..
  unfold lifted
  rw [ha, (he i _ hw).2.1]
  rfl

lemma far (θ : ℋ ℝ) (hb : Ev (3 * p.R * p.ℓ < b p x)) :
    Ev (sheet p L θ 1 x = sheet p L θ 0 x) := by
  refine h.glue hx hL _ .refl (h.tube hx hL _ .zero) ?_
  evt [hL.exactness, hb] with he hb
  intro r z w hw hc
  funext i
  have : p.R * p.ℓ < b p (place w) := by price
  unfold lifted
  rw [(he i _ hw).2.2 this]
  simp only [mul_zero, knob, zero_mul]; rfl

end Setup

/-- Graph-specific instance of the periodic envelope pairs. -/
abbrev SplitGraph (K : Scale) (p : ℋ Panel) (k : ℕ∞) :=
  Bands K p (k+6) p.target (3 * p.R * p.ℓ)
    (fun x => width p x (p.d x))
    (fun x => width p x (p.d x) * Real.sqrt p.ℓ)
    (graph p)

namespace Setup

variable (h : Setup K p k)
include h

section
variable (hx : Ev (x ∈ p.target))
include hx

lemma base_fits (θ κ : ℋ ℝ) (n : ℕ∞) :
    K.g.Fits n (fun z : Wide => base z.2 κ z.1) (x, θ) (broad p x)
      (frame p x (p.d x) (p.R ^ 3)).base := by
  refine Fits.prodMk ?_ (Fits.prodMk (Fits.prodMk ?_ (Fits.prodMk Fits.id.snd (.const _))) ?_)
  · apply Drift.fits_inv
    exact Drift.coord_self (E := Wide) (Sum.inl 1) (by
      simp only [frame, broad, Sum.elim_inl, price_t]
      dominance only [h.cash hx])
  · apply Drift.fits_inv
    exact Drift.coord_self (E := Wide) (Sum.inl 0) (by
      simp only [broad, Sum.elim_inl, price_u]
      dominance only [h.cash hx])
  · apply Drift.fits_inv
    apply Drift.pi
    intro i
    simp only [tail2_apply]
    exact Drift.coord_self (E := Wide) (Sum.inl (screen i)) (by
      simp only [frame, broad, Sum.elim_inl, price_y]
      dominance only [h.cash hx])

lemma gap {L : ℋ Lift} (hL : Lifted K p k L) (θ : ℋ ℝ) :
    K.g.Sym (k+6) (fun z : Wide => sheet p L z.2 1 z.1 - sheet p L z.2 0 z.1)
      (x, θ) (broad p x) (width p x (p.d x) * Real.sqrt p.ℓ) := by
  refine comp_gap (f := HJ.graph (ham p (lifted p L)) p.start)
    (s := width p x (p.d x)) (h.base_fits hx θ 1 _) (h.base_fits hx θ 0 _)
    (.inr (.inl (.inr (.inr ())))) (.const (a := 1) .refl) ?_ ?_ ?_
  · intro _ z
    simp [base]
  · intro t ht
    have hs : K.g.Dom t 1 := by
      dominance only [ht.mono And.left, ht.mono And.right]
    have e (x : X 4) (θ t : ℝ) :
        base θ 0 x + t • (base θ 1 x - base θ 0 x) = base θ t x := by simp [base]
    simp only [e, show k+6+1 = k+7 from add_assoc k 6 1]
    simpa only [frame, inv_inv] using (h.tube hx hL θ hs).graph_sym
  · simp only [HJ.Frame.base, frame, Sum.elim_inr, Sum.elim_inl, one_mul]
    exact .refl

end

/-- The physical graph has a pair of periodic envelopes with the
specified sizes (`SplitGraph`). -/
theorem splitGraph : ∃ g l, SplitGraph K p k g l := by
  obtain ⟨L, hL⟩ := h.lift
  refine ⟨sheet p L 0 0, fun z => sheet p L z.2 1 z.1 - sheet p L z.2 0 z.1, ?_, ?_⟩
  · refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => Ev.and ?_ (Ev.and ?_ ?_)
    · evt [h.actual hx hL, h.independent hx hL (p.Ω * x 0)] with ha hi
      rw [← ha, hi]; ring
    · refine Ev.forall_iff.mpr fun θ => ?_
      evt [h.periodic hx hL θ, h.independent hx hL θ, h.independent hx hL (θ + 2 * Real.pi)]
        with hp hi hi'
      rw [hp, hi, hi']
    · refine Ev.imp_iff.mpr fun hb => Ev.forall_iff.mpr fun θ => ?_
      evt [h.far hx hL θ hb] with he; rw [he, sub_self]
  · intro x hx
    refine ⟨?_, h.gap hx hL⟩
    have hb := (h.base_fits hx 0 0 (k+7)).comp (f := fun y => (y, 0)) (x := x)
      (c := price p x) (m := ⊤) (Fits.id.prodMk (.const _))
    refine ((h.tube hx hL 0 .zero).graph_sym.comp (f := base 0 0) hb).lower
      (by enat_omega) |>.mono ?_
    simpa only [frame, inv_inv] using Dom.refl

end Setup

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp

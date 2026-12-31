module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Ground
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

/-!
# Expansion of the generator on profiles

Continuation of `Ground`.

Main result: `gain`. On comoving profiles `v` of derivative cost
`cap`, our positive branch equation operator `defect` compares
with `∂t - A` (comoving time derivative and central matrix):
the `error` gains `0.10*q`.

The quadratic phase contributes at *second* order to the transport.
This combines with the scalar left/Weyl correction and is canceled
by the Jacobian factor, to adequate accuracy. Likewise Hamilton
transport cancels the change of time derivative to comoving coordinates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open scoped Price

open PS Packet ER Fifth
open scoped Matrix.Norms.Elementwise
open scoped Accelerate FastAdditive FastComplex EstAuto MatrixEst MatrixEntries

attribute [-instance] instTopologicalSpaceMatrix -- see Ground

open Complex (I)

section Jet
open scoped PD

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ν : Type} [Axes E ν] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {x : E} {φ : E → ℝ} {f : E → F}

/-- Second jet of a modulation at a critical point. -/
lemma mod_jet (hp : CAt 2 φ x) (h₀ : φ x = 0) (hc : ∀ i, pd i φ x = 0)
    (hf : CAt 2 f x) (j : ν) :
    let g := fun y => osc (φ y) • f y
    pd j g x = pd j f x ∧
    ∀ i : ν, pd i (pd j g) x = (I * pd i (pd j φ) x) • f x + pd i (pd j f) x := by
  dsimp only [osc]
  constructor
  · pdiff
    simp [hc, h₀]
  · intro i
    pdiff
    simp [hc, h₀]

end Jet

namespace Route

/-! ## Exact cancellation

Expand action of the top two terms `top` and `leftTurn` of
the generator to degrees 2 and 0, respectively.
`Chart.cancellation` is the exact identity when comparing the equation
operator with these terms against `∂t - A`. We just require
pointed regularity and geometric identities (`Chart`).
-/

abbrev BB := Matrix BIndex BIndex ℂ

variable (B : Route) (t : ℝ) (f : X 3 → BV) (y : X 3)

def H₁ (i) := pd (.inr i) B.g.ham (B.point (t, y))
def H₂ (i j) := pd (.inr i) (pd (.inr j) B.g.ham) (B.point (t, y))

def U₁ (i) := pd i (B.slow t f) (B.x (t, y))
def U₂ (i j) := pd i (pd j (B.slow t f)) (B.x (t, y))

def top : Symbol BIndex BIndex := Packet.root BIndex B.g.ham

def leftTurn : Symbol BIndex BIndex := fun w => cx (B.g.turnLeft w)

def leading := approx 1 3 (slice B.top t) (B.pad t f (B.x (t, y))) (B.node t y)

def diffraction :=
  ∑ i, ∑ j, (I / 2 * B.H₂ t y i j) • B.U₂ t f y i j

def speedError :=
  ∑ i, ((B.dx (t, y) i - B.H₁ t y i : ℝ) : ℂ) • B.U₁ t f y i

structure Chart : Prop extends B.Ok t where
  amp : CAt 2 (B.slow t f) (B.x (t, y))
  chi : CAt 2 (B.χ t) 0
  ham : CAt 2 B.g.ham (B.point (t, y))
  pad_reg : CAt 2 (B.pad t f (B.x (t, y))) (B.node t y)

namespace Chart
variable {B t f y} (h : B.Chart t f y)
include h

lemma slow_eq : B.slow t f (B.x (t, y)) = f y := by rw [slow, h.left]

variable (i j : Fin 3)

/-- Spatial jets after demodulation (including phase curvature). -/
lemma pad_jet :
    pd (.inl j) (B.pad t f (B.x (t, y))) (B.node t y) = B.U₁ t f y j ∧
    ∀ i : Fin 3, pd (.inl i) (pd (.inl j) (B.pad t f (B.x (t, y)))) (B.node t y) =
      (I * (B.Hess t i j : ℂ)) • f y + B.U₂ t f y i j := by
  have hχ : CAt 2 (fun v => B.χ t (v - B.x (t, y))) (B.x (t, y)) :=
    CAt.chain (by rw [sub_self]; exact h.chi) (contDiffAt_id.sub contDiffAt_const)
  have hh := mod_jet hχ (by rw [sub_self, h.chi_const]) (fun k => by
    simp only [sub_eq_add_neg, pd_comp_add_right, add_neg_cancel, h.chi_grad]) h.amp j
  constructor
  · exact (pd_inl j (h.pad_reg.diff (by decide))).trans hh.1
  intro i
  refine (pds_left [i, j] h.pad_reg).symm.trans ((hh.2 i).trans ?_)
  rw [h.slow_eq]
  simp only [sub_eq_add_neg, pd_comp_add_right, add_neg_cancel, h.chi_hess, U₂]

def rateL : ℝ →L[ℝ] BB :=
  ((ContinuousLinearMap.mul ℝ ℂ (-I)).comp Complex.ofRealCLM).smulRight 1

lemma top_jet (w : List (Fin 3 ⊕ Fin 3)) (hw : (w.length : ℕ∞) ≤ 2) :
    pds w (slice B.top t) (B.node t y) =
      rateL (pds (w.map timedAxis) B.g.ham (B.point (t, y))) := by
  have hh : CAt w.length B.g.ham (timed t (B.node t y)) := h.ham.lower hw
  refine (pds_clm rateL w (hh.chain ((axes_timed t).cat _))).trans ?_
  congr 1
  simpa using! (axes_timed t).pds_eq w hh

lemma top1 :
    pd (.inr i) (slice B.top t) (B.node t y) = (-I * B.H₁ t y i) • (1 : BB) :=
  h.top_jet [.inr i] (by change 1 ≤ _; decide)

lemma top2 :
    pd (.inr i) (pd (.inr j) (slice B.top t)) (B.node t y)
      = (-I * B.H₂ t y i j) • (1 : BB) :=
  h.top_jet [.inr i, .inr j] le_rfl

omit h in
private lemma i2 {V : Type} [AddCommGroup V] [Module ℂ V] (a b : ℂ) (u v : V) :
    ((-1 : ℂ) / 2) • (-I * a) • ((I * b) • u + v) = (I / 2 * a) • v - (a * b / 2) • u := by
  rw [smul_smul, show -1/2 * (-I * a) = I / 2 * a by ring, smul_add, smul_smul]
  have e : I / 2 * a * (I * b) = -(a * b / 2) := by
    rw [show I / 2 * a * (I * b) = I ^ 2 * (a * b / 2) by ring, Complex.I_sq, neg_one_mul]
  rw [e, neg_smul, sub_eq_neg_add]

/-- Diffraction and phase curvature both from the second contraction. -/
lemma second :
    ((-I) ^ 2 / 2) • contract 2 (slice B.top t) (B.pad t f (B.x (t, y))) (B.node t y) =
      B.diffraction t f y - ((B.trace (t, y) : ℂ) / 2) • f y := by
  simp only [contract, show (PS.sp : Fin 3 → Fin 3) = id from rfl, id_eq,
    h.top2, h.pad_jet, Join.m_vec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, diffraction, trace, Complex.ofReal_sum, Finset.sum_div,
    Finset.sum_smul, ← Finset.sum_sub_distrib, H₂, Complex.ofReal_mul, neg_sq, Complex.I_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact i2 ..

lemma leading_eq :
    B.leading t f y =
      (-I * B.g.ham (B.point (t, y)) - (B.trace (t, y) : ℂ) / 2) • f y -
      (∑ i, (B.H₁ t y i : ℂ) • B.U₁ t f y i) + B.diffraction t f y := by
  rw [leading, approx_succ, approx_two,
    show (Nat.factorial 2 : ℂ) = 2 by norm_num [Nat.factorial], Complex.ofReal_one,
    mul_one, h.second, h.toOk.pad]
  have hz : slice B.top t (B.node t y) =
      (-I * B.g.ham (B.point (t, y))) • (1 : BB) := rfl
  simp only [show (PS.sp : Fin 3 → Fin 3) = id from rfl, id_eq, h.top1, h.pad_jet, hz, Join.m_vec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Finset.smul_sum, smul_smul, ← mul_assoc,
    neg_mul_neg, Complex.I_mul_I, neg_one_mul, neg_smul, Finset.sum_neg_distrib]
  rw [sub_smul]
  abel

end Chart

variable {B t y} {u : Profile BIndex}

/-- Compare comoving time differentiation with `diff` (Cartesian). -/
lemma transport (h : B.Ok t) (hu : DifferentiableAt ℝ u (t, y)) :
    pd (.inl ()) u (t, y) - B.diff u (t, y) =
      (∑ i, (B.dx (t, y) i : ℂ) • B.U₁ t (part u t) y i) - B.loss (t, y) • part u t y := by
  let v := B.dx (t, y)
  have hu' : HasFDerivAt u (fderiv ℝ u (t, y)) (t, B.label t (B.x (t, y))) := by
    rw [h.left]
    exact hu.hasFDerivAt
  have he : fderiv ℝ (B.slow t (part u t)) (B.x (t, y)) v =
      fderiv ℝ u (t, y) (0, (B.R t).inv.mv v) := by
    have h' := hu'.comp (f := fun v => (t, B.label t v)) (B.x (t, y))
      ((hasFDerivAt_const t _).prodMk (B.deriv_label t _))
    rw [show fderiv ℝ (B.slow t (part u t)) _ = _ from h'.fderiv]
    rfl
  have e : (1, 0) - B.timeDir (t, y) = (0, (B.R t).inv.mv v) := by simp [v, timeDir]
  rw [pd, axis_inl, axis_real, diff, ← sub_sub, ← map_sub, e, ← he, fderiv_eq_sum]
  simp only [Complex.coe_smul]
  rfl

variable (B t y)

lemma turn_gap :
    (B.leftTurn (B.point (t, y))).mulVec (f y) - B.A t (f y) =
      (cx (B.g.turn (B.point (t, y)) - B.g.turn (B.pole t))).mulVec (f y) +
      (f y - ((B.g.div (B.point (t, y)) / 2 : ℝ) : ℂ) • f y) := by
  have hA v : B.A t v = (cx (B.g.turn (B.pole t) - 1)).mulVec v := rfl
  simp only [leftTurn, Glass.turnLeft, hA, cx_sub, cx_smul, cx_one, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  abel

variable {B t y}

lemma Chart.cancellation (h : B.Chart t (part u t) y) (hu : DifferentiableAt ℝ u (t, y)) :
    let f := part u t
    pd (.inl ()) u (t, y) - B.diff u (t, y) + B.leading t f y +
      (B.leftTurn (B.point (t, y))).mulVec (f y) - B.A t (f y) =
    B.speedError t f y +
      (cx (B.g.turn (B.point (t, y)) - B.g.turn (B.pole t))).mulVec (f y) +
      B.diffraction t f y -
      (I * ((B.τ (t, y) + B.g.ham (B.point (t, y)) : ℝ) : ℂ) +
        ((B.rate t + (B.g.div (B.point (t, y)) + B.trace (t, y)) / 2 : ℝ) : ℂ)) • f y := by
  dsimp only
  rw [add_sub_assoc, turn_gap, h.leading_eq, transport h.toOk hu, loss]
  simp only [speedError, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, sub_smul, mul_add, add_div, neg_mul,
    add_smul, one_smul, neg_smul, rate, Finset.sum_sub_distrib]
  abel

end Route

/-! ## Estimate

Return to powers. `two_terms` justifies using two nominal terms for the
generator plus remainder (even on rough metric). `leading` uses
`cancellation`: the speed, eikonal and density errors are small
by geometry; `turn` can be frozen at center; diffraction here is
also small, because packets are a bit wider than Gaussian (and
the phase curvature contribution is separate from that term). -/

open scoped Auto
variable [Epoch] [Ladder] [Ground]
variable {P : Probe} {t : ℋ ℝ} {D : Labels} {y : ℋ (X 3)} {m n ℓ : ℝ}

namespace Advance
open scoped VDom
open Route

variable {f : ℋ (X 3 → BV)}
variable (st : Station P t ℓ)
include st

lemma ham (hy : Y.has y) :
    K.ASym (costPair z (-ℓ)) ℓ (route P).g.ham ((route P).point (t, y)) :=
  st.base.sym_ham (timed t ((route P).node t y)) (st.box (st.safe.cell hy))

lemma H₂ (hy : Y.has y) (i j) :
    K.Bd (-ℓ) ((route P).H₂ t y i j) :=
  (asym_bd (asym_pd (asym_pd (ham st hy) (.inr j)) (.inr i))).mono
    (by change ℓ + -ℓ + -ℓ ≤ _; price)

lemma top : Stamp P t ℓ (slice (route P).top t) := by
  intro w hw
  exact ((st.seal_of st.base.sym_ham).stamp w hw).clm Chart.rateL

lemma turns : Stamp P t z (slice (route P).leftTurn t) := by
  intro w hw
  exact ((st.seal_of st.base.sym_turnLeft).stamp w hw).clm cxL

lemma turn_diff (hy : Y.has y) : K.Bd (z + (-0.30*q))
    (cx ((route P).g.turn ((route P).point (t, y)) - (route P).g.turn ((route P).pole t))) :=
  ((st.seal_of st.base.sym_turn).stamp.at_node st.safe hy).fixL cxL

/-- Third-order remainder of stencil expansion. -/
lemma expansion (h : D.On m f) (hy : D.has y) :
    K.Bd (m - 0.17*q)
      ((route P).T t (slice (route P).top t) f y - (route P).leading t f y) :=
  ((((top st).stencil (st.safe.cell (D.incl hy))).mono (by price) le_rfl le_rfl).expansion
    (h.pad st.safe hy) unit_small (by plan_price) (by plan_price) 3).bd.mono
      (by norm_num; price [st.upper])

lemma chart (h : D.On m f) (hy : D.has y) : Ev ((route P).Chart t f y) := by
  have hy' := D.incl hy
  evt [st.safe.ok, (h.slow st.safe (st.safe.label_here hy)).uc 2 le_top,
    ((st.safe.phase hy').bend .zero).uc 2 le_top,
    (ham st hy').uc 2 le_top, (h.pad st.safe hy).sym.uc 2 le_top] with a b d e g
  exact ⟨a, b, d, e, g⟩

lemma diffraction (h : D.On m f) (hy : D.has y) :
    K.Bd (m - 0.10*q) ((route P).diffraction t f y) := by
  refine Scale.Bd.sum _ fun i _ => Scale.Bd.sum _ fun j _ => ?_
  have u : K.Bd (m + mild + mild) ((route P).U₂ t f y i j) :=
    (((h.slow st.safe (st.safe.label_here hy)).kpd j).kpd i).kval
  estonly [H₂ st (D.incl hy) i j, u, st.lower, K.const_bd (I / 2)]

lemma speed (h : D.On m f) (hy : D.has y) :
    K.Bd (m - 0.10*q) ((route P).speedError t f y) := by
  refine Scale.Bd.sum _ fun i _ => ?_
  have u : K.Bd (m + mild) ((route P).U₁ t f y i) :=
    ((h.slow st.safe (st.safe.label_here hy)).kpd i).kval
  unfold H₁
  estonly [u, (st.safe.phase (D.incl hy)).velocity i]

lemma leading {u : ℋ (Profile BIndex)} (h : D.On m (part u t)) (hy : D.has y)
    (hd : Ev (DifferentiableAt ℝ u (t, y))) :
    let f : ℋ (PlaneV BIndex) := part u t
    K.Bd (m - 0.10*q) (
      pd (.inl ()) u (t, y) - (route P).diff u (t, y) +
      (route P).leading t f y +
      ((route P).leftTurn ((route P).point (t, y))).mulVec (f y) -
      (route P).A t (f y)) := by
  dsimp only
  refine Scale.Bd.congr ?_ (((chart st h hy).and hd).mono fun ⟨e, d⟩ => (e.cancellation d).symm)
  have hy' := D.incl hy
  have ph := st.safe.phase hy'
  estonly [speed st h hy, diffraction st h hy, turn_diff st hy',
    ph.eikonal, ph.density, h.bd hy]

lemma two_terms (i : ℋ ℤ) {u : ℋ LF} (hu : Good u) :
    Bound P t (-0.10*q)
      (slice (gen i u) t - (slice (route P).top t + slice (route P).leftTurn t)) := by
  intro w hw
  have b : K.Bd (ℓ - 1.58*q)
      (slice (gen 0 0) t w - (slice (route P).top t w + slice (route P).leftTurn t w)) := by
    have h := st.base.lead_gen.error2
      (show K.Bd (0.03*q) (1 : ℋ ℝ) from (K.const_bd _).mono (by price))
    simp only [one_smul] at h
    exact Scale.Bd.of_dom (h _ (st.box hw)).val
  have d : K.Bd (-0.1) (slice (gen i u) t w - slice (gen 0 0) t w) :=
    st.lip_gen i hu _ hw
  simp only [Pi.sub_apply, Pi.add_apply]
  vdom [b, d, st.upper]

end Advance

/-- Contractive remainder in the comoving equation. Gain directly
from slice sup cost, by interpolation. -/
public lemma gain (ht : Safe P t) (i : ℋ ℤ)
    {u : ℋ LF} (hu : Good u)
    {v : ℋ (Profile BIndex)} (hv : Joint D t n v)
    (hs : Sup D m (part v t)) (hy : D.has y) :
    K.Bd (m - 0.10*q) ((route P).error (current i u) v (t, y)) := by
  have h := hv.part.renew hs
  obtain ⟨ℓ, st⟩ := ht.station
  have genErr := h.sup.T (Advance.two_terms st i hu) ht y hy
  simp only [Route.T_sub_left, Route.T_add_left, Pi.sub_apply, Pi.add_apply] at genErr
  have turnErr := h.lead_T (Advance.turns st) ht hy
  change K.Bd _ ((route P).T t (slice (route P).leftTurn t) (part v t) y -
    ((route P).leftTurn ((route P).point (t, y))).mulVec (part v t y)) at turnErr
  change K.Bd _ (pd (.inl ()) v (t, y) -
    ((route P).diff v (t, y) - (route P).T t (slice (gen i u) t) (part v t) y) -
    (route P).A t (part v t y))
  have core := Advance.leading st h hy ((hv y hy).uc.diff le_top)
  refine ((core.add (genErr.mono (by price))).add
    ((turnErr.mono (by price)).add ((Advance.expansion st h hy).mono (by price)))).congr
    (Ev.all ?_)
  intro _
  abel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

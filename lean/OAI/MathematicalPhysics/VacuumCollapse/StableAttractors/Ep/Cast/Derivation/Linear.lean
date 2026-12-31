module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.Derivation.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.FifthScatterLaunchLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFoundationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFlow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Algebra

/-!
# Linear principal law and transport

Apply Algebra to Beam jets with a single charge.

* Plane accuracy of modulated jets; gap estimate on mixed charges.
* `harmonic`: on a harmonic, compare the linear part of the
  residual to clock transport of the charge envelope with an LF
  phase shift; error relative to the size of the envelope.
* Bootstrap: estimate that envelope in terms of linear part
  (i.e., forcing) and virtual input trace. Along duct rays, use
  variation of constants with that phase shift; track the local time
  gain. This variant of the Beam.Flow estimates works directly
  with bound exponents; see `Signal.formula`, `Signal.budget`.

In this file the
bound exponents (sizes) may be negative.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.Derivation

set_option autoImplicit false

open scoped Dominance Price
open ER
open Scale Cell
open Fifth
open Complex (I)
open Far (Charge)
open scoped Accelerate FastAdditive

/-! ## The medium -/

/-- LF background jets before scaling. -/
def lfInp [Epoch] [Cur] (f : LF) (x : X 4) : Inp ℂ :=
  fun i => (frozen f).input (metric f) x i

variable [Epoch] [BeamOK] {c : ℋ Cell} {e : ℝ} {f : ℋ LF} {x : ℋ (X 4)}

/-- LF background, scaled at ν. -/
def low [Cur] (f : LF) (x : X 4) : Ground := medium (lfInp f x)

/-- Nominal background, scaled at ν. -/
def nominal [Cur] (x : X 4) : Ground := medium (baseInp x)

section Fog

theorem base_bd (he : BeamCap e) (hx : (view c).has x) :
    K.Bd 0 ((baseInp x).scale (factor (-e))) :=
  View.Bd.bare_val (d := lfView) (baseInp_band ((factor_mag (-e)).bd.mono
    (by have : Ladder := inferInstance; price only [he.eps]))).bd x ((view_sub c) x hx).1

theorem fog (hf : BeamLF e f) (hx : (view c).has x) : Fog e (low f x) (nominal x) := by
  refine medium_fog hf.cap.pos.le hf.cap.2
    (Close.of_bd (base_bd hf.cap hx) (by norm_num) ?_) (baseInp_den x)
  have can : CanF (view c) e f 0 :=
    ⟨hf.cap.eps, hf.cap.one, view_sub _, rfl,
      (hf.band c).mono le_rfl le_rfl (by norm_num), .zero⟩
  have h := View.Bd.bare_val (d := view c)
    (jetLF_band (hf.band c) hf.cap.pos.le (factor_mag _).bd).bd x hx
  refine h.congr ?_
  evt [can.input hx] with eq
  have e' : lfInp f x = baseInp x + jetLF f x :=
    add_right_cancel eq.eq_of_nhds
  rw [e']
  funext i
  simp [Inp.scale, mul_add]

omit [BeamOK] in
theorem nominal_g [Cur] (x : X 4) : (nominal x).j.g = (fun i => Complex.ofReal (g0 x i)) :=
  medium_g ..

omit [BeamOK] in
theorem low_metric [Cur] (x : X 4) (f : LF) :
    (low f x).j.g - (nominal x).j.g = (fun i => Complex.ofReal ((f x).1 i)) := by
  rw [low, medium_g, nominal_g]
  funext i
  change Complex.ofReal (g0 x i + (f x).1 i) - ↑(g0 x i) = _
  simp

theorem zero_fog (hx : (view c).has x) :
    Fog eps0 (low 0 x) (nominal x) :=
  fog (.zero .min) hx

private theorem nominal_eq (hx : (view c).has x) :
    Ev ((nominal x).u = (fun i => Complex.ofReal (invTen (g0 x) i)) ∧
        (nominal x).r = normalizer (g0 x)) := by
  obtain ⟨hi, hr⟩ := bgInverse x
  evt [hi, hr, (zero_fog hx).nominal] with hi hr hg
  refine freeze_eq hg ?_ hr
  rw [Inp.scale_g]; exact hi

end Fog

section Speed

variable {p : ℋ Port}

theorem bulk_speed (hx : (view c).has x) (hp : Ev (c.Has p)) :
    Ev ((nominal x).τ * ((c.tube p).bulk g0 ((c.tube p).back x) : ℂ) =
      (2 * speed (c.tube p) x : ℝ)) := by
  have := BeamOK.book
  have t : Ev (Temporal (tensor g0 x)) := LowBook.temporal.mono fun h => h x
  evt [(view_inside hx hp).eq, nominal_eq hx, t, (zero_fog hx).nominal] with he hg ht hgood
  rw [Duct.bulk, he, wp]
  have h : (Wave.wpOf (unpack (g0 x))).ell =
      normalizer (g0 x) • (tensor g0 x).inv := by
    rw [normalizer, invTen_unpack]
    exact ht.ell_wpOf
  rw [h, Mat.smul_mv, Pi.smul_apply, smul_eq_mul, speed, Duct.k]
  push_cast
  rw [←hg.2]
  rw [mul_left_comm (2 : ℂ) (nominal x).r, mul_div_assoc, ← mul_assoc, hgood.mul]
  ring

theorem integrand_cont (hx : (view c).has x) (hp : Ev (c.Has p)) (hf : BeamLF e f) :
    Ev (ContinuousAt (integrand (c.tube p) f) x) :=
  (integrand_cAt hx hp ((hf.band c).uc x hx 0 le_top)).mono fun h => h.continuousAt

end Speed

/-! ## Pure phases -/

section
variable [Cur]

/-- Carrier modulation, uncut duct phase on harmonics even off support. -/
def phase (c : Cell) (q : Charge) : X 4 → ℝ :=
  match q with
  | .harm p n => fun x => n * K.val * (c.tube p).phase x
  | _ => carrier.phase q

/-- The emitted physical field for charge envelope h. -/
def emit (c : Cell) (q : Charge) (h : CTenF) : CTenF :=
  fun x => cis (phase c q x) • h x

def momentum (c : Cell) (q : Charge) (x : X 4) : Four ℂ :=
  fun i => I * ν * pd i (phase c q) x

/-- PDE input (scaled jet) for the emitted field. -/
def input (c : Cell) (q : Charge) (h : CTenF) (x : X 4) : Inp ℂ :=
  (jetC (emit c q h) x).scale ν

/-- Corrected trajectory derivative. -/
def along (d : Duct) (f : LF) (n : ℤ) (h : CTenF) (x : X 4) : Ten ℂ :=
  advect d h x - (I * n * integrand d f x) • h x

/-- Prefactor in wave → transport conversion, excluding ν. -/
def rate (c : Cell) (p : Port) (n : ℤ) (x : X 4) : ℂ :=
  cis (phase c (.harm p n) x) * (2 * I * n * speed (c.tube p) x)

end

variable {p : ℋ Port} {n : ℋ ℤ}
open ER.Raw

/-! ### Harmonic calculation

Use the mixed difference from Algebra (`Fog.shift`) to replace the
LF change in the linear contribution with the flat LF change, hence
with a scalar-potential term (`shift_wave`). For the rest (nominal
linearization), undo scaling and use exact WKB to get transport
(`nominal_wave`).
-/

theorem duct_pd (hx : (view c).has x) (hp : Ev (c.Has p)) (n : ℋ ℤ) :
    Ev (∀ᶠ y in nhds x, ∀ i,
      pd i (phase c (.harm p n)) y = n * K.val * (c.tube p).cov y i) := by
  have a := view_inside hx hp
  have b := (clear hp).sound a.here
  evt [a.eq, b.pd_phase, b.phase_drift.uc 1 le_top] with he e s
  rw [he] at e s
  filter_upwards [e, s.eventually (by simp)] with y hy hs
  intro i
  change pd i (fun z => ((n : ℝ) * K.val) • (c.tube p).phase z) y = _
  rw [pd_smul i (differentiableAt_const _) (hs.differentiableAt (by decide)), pd_const, hy]
  simp

theorem duct_momentum (hx : (view c).has x) (hp : Ev (c.Has p)) (n : ℋ ℤ) :
    Ev (∀ i, momentum c (.harm p n) x i = I * n * (c.tube p).cov x i) := by
  evt [duct_pd hx hp n] with h
  intro i
  rw [momentum, h.self_of_nhds i, ν_eq]
  push_cast
  have z : (K.val : ℂ) ≠ 0 := by exact_mod_cast K.pos.ne'
  field_simp

private theorem term_quad (hx : (view c).has x) (hp : Ev (c.Has p)) (n : ℋ ℤ) (f : ℋ LF) :
    Ev (-(quad ((low f x).j.g - (nominal x).j.g)
         (mv (nominal x).u (momentum c (.harm p n) x))) =
      (n : ℂ)^2 * quad (f x).1 ((c.tube p).k (tensor g0) x)) := by
  evt [nominal_eq hx, duct_momentum hx hp n] with u ξ
  have z (i) : mv (nominal x).u (momentum c (.harm p n) x) i =
      I * n * (c.tube p).k (tensor g0) x i := by
    rw [u.1, mv, Duct.k, tensor, ←invTen_unpack]
    change _ = _ * ((∑ j, unpack (invTen (g0 x)) i j * (c.tube p).cov x j : ℝ) : ℂ)
    simp only [ξ, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [quad, bil, z, low_metric, Complex.ofReal_sum, Complex.ofReal_mul,
    ← Finset.sum_neg_distrib, Finset.mul_sum, unpack]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination
    -(n : ℂ)^2 * ((f x).1 s(i, j)) * (c.tube p).k (tensor g0) x i *
      (c.tube p).k (tensor g0) x j * Complex.I_sq

private theorem shift_wave (hx : (view c).has x) (hp : Ev (c.Has p))
    (n : ℋ ℤ) (f : ℋ LF) (h : ℋ CTenF) :
    Ev ((-(quad ((low f x).j.g - (nominal x).j.g)
          (mv (nominal x).u (momentum c (.harm p n) x)))) • emit c (.harm p n) h x =
      -(ν * rate c p n x) • ((I * n * integrand (c.tube p) f x) • h x)) := by
  evt [term_quad hx hp n f, (speed_mag hx hp).lo.ne_zero] with eq hs
  rw [eq, emit, smul_smul, smul_smul]
  congr 1
  rw [ν_eq, rate, integrand]
  push_cast
  have z : (K.val : ℂ) ≠ 0 := by exact_mod_cast K.pos.ne'
  have t : (speed (c.tube p) x : ℂ) ≠ 0 := by exact_mod_cast hs
  field_simp
  simp only [Complex.I_sq, mul_neg_one, neg_neg]

private theorem lin_op (hx : (view c).has x) {h : ℋ CTenF} (hh : Ev (CAt 2 h x)) :
    Ev ((nominal x).lin ((jetC h x).scale ν) = (ν^2 * (nominal x).τ) • L0 h x) := by
  evt [nominal_eq hx, linear_jet hh] with u eq
  unfold bgInv bgNorm at eq
  refine (medium_lin (baseInp x) _).trans (congrArg (_ • ·) ?_)
  rw [←u.1, ←u.2] at eq
  exact eq

private theorem wkb (hx : (view c).has x) (hp : Ev (c.Has p))
    {h : ℋ CTenF} (hh : Ev (CAt 2 h x)) (n : ℋ ℤ) :
    Ev (L0 (emit c (.harm p n) h) x = cis (phase c (.harm p n) x) • (L0 h x +
      (I * ((n * K.val : ℝ) : ℂ) * (c.tube p).bulk g0 ((c.tube p).back x)) •
        advect (c.tube p) h x)) := by
  have a := view_inside hx hp
  evt [a.eq, (delivery hp).wkb a.here .red, hh] with eq law hh
  rw [eq] at law
  unfold emit phase cis
  simp only [Complex.ofReal_mul (n * K.val), ←mul_assoc]
  exact law h (n*K.val) hh

private theorem nominal_wave (hx : (view c).has x) (hp : Ev (c.Has p))
    {h : ℋ CTenF} (hh : Ev (CAt 2 h x))
    (he : Ev (CAt 2 (emit c (.harm p n) h) x)) :
    Ev ((nominal x).lin (input c (.harm p n) h x) =
      cis (phase c (.harm p n) x) • (nominal x).lin ((jetC h x).scale ν) +
        (ν * rate c p n x) • advect (c.tube p) h x) := by
  evt [lin_op hx he, lin_op hx hh, wkb hx hp hh n, bulk_speed hx hp] with he hh w b
  rw [input, he, w, smul_comm, smul_add, smul_add, hh]
  congr 1
  rw [smul_smul (_ * _) (_ * _), smul_smul]
  congr 1
  push_cast at b
  rw [rate, ν_eq]
  push_cast
  have z : (K.val : ℂ) ≠ 0 := by exact_mod_cast K.pos.ne'
  linear_combination
    (K.val : ℂ)⁻¹ * cis (phase c (.harm p n) x) * I * n * b +
    (K.val : ℂ)⁻¹ * cis (phase c (.harm p n) x) * I * n *
      (nominal x).τ * (c.tube p).bulk g0 ((c.tube p).back x) * (inv_mul_cancel₀ z)

omit [Epoch] [BeamOK] in
theorem cis_mag (t : ℋ ℝ) : K.Mag 0 (cis t) := by
  apply Mag.of_norm
  have e : Ev (‖cis t‖ = 1) := by evt []; simp [cis, Complex.norm_exp]
  dominance only [e]

private theorem harmonic_core (hx : (view c).has x) (hp : Ev (c.Has p)) (hf : BeamLF e f)
    {r : ℝ} {h : ℋ CTenF} (hh : Ev (CAt 2 h x))
    (he : Ev (CAt 2 (emit c (.harm p n) h) x))
    (hj : K.Bd r ((jetC h x).scale (factor (-e))))
    (hd : Close (e-1) r (input c (.harm p n) h x)
      (plane (momentum c (.harm p n) x) (emit c (.harm p n) h x)))
    (hξ : K.Bd 0 (momentum c (.harm p n) x)) :
    K.Bd (r+2*e-2) ((low f x).lin (input c (.harm p n) h x) -
      (ν * rate c p n x) • along (c.tube p) f n h x) := by
  have s := (fog hf hx).shift hd (.pi fun i => hd.right.coord (.g i)) hξ
  have a := (fog hf hx).slow (base_bd hf.cap hx) hj
  refine (s.add (((cis_mag (phase c (.harm p n) x)).bd.smul a).mono (by price))).congr ?_
  evt [nominal_wave hx hp hh he, shift_wave hx hp n f h] with m z
  rw [z, m, along, smul_sub, neg_smul]
  unfold nominal
  abel

/-! ### Modes -/

variable {q : ℋ Charge}

def Interference (q : ℋ Charge) : Prop :=
  ∃ v : ℋ Vertex, ∃ w : ℋ Far.Word, Ev (q = .mixed v w)

/-- Only non-low pulses considered. -/
structure Kind (c : ℋ Cell) (q : ℋ Charge) : Prop where
  listed : Mem q
  cases : Interference q ∨
    ∃ p : ℋ Port, ∃ n : ℋ ℤ, Ev (c.Has p) ∧ Tone n ∧ Ev (q = .harm p n)

theorem Kind.harm (hp : Ev (c.Has p)) (hn : Tone n) : Kind c (.harm p n) :=
  ⟨hn.mem_harm (by evt [cellNet, hp]; exact hp.out), Or.inr ⟨p, n, hp, hn, .all rfl⟩⟩

theorem germ (hx : (view c).has x) (hk : Kind c q) (ho : On q x) :
    Ev (phase c q =ᶠ[nhds x] carrier.phase q) := by
  rcases hk.cases with ⟨v, w, e⟩ | ⟨p, n, _, _, e⟩
  · evt [e]; rw [e]; exact .rfl
  · evt [e, (charge hx).phase (On.congr ho e)] with e h
    rw [e]
    simpa only [phase, mul_assoc] using h.symm

omit [BeamOK] in
theorem tone_complex (hn : Tone n) : K.Mag 0 (n : ℋ ℂ) := by
  simpa using (show K.Mag 0 (Complex.ofReal n) from by dominance only [hn.mag])

/-- Sharp phase estimates. -/
structure Eikonal (e : ℝ) (c : ℋ Cell) (q : ℋ Charge) (x : ℋ (X 4)) : Prop where
  smooth : UCAt ⊤ (phase c q) x
  grad (i : Fin 4) : K.Sym e 1 (pd i (phase c q)) x

theorem duct_eikonal (hx : (view c).has x) (he : BeamCap e)
    (hp : Ev (c.Has p)) (hn : Tone n) : Eikonal e c (.harm p n) x := by
  have a := view_inside hx hp
  have b := ((clear hp).sound a.here).phase_drift
  have b' : K.Wander z (-z) (c.tube p).phase x :=
    ⟨fun n hn => by evt [a.eq, b.uc n hn] with e h; rwa [e] at h,
      fun w hw h m => (b.bound w hw h m).congr (by evt [a.eq] with e; rw [e])⟩
  have bd : K.Bd 1 (n * K.val) := by
    simpa using hn.mag.bd.mul (K.pow_mag 1).bd
  have t := b'.ksmul bd
  refine ⟨t.uc, fun i => ?_⟩
  have : Ladder := inferInstance
  exact ((t.kpd i).kmono (by price)).kcost (by price only [he.eps])

theorem eikonal (hx : (view c).has x) (he : BeamCap e) (hk : Kind c q)
    (ho : On q x) : Eikonal e c q x := by
  have g := germ hx hk ho
  refine ⟨((view_carrier c).phase _ ho.mem _ hx).congr g, fun i => ?_⟩
  have h : K.Sym eps0 1 (pd i (carrier.phase q)) x := by
    simp only [Scale.Sym, Real.rpow_one]
    exact ((view_carrier c).grad _ _ hx ho).apply i
  refine (h.kcost he.eps).congr ?_
  evt [g]
  exact g.eventuallyEq_nhds.mono fun _ h => pd_congr i h

theorem wave_sym (hx : (view c).has x) (hk : Kind c q) :
    K.Sym 2 0 (fun y => cis (phase c q y)) x := by
  rcases hk.cases with ⟨v, w, t⟩ | ⟨p, n, hp, hn, t⟩
  · have a : K.Sym 1.01 0 (carrier.wave q) x :=
      (View.band_zero_bare (by norm_num)).mp ((view_carrier c).wave_global hk.listed) x hx
    refine (a.kcost (by norm_num)).congr ?_
    evt [t]; rw [t]; exact .rfl
  · have h := duct_eikonal hx .min hp hn
    have a : K.Sym 2 0 (fun y => cis (phase c (.harm p n) y)) x := by
      simp only [Scale.Sym, Real.rpow_zero]
      refine View.CarrierOK.cis_sym h.smooth fun i => ?_
      exact ((h.grad i).kcost (.trans BeamCap.min.one (by norm_num))).kmono (by norm_num)
    exact a.congr (by evt [t]; rw [t])

variable {h : ℋ CTenF} {r : ℝ}

theorem emit_sym (hx : (view c).has x) (hk : Kind c q) (he : BeamCap e) (hh : K.Sym e r h x) :
    K.Sym 2 r (emit c q h) x :=
  ((wave_sym hx hk).ksmul (hh.kcost (by price only [he.one]))).kmono (by price)

/-! ### Plane accuracy -/

section
omit [BeamOK]

theorem Eikonal.active (h : Eikonal e c q x) : K.Bd 0 (momentum c q x) := by
  unfold momentum
  refine .pi fun i => ?_
  dominance only [ν_mag, (h.grad i).kval]

omit [Epoch] in
theorem jet_cost (hh : K.Sym e r h x) {s : ℝ} {κ : ℋ ℂ} (hk : K.Bd s κ)
    {t : ℝ} (ht : r ≤ t) (ht' : r + 2*(s+e) ≤ t) :
    K.Bd t ((jetC h x).scale κ) := by
  refine .pi ?_
  rintro (i | ⟨i, k⟩ | ⟨i, j, k⟩ | i) <;> simp only [Inp.scale, jetC, Inp.mk, IdI.weight,
    pow_zero, pow_one, one_mul, Pi.zero_apply, mul_zero]
  · exact (hh.kval.coord _).mono ht
  · exact (hk.mul ((hh.kpd _).kval.coord _)).mono (by price)
  · exact ((hk.pow 2).mul (((hh.kpd _).kpd _).kval.coord _)).mono (by price)
  · exact .zero

open Fourth

private theorem pd_price (hh : K.Sym e r h x) (m : Eikonal e c q x) (i : Fin 4) :
    K.Bd (r+(e-1)) (ν • pd i (emit c q h) x - momentum c q x i • emit c q h x) := by
  refine ((ν_mag.bd.smul ((cis_mag (phase c q x)).bd.smul (hh.kpd i).kval)).mono
    (by price)).congr ?_
  evt [m.smooth 1 le_top, hh.uc 1 le_top] with a b
  have h' := WKB.pd_wave 1 a b i
  unfold WKB.wave at h'
  simp only [WKB.carrier, Complex.ofReal_one, mul_one] at h'
  unfold emit momentum cis
  rw [h']
  module

private theorem pd2_price (he : e ≤ 1) (hh : K.Sym e r h x) (m : Eikonal e c q x)
    (i j : Fin 4) :
    K.Bd (r+(e-1)) (ν^2 • pds [i, j] (emit c q h) x -
      momentum c q x i • momentum c q x j • emit c q h x) := by
  have d : K.Bd (r+(e-1)) (ν^2 • cis (phase c q x) •
      (pd i (pd j h) x + (I * pd i (pd j (phase c q)) x) • h x +
        (I * pd i (phase c q) x) • pd j h x +
        (I * pd j (phase c q) x) • pd i h x)) := by
    dominance only [he, ν_mag, cis_mag (phase c q x), ((hh.kpd j).kpd i).kval,
      ((m.grad j).kpd i).kval, hh.kval, (m.grad i).kval, (m.grad j).kval,
      (hh.kpd i).kval, (hh.kpd j).kval]
  refine d.congr ?_
  evt [m.smooth 2 le_top, hh.uc 2 le_top] with a b
  have h' := WKB.pd2_wave 1 a b i j
  unfold WKB.wave at h'
  simp only [WKB.carrier, Complex.ofReal_one, mul_one] at h'
  unfold emit momentum cis
  rw [h']
  simp only [pds, List.foldr]
  module

/-- Input jet for h, matched to the plane jet to relative order e−1. -/
theorem Eikonal.plane_close (m : Eikonal e c q x) (he : e ≤ 1) (hh : K.Sym e r h x) :
    Close (e-1) r (input c q h x)
      (plane (momentum c q x) (emit c q h x)) := by
  have a : K.Bd r (emit c q h x) :=
    ((cis_mag _).bd.smul hh.kval).mono (by price)
  refine .of_right ((Close.refl 0 m.active).plane (.refl _ a)).left (by price) (.pi ?_)
  rintro (i | ⟨i, k⟩ | ⟨i, j, k⟩ | i) <;> simp only [input, Pi.sub_apply, Inp.scale, IdI.weight,
    jetC, plane, Inp.mk, pow_zero, pow_one, one_mul, Pi.zero_apply, mul_zero, sub_self]
  · exact .zero
  · exact (pd_price hh m i).coord k
  · exact (pd2_price he hh m i j).coord k
  · exact .zero

end

theorem rate_mag (hx : (view c).has x) (hp : Ev (c.Has p)) (hn : Tone n) :
    K.Mag 0 (rate c p n x) := by
  unfold rate
  dominance only [tone_complex hn, cis_mag (phase c (.harm p n) x), speed_mag hx hp]

/-- Harmonic linearized equation, to corrected transport accuracy. -/
theorem harmonic (hx : (view c).has x) (hp : Ev (c.Has p)) (hn : Tone n)
    (hf : BeamLF e f) (hh : K.Sym e r h x) :
    K.Bd (r+2*e-2) ((low f x).lin (input c (.harm p n) h x) -
      (ν * rate c p n x) • along (c.tube p) f n h x) :=
  let m := duct_eikonal hx hf.cap hp hn
  harmonic_core hx hp hf (hh.uc 2 le_top)
    ((emit_sym hx (.harm hp hn) hf.cap hh).uc 2 le_top)
    (jet_cost hh (factor_mag (-e)).bd le_rfl (by price))
    (m.plane_close hf.cap.one hh) m.active

theorem velocity (hx : (view c).has x) (hk : Kind c q) (ho : On q x) :
    Ev (∀ i, momentum c q x i = I * ν * carrier.grad q x i) := by
  evt [germ hx hk ho] with g
  intro i
  rw [momentum, pd_congr i g]; rfl

/-- Non-characteristic at order zero. -/
theorem gap (hx : (view c).has x) (hm : Interference q) (ho : On q x) :
    K.Lo 0 (quad (nominal x).u (momentum c q x)) := by
  have ξ := velocity hx ⟨ho.mem, .inl hm⟩ ho
  have a : K.Lo 2 ((tensor g0 x).inv.bil (carrier.grad q x) (carrier.grad q x)) := by
    obtain ⟨v, w, t⟩ := hm
    exact ((charge hx).gap (On.congr ho t)).congr (by evt [t]; rw [t])
  have b : K.Lo 0 ((I * ν)^2 *
      ((tensor g0 x).inv.bil (carrier.grad q x) (carrier.grad q x))) := by
    dominance only [a, ν_mag]
  refine b.congr ?_
  evt [ξ, nominal_eq hx] with ξ u
  rw [tensor, ←invTen_unpack, u.1]
  simp only [Mat.bil, quad, bil, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, unpack, ξ]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Modes, in the large -/

/-- A pure-charge face. -/
structure Mode (e : ℝ) (c : ℋ Cell) (q : ℋ Charge) (h : ℋ CTenF) : Prop where
  freq : BeamCap e
  kind : Kind c q
  cap : (view c).Cap e h
  silent {x : ℋ (X 4)} : (view c).has x → ¬ On q x → ∀ r, K.Sym e r h x

namespace Mode

variable (m : Mode e c q h)

include m

omit [BeamOK] in
theorem crude : ∃ r, ∀ x : ℋ (X 4), (view c).has x → K.Sym e r h x :=
  let ⟨r, h⟩ := m.cap
  ⟨r, View.Band.bare_sym (d := view c) h m.freq.pos.le⟩

theorem emit_cap : (view c).Cap 2 (emit c q h) := by
  obtain ⟨r, g⟩ := m.crude
  refine ⟨r, (View.band_zero_bare (d := view c) (by norm_num)).mpr ?_⟩
  exact fun x hx => emit_sym hx m.kind m.freq (g x hx)

theorem quiet (hx : (view c).has x) (ho : ¬ On q x) :
    K.Negl (input c q h x) :=
  fun r => jet_cost (emit_sym hx m.kind m.freq (m.silent hx ho (r-2))) ν_mag.bd
    (by price) (by price)

/-- Upgrade a value bound on the width-ball by interpolation. -/
theorem price_local (hx : (view c).has x)
    (b : ∀ y : ℋ (X 4), (view c).has y → K.Bd (-a) (y-x) → K.Bd r (h y)) :
    K.Sym e r h x := by
  let d := (view c).restrict (fun y => K.Bd (-a) (y-x))
  have g : d.Reg e := by
    have : Ladder := inferInstance
    refine (reg_of_ball d a ?_).mono (by price only [m.freq.eps])
    exact fun y z hy hz => ⟨⟨view_ball hy.1 hz, by simpa using hz.add hy.2⟩, .refl⟩
  refine View.Band.bare_sym (d := d) (g.renew_bd (m.cap.restrict View.restrict_sub) ?_)
    m.freq.pos.le x ⟨hx, by simpa using Bd.zero⟩
  intro y hy
  exact (b y hy.1 hy.2).dom.congr_right (.all (one_mul _).symm)

end Mode

/-! ## Transport

We use an exact variation-of-constants formula on rays. The estimates
have to track *local* time gain as we propagate, even in an error term
that will be absorbed by bootstrap.
-/

open scoped Matrix Matrix.Norms.Elementwise
open Filter MeasureTheory

section Gain

/-- Local gain exponent from start. -/
def elapsed (c : ℋ Cell) (x : ℋ (X 4)) : ℝ :=
  Classical.epsilon fun r => K.Mag r (Real.exp (x 0 - c.lo))

theorem elapsed_bounds (hx : (view c).has x) :
    K.Mag (elapsed c x) (Real.exp (x 0 - c.lo)) ∧
    0 ≤ elapsed c x ∧ elapsed c x ≤ duration c := by
  have b : K.Bd (duration c) (Real.exp (x 0 - c.lo)) :=
    (((show K.Bd 0 _ from view_hi hx).mul (duration_mag (view_ok hx)).bd).mono (by price)).congr
      (by evt []; rw [←Real.exp_add, sub_add_sub_cancel])
  have l : K.Lo 0 (Real.exp (x 0 - c.lo)) := by
    have u := (show K.Bd 0 _ from view_lo hx)
    simpa [←Real.exp_neg] using u.inv (.all (Real.exp_ne_zero _))
  have m : K.Mag (elapsed c x) _ := Classical.epsilon_spec (b.modt.mag l.not_negl)
  exact ⟨m, l.le m.bd, m.lo.le b⟩

omit [Epoch] [BeamOK] in
theorem mag_shift {s t b : ℋ ℝ} {r : ℝ}
    (h : K.Mag r (Real.exp (s-b))) (C : ℝ) (he : Ev (|s-t| ≤ C)) :
    K.Mag r (Real.exp (t-b)) := by
  have d : K.Bd 0 (Real.exp (s-t)) := By.of_bdd C (by evt [he]; exact le_trans (le_abs_self _) he)
  have l : K.Lo 0 (Real.exp (t-s)) := by
    simpa [← Real.exp_neg] using d.inv (.all (Real.exp_ne_zero _))
  have m : K.Mag 0 (Real.exp (t-s)) :=
    ⟨By.of_bdd C (by evt [he]; rw [abs_sub_comm] at he; exact le_trans (le_abs_self _) he), l⟩
  simpa [←Real.exp_add] using m.mul h

theorem elapsed_local (hx : (view c).has x)
    {y : ℋ (X 4)} (hy : (view c).has y) (hd : K.Bd (-a) (y-x)) :
    elapsed c x = elapsed c y :=
  (elapsed_bounds hx).1.unique (mag_shift (elapsed_bounds hy).1 1
    ((lt_one (neg_lt_zero.mpr a_pos) (hd.coord 0)).mono fun h => h.le))

end Gain

/-! ### Ray geometry -/

variable {t s v : ℋ ℝ} {y : ℋ (X 3)}

/-- Passage on ray y (here, within the width), stopping at clock t and
additionally transporting to a nearby reference clock v. -/
structure Stop (c : ℋ Cell) (p : ℋ Port) (y : ℋ (X 3)) (t v : ℋ ℝ) : Prop
    extends Passage c p t y where
  width : K.Bd (-a) y
  end_here : Duct.Here (c.tube p) (X.cons v y)
  close : Ev (|v-t| ≤ cutWidth)

private theorem clock_mag (o : Passage c p t y) :
    K.Mag (elapsed c (c.spot p t y)) (Real.exp (t-c.lo)) :=
  mag_shift (elapsed_bounds o.at_view).1 1 (o.clock_gap.mono fun h => h.le)

theorem ray_actual (hp : Ev (c.Has p)) (hx : (view c).has x)
    (hy : K.Bd (-a) ((c.tube p).labels x)) :
    Stop c p ((c.tube p).labels x) ((c.tube p).time x) ((c.tube p).time x) ∧
    Ev (x = c.spot p ((c.tube p).time x) ((c.tube p).labels x)) :=
  let o : Passage _ _ _ _ := ⟨hp, view_window hx hp, opening_a hy⟩
  ⟨⟨o, hy, o.here, by evt []; simpa using cut_pos.le⟩, spot_actual hp hx⟩

omit [BeamOK] in
private theorem cut_tiny : Ev (cutWidth < 0.5) := by
  have h : K.Lo 0 (0.5 : ℋ ℝ) := by dominance
  have he := cut_mag.bd.ev_lt h (by price only [a_pos])
  evt [he]; price

namespace Stop

variable (o : Stop c p y t v)
include o

theorem center_here : Duct.Here (c.tube p) (X.cons c.center y) :=
  (has_inCut o.port).here_ref o.op.bd'

private theorem sail_bd (hs : Duct.Here (c.tube p) (X.cons s y))
    (hm : K.Mag r (Real.exp (s - c.lo))) (hf : Ev (s ≤ v + 2)) :
    K.Bd (2*z + (elapsed c (c.spot p t y) - r)) (sailMap (c.tube p) s v y) := by
  have m := mag_shift (clock_mag o.toPassage) 1 (t := v) (by evt [o.close, cut_small]; price)
  apply (sail_pin (delivery o.port) hs o.end_here (radius_z o.port) hf le_rfl _).bd
  simpa [←Real.exp_sub] using (m.div hm).bd

theorem leg (hs : Shorter c t s) :
    K.Bd (2*z + (elapsed c (c.spot p t y) - elapsed c (c.spot p s y)))
      (sailMap (c.tube p) s v y) := by
  apply o.sail_bd (o.shorter hs).here (clock_mag (o.shorter hs))
  evt [o.close, cut_small, hs, o.window.during le_rfl] with hv hcut hs ht
  rcases Set.mem_uIcc.mp hs with hs | hs <;> price [ht.1]

theorem center :
    K.Bd (2*z + elapsed c (c.spot p t y)) (sailMap (c.tube p) c.center v y) := by
  have e : Ev (|c.lo - c.center| ≤ cutWidth) := by
    evt []; rw [abs_sub_comm]; exact inCut_close c p
  have m : K.Mag 0 (Real.exp (c.center - c.lo)) := by
    refine mag_shift (s := c.lo) ?_ 1 (by evt [e, cut_small]; price)
    simp only [sub_self, Real.exp_zero]
    dominance only
  refine (o.sail_bd o.center_here m ?_).mono (by price)
  evt [o.close, cut_tiny, e, o.window.during le_rfl] with hv hc he ht
  price [ht.1]

end Stop

/-! ### Variation of constants -/

section
variable [Cur]

def rotation (c : Cell) (p : Port) (f : LF) (n : ℤ) (y : X 3) (t s : ℝ) :=
  cis (n * shift (c.tube p) f s t y)

/-- The exact integrand when propagating to time t (reference v). -/
def kernel (c : Cell) (p : Port) (f : LF) (n : ℤ) (h : CTenF)
    (y : X 3) (t v s : ℝ) : Ten ℂ :=
  rotation c p f n y t s •
    (sailMap (c.tube p) s v y *ᵥ along (c.tube p) f n h (c.spot p s y))

/-- Free term from virtual input (local label profile). -/
def free (c : Cell) (p : Port) (f : LF) (n : ℤ)
    (u : Profile) (y : X 3) (t v : ℝ) :=
  rotation c p f n y t c.lo • (sailMap (c.tube p) c.center v y *ᵥ u (toLocal p c.vertex y))
end

private theorem along_cont (hx : (view c).has x) (hp : Ev (c.Has p))
    (hf : BeamLF e f) (hh : Ev (CAt 1 h x)) (n : ℋ ℤ) :
    Ev (ContinuousAt (along (c.tube p) f n h) x) := by
  have d := view_inside hx hp
  have b := (clear hp).sound d.here
  have : Ladder := inferInstance
  have g := (delivery hp).gen_sym d.here (by price) le_rfl b .red
  evt [hh, d.eq, b.back 0 le_top, b.emb 1 le_top, g.uc 0 le_top, integrand_cont hx hp hf]
    with hh de db de' dg hi
  rw [de] at db
  have hg : ContinuousAt (helm (c.tube p)) ((c.tube p).back x) :=
    dye.continuous.continuousAt.comp dg.continuousAt
  have ha : CAt 1 (h ∘ (c.tube p).emb) ((c.tube p).back x) :=
    ContDiffAt.comp _ (by rw [de]; exact hh) de'
  have ht := hh.continuousAt
  have pd := (ha.pd 0 (by simp : (0 : ℕ∞) + 1 ≤ 1)).continuousAt.comp db.continuousAt
  have t := (pushV.continuous.continuousAt.comp (hg.comp db.continuousAt)).clm_apply ht
  exact (pd.sub t).sub
    ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hi)).smul ht)

private theorem point_cont (o : Passage c p s y) :
    Ev (ContinuousAt (fun s => c.spot p s y) s) := by
  evt [((clear o.port).sound o.here).emb 0 le_top] with h
  exact h.continuousAt.comp (f := fun u => X.cons u y) (cont_cons y s)

private theorem shift_deriv (o : Passage c p s y) (hf : BeamLF e f) (ht : Window c t) :
    Ev (HasDerivAt (fun a => shift (c.tube p) f a t y)
      (-integrand (c.tube p) f (c.spot p s y)) s) := by
  let g : ℋ (ℝ → ℝ) := integrand (c.tube p) f ∘ (fun s => c.spot p s y)
  have a (b : ℋ ℝ) (hb : Window c b) : Ev (ContinuousAt g b) := by
    have r : Passage c p b y := ⟨o.port, hb, o.op⟩
    evt [integrand_cont r.at_view o.port hf, point_cont r] with h k
    exact h.comp (f := fun s => c.spot p s y) k
  have i : Ev (∀ b ∈ Set.uIcc s t, ContinuousAt g b) :=
    Ev.forall_iff.mpr fun b => Ev.imp_iff.mpr fun hb => a b (o.window.uIcc ht hb)
  evt [i, o.window.localize a] with i l
  have hi : ContinuousOn g (Set.uIcc s t) := fun b hb => (i b hb).continuousWithinAt
  refine intervalIntegral.integral_hasDerivAt_left hi.intervalIntegrable ?_ l.self_of_nhds
  obtain ⟨S, hS, hSo, hs⟩ := mem_nhds_iff.mp l
  have h : ContinuousOn g S := fun _ hx => (hS hx).continuousWithinAt
  exact h.stronglyMeasurableAtFilter hSo s hs

private theorem rotation_deriv (o : Passage c p s y) (hf : BeamLF e f) (ht : Window c t) (n : ℋ ℤ) :
    Ev (HasDerivAt (rotation c p f n y t)
      (-(rotation c p f n y t s * (I * n * integrand (c.tube p) f (c.spot p s y)))) s) := by
  evt [shift_deriv o hf ht] with h
  have a := ((h.const_mul (n : ℝ)).ofReal_comp.const_mul I).cexp
  unfold rotation cis
  convert a using 1
  push_cast
  ring

private def evolved [Cur] (c : Cell) (p : Port) (f : LF) (n : ℤ) (h : CTenF)
    (y : X 3) (t v s : ℝ) :=
  rotation c p f n y t s • (sailMap (c.tube p) s v y *ᵥ h (c.spot p s y))

private theorem kernel_deriv (o : Stop c p y t v) (hf : BeamLF e f)
    (hs : Shorter c t s) (hh : Ev (CAt 1 h (c.spot p s y))) (n : ℋ ℤ) :
    Ev (HasDerivAt (evolved c p f n h y t v) (kernel c p f n h y t v s) s ∧
      ContinuousAt (kernel c p f n h y t v) s) := by
  have a := o.shorter hs
  evt [rotation_deriv a hf o.window n, sail_start_deriv (delivery o.port) a.here o.end_here,
    a.ray_diff hh, point_cont a, along_cont a.at_view o.port hf hh n] with r b u x g
  refine ⟨?_, r.continuousAt.smul
    ((pushV.continuous.continuousAt.comp b.continuousAt).clm_apply
      (g.comp (f := fun s => c.spot p s y) x))⟩
  have d := r.smul (mv_deriv b u)
  convert! d using 1
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, neg_add_cancel_left,
    kernel, along, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul,
    neg_smul, sub_eq_add_neg]

/-! ### Harmonic signal estimates

Work with an envelope `Mode` with incoming trace. Use the *actual*
corrected trajectory derivative `along` as forcing in
variation of constants. Later we'll also have control on the linear
part of the residual to exploit through the `harmonic` estimate.
-/

/-- A harmonic pulse with a given virtual incoming trace. -/
structure Signal (e : ℝ) (c : ℋ Cell) (p : ℋ Port) (n : ℋ ℤ)
    (f : ℋ LF) (h : ℋ CTenF) (u : ℋ Profile) : Prop
    extends Mode e c (.harm p n) h where
  port : Ev (c.Has p)
  tone : Tone n
  lf : BeamLF e f
  initial {y : ℋ (X 3)} : K.Bd (-a) y →
    K.Negl (sailMap (c.tube p) c.lo c.center y *ᵥ h (c.spot p c.lo y) - u (toLocal p c.vertex y))

namespace Signal

variable {u : ℋ Profile} (g : Signal e c p n f h u)
include g

/-- Variation of constants. -/
theorem formula (o : Stop c p y t v) :
    Ev (ContinuousOn (kernel c p f n h y t v) (Set.uIcc c.lo t)) ∧
    K.Negl (sailMap (c.tube p) t v y *ᵥ h (c.spot p t y) -
      free c p f n u y t v - ∫ s in c.lo..t, kernel c p f n h y t v s) := by
  have a : Ev (∀ s ∈ Set.uIcc c.lo t,
      HasDerivAt (evolved c p f n h y t v) (kernel c p f n h y t v s) s ∧
      ContinuousAt (kernel c p f n h y t v) s) := by
    obtain ⟨_, h⟩ := g.crude
    exact Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs =>
      kernel_deriv o g.lf hs ((h _ (o.shorter hs).at_view).uc 1 le_top) n
  have b : Ev (ContinuousOn (kernel c p f n h y t v) (Set.uIcc c.lo t)) := by
    evt [a]
    exact fun _ hs => (a _ hs).2.continuousWithinAt
  have m : K.Mag 0 (rotation c p f n y t c.lo) := cis_mag _
  refine ⟨b, fun r =>
    ((m.bd.smul (negl_mv o.center (g.initial o.width) r)).mono (by price)).congr ?_⟩
  evt [a, b, sail_mul (delivery g.port) o.start.here o.center_here o.end_here] with a b e
  have h1 : rotation c p f n y t t = 1 := by simp [rotation, shift, cis]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, e,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => (a s hs).1) b.intervalIntegrable,
    evolved, h1, one_smul, evolved, free, smul_sub]
  abel

end Signal

/-! ### Propagation bootstrap -/

/-- Field size, relative to the local time gain. -/
def Costs (c : ℋ Cell) (h : ℋ CTenF) (r : ℝ) : Prop :=
  ∀ x : ℋ (X 4), (view c).has x → K.Bd (r + elapsed c x) (h x)

/-- Size r for virtual data, i.e. Pays at −r. -/
abbrev Meets (u : ℋ Profile) (r : ℝ) : Prop :=
  ∀ y : ℋ (X 3), K.Bd r (u y)

variable {d : ℝ}

theorem Mode.price (m : Mode e c q h) (b : Costs c h r) (hx : (view c).has x) :
    K.Sym e (r + elapsed c x) h x := by
  apply m.price_local hx
  intro y hy hd
  rw [elapsed_local hx hy hd]
  exact b y hy

namespace Signal

variable {u : ℋ Profile} (g : Signal e c p n f h u)
include g

theorem reach (o : Stop c p y t v) (b : Costs c (along (c.tube p) f n h) r) :
    K.Bd (r + 2*z + elapsed c (c.spot p t y))
      (sailMap (c.tube p) t v y *ᵥ h (c.spot p t y) - free c p f n u y t v) := by
  refine (((g.formula o).2 _).add ?_).congr (.all (sub_add_cancel ..))
  rw [← zero_add (r + 2*z + _)]
  apply o.length.intervalIntegral
  intro s hs
  have m : K.Mag 0 (rotation c p f n y t s) := cis_mag _
  exact (m.bd.smul (bd_mv (o.leg hs) (b _ (o.shorter hs).at_view))).mono (by linarith only)

theorem gross (o : Stop c p y t v) (hu : Meets u d) (b : Costs c (along (c.tube p) f n h) d) :
    K.Bd (d + 2*z + elapsed c (c.spot p t y)) (sailMap (c.tube p) t v y *ᵥ h (c.spot p t y)) := by
  refine ((g.reach o b).add ?_).congr (.all (sub_add_cancel ..))
  exact ((cis_mag _).bd.smul (bd_mv o.center (hu _))).mono (by price)

theorem from_along (hu : Meets u d) (b : Costs c (along (c.tube p) f n h) d) :
    Costs c h (d + 2*z) := by
  intro x hx
  by_cases ho : On (.harm p n) x
  · obtain ⟨o, eq⟩ := ray_actual g.port hx ((charge hx).harmonic.mp ho).2.2.1
    rw [elapsed_local hx o.at_view (.congr .zero (by evt [eq]; rw [←eq]; simp))]
    refine (g.gross o hu b).congr ?_
    evt [eq, sail_self (delivery g.port) o.here] with e m
    rw [m, Matrix.one_mulVec, ←e]
  · exact (g.silent hx ho _).kval

end Signal

/-- Control on the linear part of the residual (later given by
forcing from lower faces). Order d−1 can fund propagation at
order d, since contribution of `along` has prefactor of size −1. -/
def Forces (c : ℋ Cell) (p : ℋ Port) (n : ℋ ℤ)
    (f : ℋ LF) (h : ℋ CTenF) (r : ℝ) : Prop :=
  Costs c (fun x => (low f x).lin (input c (.harm p n) h x)) r

namespace Signal

variable {u : ℋ Profile} (g : Signal e c p n f h u)
include g

theorem along_cost (hf : Forces c p n f h (d-1)) (b : Costs c h r) (hd : r+2*e-1 ≤ d) :
    Costs c (along (c.tube p) f n h) d := by
  intro x hx
  have s : K.Bd (d-1 + elapsed c x) ((ν * rate c p n x) • along (c.tube p) f n h x) := by
    have m := harmonic hx g.port g.tone g.lf (g.price b hx)
    exact ((hf x hx).sub (m.mono (by linarith only [hd]))).congr (.all (sub_sub_cancel ..))
  have m := (ν_mag.mul (rate_mag hx g.port g.tone)).lo
  exact ((m.inv.smul s).mono (by linarith only)).congr
    (m.ne_zero.mono fun h => inv_smul_smul₀ h _)

/-- Propagate: for virtual data at d and linear residual at d−1,
field meets budget d (+small loss) plus local time gain. Bootstrap
starting from a crude exponent: given the budget at r+.5,
`along_cost` funds `from_along` at r (for r ≥ d). -/
theorem budget (hu : Meets u d) (hf : Forces c p n f h (d-1)) :
    Costs c h (d+2*z) := by
  have : Ladder := inferInstance
  obtain ⟨u₀, init⟩ := g.crude
  refine arch_back (fun r => Costs c h (r+2*z)) (d := 0.5) (by norm_num) u₀ ?_ ?_
  · intro r hr x hx
    have h₀ : r ≤ r + 2*z := by price
    exact (init x hx).kval.mono ((hr.trans h₀).trans
      (le_add_of_nonneg_right (elapsed_bounds hx).2.1))
  · intro r hr b
    exact g.from_along (fun y => (hu y).mono hr)
      (g.along_cost (fun x hx => (hf x hx).mono (by gcongr)) b (by price only [g.freq.2]))

theorem paid (o : Stop c p y t v) (hu : Meets u d) (hf : Forces c p n f h (d-1)) :
    K.Bd (d+2*z+duration c) (sailMap (c.tube p) t v y *ᵥ h (c.spot p t y)) := by
  have : Ladder := inferInstance
  exact (g.gross o hu (g.along_cost hf (g.budget hu hf) (by price only [g.freq.2]))).mono
    (by gcongr; exact (elapsed_bounds o.at_view).2.2)

end Signal

/-- Wave with zero linear residual in powers. -/
structure Solo (e : ℝ) (c : ℋ Cell) (p : ℋ Port) (n : ℋ ℤ)
    (f : ℋ LF) (h : ℋ CTenF) (u : ℋ Profile) : Prop
    extends Signal e c p n f h u where
  forces (d : ℝ) : Forces c p n f h d

namespace Solo

variable {u : ℋ Profile} (g : Solo e c p n f h u)
include g

/-- With no forcing, envelope is free propagation up to an error. -/
theorem principal (o : Stop c p y t v) (hu : Meets u d) :
    K.Bd (d + duration c + 2*e - 0.995)
      (sailMap (c.tube p) t v y *ᵥ h (c.spot p t y) - free c p f n u y t v) := by
  refine (g.reach o (g.along_cost (g.forces _) (g.budget hu (g.forces _)) le_rfl)).mono ?_
  have : Ladder := inferInstance
  price only [(elapsed_bounds o.at_view).2.2]

theorem field (hu : Meets u d) (hx : (view c).has x)
    (hy : K.Bd (-a) ((c.tube p).labels x)) :
    K.Bd (d + duration c + 2*e - 0.995)
      (h x - free c p f n u ((c.tube p).labels x) ((c.tube p).time x) ((c.tube p).time x)) := by
  obtain ⟨o, hx⟩ := ray_actual g.port hx hy
  refine (g.principal o hu).congr ?_
  evt [hx, sail_self (delivery o.port) o.here] with h m
  rw [m, Matrix.one_mulVec, ←h]

end Solo

/-! ### Cuts -/

variable {u : ℋ Profile}

def exitY [Cur] (c : Cell) (p : Port) (y : X 3) :=
  toLocal p (c.outCut p).vertex y

private theorem exitVertex (hp : Ev (c.Has p)) :
    Ev (board.AtVertex (c.outCut p).vertex p) := by
  evt [(has_outCut hp).vertex] with h
  rwa [(outCut_eqs _ _).1] at h

theorem last_stop (hp : Ev (c.Has p)) (hy : K.Bd (-a) y) :
    Stop c p y c.hi (c.outCut p).ref := by
  have r : Passage c p c.hi y := ⟨hp, window_end (ok_of_has hp), opening_a hy⟩
  have h : Ev (|(c.outCut p).ref - c.hi| ≤ cutWidth) := by
    evt [(has_outCut hp).close] with h
    rwa [(outCut_eqs _ _).2.2] at h
  refine ⟨r, hy, (duct_bounds hp).here ?_ r.op.bd', h⟩
  evt [r.window.during le_rfl, h] with t h
  unfold During at *
  price [cut_pos]

/-- Virtual outgoing trace. -/
def Records (c : ℋ Cell) (p : ℋ Port) (h : ℋ CTenF) (u : ℋ Profile) : Prop :=
  ∀ y : ℋ (X 3), K.Bd (-a) y →
    K.Negl (u (exitY c p y) - sailMap (c.tube p) c.hi (c.outCut p).ref y *ᵥ h (c.spot p c.hi y))

variable {b : ℋ Addr} {z' : ℋ Entry}

theorem records (hp : Ev (c.Has (c.port b))) (hn : Tone n)
    (ho : K.Similar (c.give z' b n) u) :
    Records c (c.port b) (z' (.harm (c.port b) n)) u := by
  intro y hy
  have hv := exitVertex hp
  have hb : K.Bd 0 (exitY c (c.port b) y) := (toLocal_bd hv le_rfl hy).mono (by price)
  have k := has_outCut hp
  refine (ho.symm (exitY c (c.port b) y)).congr ?_
  evt [k.grab hn hb, k.tube, from_to hv] with h t e
  rw [Pi.sub_apply, give_grab, h, RayCut.point, t, (outCut_eqs _ _).1, (outCut_eqs _ _).2.2,
    exitY, e]
  rfl

theorem signal (hp : Ev (c.Has (c.port b))) (hn : Tone n) (hf : BeamLF e f)
    (hm : Mode e c (.harm (c.port b) n) (z' (.harm (c.port b) n)))
    (hi : K.Similar (c.take z' b n) u) :
    Signal e c (c.port b) n f (z' (.harm (c.port b) n)) u := by
  refine ⟨hm, hp, hn, hf, fun {y} hy => ?_⟩
  have k := has_inCut hp
  have hv : Ev (board.AtVertex c.vertex (c.port b)) := k.vertex
  have hb := (toLocal_bd hv le_rfl hy).mono (by price : -a + a ≤ 0)
  refine (hi (toLocal (c.port b) c.vertex y)).congr ?_
  evt [k.grab hn hb, k.tube, from_to hv] with h t e
  rw [Pi.sub_apply, take_grab, h, RayCut.point, t, inCut]
  dsimp; rw [e]; rfl

/-- The propagation estimate upgrades outgoing trace bounds from crude
rapidity to rapidity at propagated order. -/
theorem Records.rapid {w : ℋ Profile} (ho : Records c p h w)
    (g : Signal e c p n f h u) (hu : Meets u d)
    (hf : Forces c p n f h (d-1)) (hw : K.Rapid (e-a) r w) :
    K.Rapid (e-a) (-(d+2*z+duration c)) w := by
  apply hw.renew
  intro Y
  rw [neg_neg]
  by_cases hy : K.Bd 0 Y
  · let y : ℋ (X 3) := fromLocal p (c.outCut p).vertex Y
    have hv := exitVertex g.port
    have hy' : K.Bd (-a) y := by simpa using fromLocal_bd hv le_rfl hy
    refine ((ho _ hy' _).add (g.paid (last_stop g.port hy') hu hf)).congr ?_
    evt [to_from hv] with h
    rw [sub_add_cancel, exitY]
    dsimp [y]; rw [h]
  · exact hw.support Y hy _

/-- Wrap up homogeneous propagation in terms of cell pass and response. -/
theorem Solo.carry (g : Solo e c (c.port b) n f h u)
    (hu : K.Pays d u) (ho : Records c (c.port b) h (c.pass f b n u))
    (hw : K.Rapid (e-a) r (c.pass f b n u))
    (he : ∀ x : ℋ (X 4), (view c).has x → K.Negl (c.response f b n u x - h x)) :
    Carry c b n e d f u := by
  have m : Meets u (-d) := hu
  have : Ladder := inferInstance
  constructor
  · intro x hx hy
    exact ((he x hx _).add ((g.field m hx hy).mono (by price))).congr
      (.all (sub_add_sub_cancel ..))
  · exact (ho.rapid g.toSignal m (g.forces _) hw).mono le_rfl (by price)
  · intro y hy
    exact ((ho y hy _).add ((g.principal (last_stop g.port hy) m).mono (by price))).congr
      (.all (sub_add_sub_cancel ..))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.Derivation

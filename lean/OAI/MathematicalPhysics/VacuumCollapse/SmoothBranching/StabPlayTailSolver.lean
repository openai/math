module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayTailAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.RetAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# The retarded optics solver

Cf. V.H5. We solve incoming-lane equations on the entire infinite tail.
Can also vary the equations to first order; hence also solving the
linearization, needed for the tests on the tangent map.

* `TailRun` is input data in labels. The operator approximates a model
  with rate `R` on the tail. The base phase `φ` is already eikonal and
  in ray labels (no spatial drift). We get to prescribe a leading
  asymptotic two-column matrix `J`.
* `phase` and `shift`: tangent eikonal and advection-invariant labels;
* `ret` inverts the transport operator (unit time normalization) at
  the base, and `solve` inverts including the tangent;
* `L` is an exactly transported pair of columns asymptotic to `J`.
  `wave` transports any two-component profile via `L`.

Although only the first-order Taylor data in one parameter at 0 are
used, we represent by genuine families. Estimates use `TJetAt`: in
addition to base estimates, first parameter derivatives are bounded
(with a weight `v`, which can be growing or decaying). Equations use
`Teq`.

Exponents `μ`, `ε`, `ν` in this file are actual rates per unit of time
(i.e. factors like κ already absorbed).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Wedge
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open Ultra _root_.Set _root_.Filter Function Real WJ
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "Z" => V 4
local notation "Y" => V 3

/-! ## Retarded transport at zero spatial velocity -/

structure PastOpen (D : Set Z) : Prop where
  isOpen : IsOpen D
  past {x : Y} {s t : ℝ} (ht : tx t x ∈ D) (h : s ≤ t) : tx s x ∈ D

/-- Suitable amplitude for retarded integration when the
propagator grows like `exp (μ * (t-s))`. -/
structure Falls (B : Budget) (μ : ℝ) (a : Hy (ℝ → ℝ)) : Prop where
  pos : Ev (∀ t, 0 < a t)
  shift {s t : Hy ℝ} (h : Ev (|s - t| ≤ 1)) : a s ≲[B] a t
  past : ∃ δ : ℝ, 0 < δ ∧ ∀ s t : Hy ℝ, Ev (s ≤ t) →
    a s ≲[B] exp (-(μ+δ) * (t-s)) * a t

namespace Falls

variable {B : Budget} {μ : ℝ} {a b : Hy (ℝ → ℝ)}

theorem scale (h : Falls B μ a) {c : Hy ℝ} (hc : Ev (0 < c)) :
    Falls B μ (fun t => c * a t) where
  pos := by filter_upwards [hc, h.pos] with i hi hp t using mul_pos hi (hp t)
  shift he := by ugrow [h.shift he]
  past := by
    obtain ⟨δ, hδ, hp⟩ := h.past
    exact ⟨δ, hδ, fun s t h => by ugrow [hp s t h]⟩

/-- Exponential weights, with a standard gap above the threshold. -/
theorem of_exp {p : Hy ℝ} (hp : p ≲ 1) {q : ℝ} (hq : μ < q) (h : Ev (q ≤ p)) :
    Falls B μ (fun t => exp (p*t)) where
  pos := .of_forall fun _ => exp_pos _
  shift := by
    intro s t he
    obtain ⟨C, hC⟩ := bound_one_iff.mp hp
    refine Budget.Bound.trans (y := exp C * exp (p*t)) (.of_le (.of_forall (exp_pos _).le) ?_) ?_
    · filter_upwards [he, hC] with i hi hj
      rw [← exp_add, exp_le_exp, ← sub_le_iff_le_add, ← mul_sub]
      calc p * (s - t) ≤ |p| * |s - t| := by rw [← abs_mul]; exact le_abs_self _
           _ ≤ |p| := mul_le_of_le_one_right (abs_nonneg _) hi
           _ ≤ C := hj
    · ugrow []
  past := by
    refine ⟨q - μ, by linarith, fun s t he => .of_le (.of_forall (exp_pos _).le) ?_⟩
    filter_upwards [h, he] with i hi he
    rw [← exp_add, exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr he)]

theorem exponential {p : ℝ} (hp : μ < p) : Falls B μ (fun t => exp (p*t)) :=
  of_exp (by ugrow []) hp (.of_forall le_rfl)

theorem add (ha : Falls B μ a) (hb : Falls B μ b) :
    Falls B μ (fun t => a t + b t) := by
  have la (t : Hy ℝ) : a t ≲[B] a t + b t :=
    .of_le (ha.pos.mono fun h => (h _).le)
      (hb.pos.mono fun h => le_add_of_nonneg_right (h _).le)
  have lb (t : Hy ℝ) : b t ≲[B] a t + b t :=
    .of_le (hb.pos.mono fun h => (h _).le)
      (ha.pos.mono fun h => le_add_of_nonneg_left (h _).le)
  constructor
  · filter_upwards [ha.pos, hb.pos] with i hi hj t using add_pos (hi t) (hj t)
  · exact fun {_ t} he => ((ha.shift he).trans (la t)).add ((hb.shift he).trans (lb t))
  obtain ⟨d, hd, h⟩ := ha.past
  obtain ⟨d', hd', h'⟩ := hb.past
  refine ⟨min d d', lt_min hd hd', fun s t he => ?_⟩
  have hm {x : ℝ} (hx : min d d' ≤ x) :
      exp (-(μ+x)*(t-s)) ≲[B] exp (-(μ+min d d')*(t-s)) := by
    refine .of_le (.of_forall (exp_pos _).le) ?_
    filter_upwards [he] with i hi using exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hi))
  exact ((h s t he).trans (.mul (hm (min_le_left ..)) (la t))).add
    ((h' s t he).trans (.mul (hm (min_le_right ..)) (lb t)))

end Falls

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.AllJetAt.oneDiff {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Budget} {a : Hy ℝ} {f : Hy (X → E)} {x : Hy X}
    (h : AllJetAt B a f x) : Ev (DifferentiableAt ℝ f x) :=
  (h 1).cd.mono fun hi => hi.differentiableAt (by simp)

variable {I : Type} [Fintype I] [DecidableEq I]

attribute [local irreducible] AllJetAt ret

def onRay {E : Type*} (f : Z → E) (x : Y) : ℝ → E := fun t => f (tx t x)

/-- At each spatial label, the retarded integral for the equation with rate `A`. -/
def rayRet (A : Z → Matrix I I ℝ) (f : Z → I → ℝ) (z : Z) : I → ℝ :=
  ret (onRay A (sp z)) (onRay f (sp z)) (z 0)

def Grows (μ : ℝ) (D : Hy (Set Z)) (A : Hy (Z → Matrix I I ℝ)) : Prop :=
  ∀ (x : Hy Y) (s t : Hy ℝ), Ev (tx t x ∈ D) → Ev (s ≤ t) →
    ‖Micro.ampAlong (onRay A x) s t‖ ≲ exp (μ * (t-s))

namespace rayRet

private def interval (D : Set Z) (x : Y) := {t | tx t x ∈ D}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem contOn {D : Set Z} {f : Z → E} (h : ContinuousOn f D) (x : Y) :
    ContinuousOn (onRay f x) (interval D x) :=
  h.comp ((continuous_id.tx continuous_const).continuousOn) (fun _ => id)

private theorem ev_contOn {B : Budget} {a : Hy (Z → ℝ)} {D : Hy (Set Z)} {f : Hy (Z → E)}
    (h : ∀ z : Hy Z, Ev (z ∈ D) → AllJetAt B (a z) f z) :
    Ev (ContinuousOn f D) := by
  unfold ContinuousOn
  unfold AllJetAt at h
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  filter_upwards [((h z hz) 1).cd] with i hi using hi.continuousAt.continuousWithinAt

end

variable {B : Budget} {μ : ℝ} {D : Hy (Set Z)} {a : Hy (ℝ → ℝ)}
  {A : Hy (Z → Matrix I I ℝ)} {f : Hy (Z → I → ℝ)} {z : Hy Z}

private theorem criterion {T : Hy (Set ℝ)} {R : Hy (ℝ → Matrix I I ℝ)}
    (ha : Falls B μ a) (p : Ev (IsLowerSet T)) (c : Ev (ContinuousOn R T))
    (g : ∀ s t : Hy ℝ, Ev (t ∈ T) → Ev (s ≤ t) →
      ‖Micro.ampAlong R s t‖ ≲ exp (μ*(t-s))) :
    Retarded B T a R where
  past := p
  pos := ha.pos.mono fun h t _ => h t
  cont := c
  decay := by
    obtain ⟨δ, hδ, h⟩ := ha.past
    refine ⟨δ, hδ, fun s t ht hs => ?_⟩
    have h' : ‖Micro.ampAlong R s t‖ ≲[B] exp (μ*(t-s)) := by ugrow [g s t ht hs]
    convert h'.mul (h s t hs) using 1
    simp only [← mul_assoc, ← exp_add]
    ring_nf

variable [RetAPI]
  (p : Ev (PastOpen D)) (g : Grows μ D A)
  (j : ∀ y : Hy Z, Ev (y ∈ D) → AllJetAt B 1 A y)
  (ha : Falls B μ a)
  (hf : ∀ y : Hy Z, Ev (y ∈ D) → AllJetAt B (a (y 0)) f y)

include p g j ha hf

theorem jet (hz : Ev (z ∈ D)) : AllJetAt B (a (z 0)) (rayRet A f) z := by
  let t : Hy ℝ := z 0
  let U : Hy (Set Z) := D ∩ {y | |y 0 - t| ≤ 1}
  let d : Hy (Z → ℝ) := fun y => y 0 - t
  let w : Hy (Z → ℝ → Z) := fun y s => tx (s + d y) (sp y)
  let R : Hy (Z → ℝ → Matrix I I ℝ) := fun y s => A (w y s)
  let q : Hy (Z → ℝ → I → ℝ) := fun y s => f (w y s)
  have hU : Ev (U ∈ 𝓝 z) := by
    filter_upwards [p, hz] with i hp hz
    refine inter_mem (hp.isOpen.mem_nhds hz)
      (((continuous_apply 0).sub continuous_const).abs.continuousAt.eventually
        (ge_mem_nhds (by simp)))
  have m : Ev (∀ y ∈ U, ∀ s ∈ Iic t, w y s ∈ D) := by
    filter_upwards [p] with i hp y hy s hs
    have h : s ≤ t := hs
    exact hp.past (t := y 0) (by simpa using hy.1) (by dsimp [d]; linarith)
  have eq [UIdx] (y s) : w y s = tx (s-t) 0 + y := by
    conv_rhs => rhs; rw [← tx_sp y]
    rw [← tx_add, zero_add]
    simp only [w, d]
    congr 1; ring
  have c := ev_contOn (a := fun _ => 1) j
  have c' := ev_contOn (a := fun y => a (y 0)) hf
  have m' {y : Hy Z} (hy : Ev (y ∈ U)) {s : Hy ℝ} (hs : Ev (s ∈ Iic t)) :
      Ev (w y s ∈ D) := by
    filter_upwards [m, hy, hs] with i hi hj hk using hi _ hj _ hk
  refine (RetAPI.jet (a := a) (I := Iic t) (R := R) (f := q)
    hU ?_ ?_ ?_ ?_ t (.of_forall self_mem_Iic)).congr ?_
  · intro y hy
    refine criterion ha (.of_forall fun h h' => h.trans h') ?_ ?_
    · filter_upwards [c, m, hy] with i hi hj hk
      exact hi.comp (((continuous_id.add continuous_const).tx continuous_const).continuousOn)
        (fun _ => hj _ hk _)
    intro s u hu hs
    refine (g (sp y) (s + d y) (u + d y) (m' hy hu)
      (hs.mono fun h => by gcongr)).congr ?_ (.of_forall (by intro; rw [add_sub_add_right_eq_sub]))
    filter_upwards [c, m, hy, hu, hs] with i hi hj hk hu hs
    symm; congr 1
    exact RetAPI.amp_translate isPreconnected_Iic _ ((contOn hi _).mono
      (image_subset_iff.mpr fun _ => hj _ hk _)) (fun _ _ => rfl) (hs.trans hu) hu
  · intro y hy
    filter_upwards [c', m, hy] with i hi hj hk using
      hi.comp (((continuous_id.add continuous_const).tx continuous_const).continuousOn)
        (fun _ => hj _ hk _)
  · intro y hy s hs
    have h := j _ (m' hy hs)
    simp only [R, eq] at h ⊢
    exact h.comp_add_left _
  · intro y hy s hs
    have h := (hf _ (m' hy hs)).mono (ha.shift (t := s) (by
      simpa only [w, tx_zero, add_sub_cancel_left, d, mem_ofPred] using hy.mono fun h => h.2))
    simp only [q, eq] at h ⊢
    exact h.comp_add_left _
  · filter_upwards [c, p, hU] with i hi hp hu
    filter_upwards [hu] with y hy
    have he : t + d y = y 0 := add_sub_cancel ..
    symm
    calc _ = ret (onRay A (sp y)) (onRay f (sp y)) (t + d y) :=
             RetAPI.translate t (d y)
               ((contOn hi _).mono fun _ hs => hp.past (by simpa only [he, tx_sp] using hy.1) hs)
               (fun _ _ => rfl) (fun _ _ => rfl)
         _ = _ := by rw [he]; rfl

theorem eq (hz : Ev (z ∈ D)) :
    Ev (pd 0 (rayRet A f) z = A z *ᵥ rayRet A f z + f z) := by
  let x : Hy Y := sp z
  have r : Retarded B (interval D x) a (onRay A x) :=
    criterion ha (p.mono fun h _ _ hl ht => h.past ht hl)
      ((ev_contOn (a := fun _ => 1) j).mono fun h => contOn h _) (g x)
  have sol := (r.solve
    ((ev_contOn (a := fun y => a (y 0)) hf).mono fun h => contOn h x)
    (fun t ht => by simpa only [onRay, tx_zero] using (hf (tx t x) ht).val)).1
  filter_upwards [hz, p, (jet p g j ha hf hz).oneDiff, sol] with i hz hp hd hs
  have d : DifferentiableAt ℝ (rayRet A f) (tx (z 0) x) := by simpa [x] using hd
  have m : z 0 ∈ interval D x := by simpa [x, interval] using hz
  have o : IsOpen (interval D x) := hp.isOpen.preimage (continuous_id.tx continuous_const)
  have l := hasDerivAt_tx_left d
  simp only [rayRet, sp_tx, tx_zero] at l
  simpa only [x, onRay, tx_sp, rayRet] using l.unique ((hs _ m).hasDerivAt (o.mem_nhds m))

/-- Dually, the source estimates *improve* a priori solution estimates
with weaker falling weight. This needs no comparison of weights since
we may use both simultaneously for uniqueness. -/
theorem recover {b : Hy (ℝ → ℝ)} {u : Hy (Z → I → ℝ)}
    (hb : Falls B μ b)
    (hu : ∀ y : Hy Z, Ev (y ∈ D) → AllJetAt B (b (y 0)) u y)
    (he : Ev (∀ y ∈ D, pd 0 u y = A y *ᵥ u y + f y))
    (hz : Ev (z ∈ D)) : AllJetAt B (a (z 0)) u z := by
  apply (jet p g j ha hf hz).congr
  have eu : Ev (∀ y ∈ D, u y = rayRet A f y) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    let x : Hy Y := sp y
    have r : Retarded B (interval D x) (fun t => a t + b t) (onRay A x) :=
      criterion (ha.add hb) (p.mono fun h _ _ hl ht => h.past ht hl)
        ((ev_contOn (a := fun _ => 1) j).mono fun h => contOn h _) (g x)
    obtain ⟨sol, bd⟩ := r.solve
      ((ev_contOn (a := fun y => a (y 0)) hf).mono fun h => contOn h x)
      (fun t ht => by
        have h := (hf (tx t x) ht).val
        simp only [tx_zero] at h
        exact h.trans (.of_le (ha.pos.mono fun e => (e _).le)
          (hb.pos.mono fun e => le_add_of_nonneg_right (e _).le)))
    have solu : Ev (RetEq (interval D x) (onRay A x) (onRay f x) (onRay u x)) := by
      refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
      filter_upwards [he, ht, (hu (tx t x) ht).oneDiff] with i he ht hd
      unfold onRay
      rw [← he _ ht]
      exact (hasDerivAt_tx_left hd).hasDerivWithinAt
    have e := r.unique solu (fun t ht => by
      have h := (hu (tx t x) ht).val
      simp only [tx_zero] at h
      exact h.trans (.of_le (hb.pos.mono fun e => (e _).le)
        (ha.pos.mono fun e => le_add_of_nonneg_left (e _).le))) sol bd
    filter_upwards [e, hy] with i e hy
    simpa only [onRay, x, tx_sp, rayRet] using (e (x := y 0) (by simpa [interval, x]))
  filter_upwards [eu, p, hz] with i he hp hz
  exact eventually_of_mem (hp.isOpen.mem_nhds hz) he

end rayRet

section

variable {A : Z → Matrix I I ℝ} {f g : Z → I → ℝ} {z : Z}

open MeasureTheory in
theorem rayRet_congr (eq : ∀ s ≤ z 0, f (tx s (sp z)) = g (tx s (sp z))) :
    rayRet A f z = rayRet A g z := by
  unfold rayRet ret
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun _ hs =>
    congrArg (_ *ᵥ ·) (eq _ hs))

theorem rayRet_zero (eq : ∀ s ≤ z 0, f (tx s (sp z)) = 0) : rayRet A f z = 0 := by
  rw [rayRet_congr (g := fun _ => 0) eq]
  simp [rayRet, ret, onRay]

end

theorem Grows.zero {D : Hy (Set Z)} :
    Grows 0 D (fun _ => (0 : Matrix I I ℝ)) := by
  have m (s t : ℝ) : Micro.ampAlong (fun _ => (0 : Matrix I I ℝ)) s t = 1 :=
    Micro.ampAlong_eq (g := fun _ => 1) isPreconnected_univ continuousOn_const
      (fun u _ => by simpa only [zero_mul] using
        hasDerivWithinAt_const u _ (1 : Matrix I I ℝ)) (mem_univ _) rfl (mem_univ _)
  intro x s t _ _
  unfold onRay
  simp only [m, zero_mul, exp_zero]
  ugrow []

/-- Primitive along time, from the past. -/
def rayPrim (f : Z → ℝ) (z : Z) : ℝ :=
  rayRet (fun _ => 0) (fun y (_ : Unit) => f y) z ()

theorem rayPrim_zero {f : Z → ℝ} {z : Z} (eq : ∀ s ≤ z 0, f (tx s (sp z)) = 0) :
    rayPrim f z = 0 := by
  unfold rayPrim; rw [rayRet_zero (fun s h => funext fun _ => eq s h)]; rfl

theorem rayPrim.spec [RetAPI] {B : Budget} {D : Hy (Set Z)} {a : Hy (ℝ → ℝ)}
    {f : Hy (Z → ℝ)} {z : Hy Z}
    (p : Ev (PastOpen D)) (ha : Falls B 0 a)
    (hf : ∀ y : Hy Z, Ev (y ∈ D) → AllJetAt B (a (y 0)) f y) (hz : Ev (z ∈ D)) :
    AllJetAt B (a (z 0)) (rayPrim f) z ∧ Ev (pd 0 (rayPrim f) z = f z) := by
  have g (y : Hy Z) (hy : Ev (y ∈ D)) :
      AllJetAt B (a (y 0)) (fun z (_ : Unit) => f z) y :=
    .pi fun _ => hf y hy
  have h := rayRet.jet p .zero (fun _ _ => .zero) ha g hz
  refine ⟨h.apply (), ?_⟩
  filter_upwards [h.oneDiff, rayRet.eq p .zero (fun _ _ => .zero) ha g hz] with i hi he
  unfold rayPrim
  rw [pd_apply hi, he, Matrix.zero_mulVec, zero_add]

/-! ## The tail problem -/

/-- Input in ray labels. All curves are used only through first order at zero. -/
structure TailRun (I : Type) where
  /-- Operator. -/
  l : ℝ → Z → LC I ℝ
  /-- Base phase. -/
  φ : Z → ℝ
  /-- Rate model. -/
  R : ℝ → ℝ → Matrix I I ℝ
  /-- Pair of model solutions. -/
  J : ℝ → ℝ → Matrix I (Fin 2) ℝ
  /-- Exponent of `J`. -/
  μ : ℝ
  /-- Payoff exponent for errors. -/
  ε : ℝ
  /-- Exponent cost for tangent. -/
  ν : ℝ

namespace TailRun

-- Only some statements need both finiteness and decidability.

variable (r : TailRun I)

def M (t : ℝ) := exp (r.μ * t)
def η (t : ℝ) := exp (r.ε * t)
def v (t : ℝ) := exp (r.ν * t)

structure Good (D : Set Z) : Prop where
  openPast : PastOpen D
  above : ∃ T, ∀ z ∈ D, z 0 ≤ T
  pos : 0 < r.ε
  add_pos : 0 < r.ν + r.ε
  nice {z : Hy Z} (h : Ev (z ∈ D)) :
    Nice .base (r.v (z 0)) (r.η (z 0)) r.l (fun s y => r.R s (y 0)) z
  jet_J {z : Hy Z} (h : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.M (z 0)) r.J (z 0)
  jet_φ {z : Hy Z} (h : Ev (z ∈ D)) :
    AllJetAt .base 1 r.φ z
  lower {z : Hy Z} (h : Ev (z ∈ D)) :
    1 ≲ (r.l 0 z).tc (grad r.φ z)
  time (z) (h : z ∈ D) : pd 0 r.φ z = 0
  eik (z) (h : z ∈ D) : symb (r.l 0 z).a (grad r.φ z) = 0
  velocity (z) (h : z ∈ D) : (r.l 0 z).vel (grad r.φ z) = Pi.single 0 1
  J_eq (z) (h : z ∈ D) :
    Teq (fun s => deriv (r.J s) (z 0)) (fun s => r.R s (z 0) * r.J s (z 0))
  grows : Grows r.μ D (fun z => r.R 0 (z 0))

/-- Tangent variation of phase from the eikonal equation. -/
def dphase : Z → ℝ :=
  rayPrim (fun z => ( (r.l 0 z).tc (grad r.φ z) )⁻¹ *
    delta (fun s y => symb (r.l s y).a (grad r.φ y)) z)

def phase (s : ℝ) (z : Z) := r.φ z + s * r.dphase z
def ξ (s : ℝ) := jCov (r.phase s)
def tc (s : ℝ) (z : Z) := (r.l s z).tc (r.ξ s z).1
def vel (s : ℝ) (z : Z) := (r.l s z).vel (r.ξ s z).1
def rate (s : ℝ) (z : Z) := (r.l s z).phaseRate (r.ξ s z)

/-- Label correction, zero at base. -/
def dshift : Z → Y :=
  rayRet (fun _ => 0) (fun z => -delta (fun s y => sp (r.vel s y)) z)
def shift (s : ℝ) (z : Z) := s • r.dshift z
def label (s : ℝ) (z : Z) := sp z + r.shift s z

/-- Base retarded inverse for `∂ₜ - rate`. -/
def ret := rayRet (r.rate 0)

/-- Retard once more for the tangent. -/
def source (f : ℝ → Z → I → ℝ) (z : Z) :=
  delta f z + delta r.rate z *ᵥ r.ret (f 0) z -
    fderiv ℝ (r.ret (f 0)) z (delta r.vel z)

/-- Retarded inverse (through first order) for
`∂_vel - rate`, i.e. transport divided by tc. -/
def solve (f : ℝ → Z → I → ℝ) (s : ℝ) (z : Z) :=
  r.ret (f 0) z + s • r.ret (r.source f) z

def forcing (i : Fin 2) (s : ℝ) (z : Z) :=
  (r.rate s z - r.R s (z 0)) *ᵥ (r.J s (z 0)).col i

/-- Correct `J` to an exact pair. -/
def L (s : ℝ) (z : Z) :=
  r.J s (z 0) + Matrix.of fun i j => r.solve (r.forcing j) s z i

def wave (b : ℝ → Y → Fin 2 → ℝ) (s : ℝ) (z : Z) :=
  r.L s z *ᵥ b s (r.label s z)

/-- Unit-speed transport applied to a family. -/
def adv (u : ℝ → Z → I → ℝ) (s : ℝ) (z : Z) :=
  fderiv ℝ (u s) z (r.vel s z) - r.rate s z *ᵥ u s z

section
omit [Fintype I] [DecidableEq I]

lemma phase_zero : r.phase 0 = r.φ := by funext z; simp [phase]
lemma shift_zero (z) : r.shift 0 z = 0 := zero_smul ..
lemma label_zero (z) : r.label 0 z = sp z := by rw [label, shift_zero, add_zero]

end

lemma solve_zero (f : ℝ → Z → I → ℝ) : r.solve f 0 = r.ret (f 0) := by
  funext z
  simp only [solve, zero_smul, add_zero]

lemma L_col (s z i) :
    (r.L s z).col i = (r.J s (z 0)).col i + r.solve (r.forcing i) s z := rfl

attribute [irreducible] dphase phase dshift ret solve L

/-- To get identical lifts and solvers through a family of variations. -/
structure Same (r' : TailRun I) : Prop where
  l : r.l 0 = r'.l 0
  φ : r.φ = r'.φ
  J : r.J 0 = r'.J 0
  R : r.R 0 = r'.R 0

namespace Same

variable {r} {r' : TailRun I}

omit [Fintype I] in
lemma rate_eq (e : r.Same r') : r.rate 0 = r'.rate 0 := by
  funext z
  rw [rate, rate, ξ, ξ, phase_zero, phase_zero, e.l, e.φ]

lemma ret_eq (e : r.Same r') : r.ret = r'.ret := by
  rw [ret, ret, e.rate_eq]

lemma L_eq (e : r.Same r') : r.L 0 = r'.L 0 := by
  funext z
  simp only [L, solve_zero, e.ret_eq, e.J]
  have h (j : Fin 2) : r.forcing j 0 = r'.forcing j 0 := by
    funext y
    rw [forcing, forcing, e.rate_eq, e.R, e.J]
  simp only [h]

end Same

lemma ret_congr {f g : Z → I → ℝ} {z : Z} (e : ∀ s ≤ z 0, f (tx s (sp z)) = g (tx s (sp z))) :
    r.ret f z = r.ret g z := by rw [ret]; exact rayRet_congr e

lemma ret_eq_zero {f : Z → I → ℝ} {z : Z} (e : ∀ s ≤ z 0, f (tx s (sp z)) = 0) :
    r.ret f z = 0 := by rw [ret]; exact rayRet_zero e

lemma solve_eq_zero {D : Set Z} (p : PastOpen D)
    {f : ℝ → Z → I → ℝ} (e : ∀ y ∈ D, Teq (fun s => f s y) (fun _ => 0))
    (s : ℝ) {z : Z} (hz : z ∈ D) :
    r.solve f s z = 0 := by
  have b (y) (hy : y ∈ D) : r.ret (f 0) y = 0 :=
    r.ret_eq_zero fun _ ht => (e _ (p.past (by simpa) ht)).eq
  have d (y) (hy : y ∈ D) : r.source f y = 0 := by
    have h : r.ret (f 0) =ᶠ[𝓝 y] fun _ => 0 :=
      eventually_of_mem (p.isOpen.mem_nhds hy) b
    have h' : delta f y = 0 := (e y hy).deriv.trans (deriv_const ..)
    simp [source, b y hy, h.fderiv_eq, h']
  rw [solve, b z hz, r.ret_eq_zero (fun _ ht => d _ (p.past (by simpa) ht)), smul_zero, add_zero]

end TailRun

section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Budget} {w a : Hy ℝ} {f : ℝ → X → E} {x : X}

lemma TJetAt.smooth_here (h : TJetAt B w a f x) :
    ContDiffAt ℝ ∞ (uncurry f) (0, x) :=
  contDiffAt_infty.mpr fun n => ev_const.mp (h.cd n)

lemma TJetAt.diff_here (h : TJetAt B w a f x) :
    DifferentiableAt ℝ (uncurry f) (0, x) :=
  ev_const.mp h.diff

end

namespace TailRun.Good
open Micro.Extensions

variable {r : TailRun I} {D : Set Z} (h : r.Good D)

include h

lemma mono {U : Set Z} (p : PastOpen U) (sub : U ⊆ D) : r.Good U where
  openPast := p
  above := h.above.imp fun _ H z hz => H z (sub hz)
  pos := h.pos
  add_pos := h.add_pos
  nice hz := h.nice (hz.mono fun g => sub g)
  jet_J hz := h.jet_J (hz.mono fun g => sub g)
  jet_φ hz := h.jet_φ (hz.mono fun g => sub g)
  lower hz := h.lower (hz.mono fun g => sub g)
  time _ hz := h.time _ (sub hz)
  eik _ hz := h.eik _ (sub hz)
  velocity _ hz := h.velocity _ (sub hz)
  J_eq _ hz := h.J_eq _ (sub hz)
  grows x s t ht := h.grows x s t (ht.mono fun g => sub g)

lemma vel_zero {x : Z} (hx : x ∈ D) : r.vel 0 x = Pi.single 0 1 := by
  rw [vel, ξ, phase_zero]
  exact h.velocity x hx

variable {z : Hy Z}

lemma charge (hz : Ev (z ∈ D)) : 1 ≲[Budget.base] r.tc 0 z := by
  simp only [tc, ξ, phase_zero]
  exact Budget.bound_base.mpr (h.lower hz)

lemma tc_ne {x : Z} (hx : x ∈ D) : r.tc 0 x ≠ 0 :=
  ev_const.mp ((h.charge (ev_const.mpr hx)).nz (.of_forall one_ne_zero))

lemma bounded (hz : Ev (z ∈ D)) : r.η (z 0) ≲[Budget.base] 1 := by
  obtain ⟨T, H⟩ := h.above
  refine Budget.bound_base.mpr (bound_one_iff.mpr ⟨r.η T, ?_⟩)
  filter_upwards [hz] with i hi
  rw [η, abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (H _ hi) h.pos.le)

lemma falls_tangent : Falls .base 0 (fun t => r.v t * r.η t) := by
  simpa only [v, η, add_mul, exp_add] using Falls.exponential (B := .base) h.add_pos

private lemma cost (hz : Ev (z ∈ D)) : TJetAt .base (r.v (z 0)) 1 (fun _ => r.φ) z :=
  .stationary (h.jet_φ hz)

private lemma time_small (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.η (z 0)) (fun _ => pd 0 r.φ) z := by
  refine .stationary (AllJetAt.zero.congr ?_)
  filter_upwards [hz] with i hi using eventually_of_mem (h.openPast.isOpen.mem_nhds hi) (h.time)

private lemma symb_est (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.η (z 0))
      (fun s y => symb (r.l s y).a (grad r.φ y)) z :=
  (h.nice hz).symb (h.cost hz).grad (h.time_small hz)

variable [RetAPI]

/-! ## Phase gain -/

private lemma dphase_spec (hz : Ev (z ∈ D)) :
    AllJetAt .base (r.v (z 0) * r.η (z 0)) r.dphase z ∧
    Ev (pd 0 r.dphase z = ((r.l 0 z).tc (grad r.φ z))⁻¹ *
      delta (fun s y => symb (r.l s y).a (grad r.φ y)) z) := by
  unfold dphase
  refine rayPrim.spec (ev_const.mpr h.openPast) h.falls_tangent (fun y hy => ?_) hz
  have ht := ((h.nice hy).coeff.tc (h.cost hy).grad).inv_one
    (Budget.bound_base.mpr (h.lower hy))
  simpa only [one_mul] using ht.base.mul (h.symb_est hy).tan

lemma phase_sub (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.η (z 0)) (fun s y => r.phase s y - r.φ y) z := by
  simpa only [phase, add_sub_cancel_left, zero_add, smul_eq_mul] using
    TJetAt.linearize .zero (h.dphase_spec hz).1

lemma jet_phase (hz : Ev (z ∈ D)) : TJetAt .base (r.v (z 0)) 1 r.phase z := by
  simpa only [sub_add_cancel] using ((h.phase_sub hz).mono (h.bounded hz)).add (h.cost hz)

lemma timid (hz : Ev (z ∈ D)) : Timid .base (r.v (z 0)) (r.η (z 0)) r.ξ z := by
  refine (h.jet_phase hz).timid
    ((((h.phase_sub hz).pd 0).add (h.time_small hz)).congr ?_)
  filter_upwards [(h.jet_phase hz).ediff_right, (h.cost hz).ediff_right] with i hi hj
  filter_upwards [hi, hj] with p hp hq using
    ((congrArg (· + _) (pd_sub hp hq)).trans (sub_add_cancel ..)).symm

lemma jet_tc (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) 1 r.tc z :=
  (h.nice hz).coeff.tc (h.timid hz).cost.fst

lemma jet_vel (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) 1 r.vel z := by
  have n := (h.nice hz).coeff.vec (h.timid hz).cost.fst
  rw [mul_one] at n
  exact ((h.jet_tc hz).inv_one (h.charge hz)).smul₁ n

lemma vel_sp (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.η (z 0)) (fun s y => sp (r.vel s y)) z :=
  (h.nice hz).vel_sp (h.timid hz).cost.fst (h.timid hz).time (h.charge hz)

lemma rate_sub (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.η (z 0)) (fun s y => r.rate s y - r.R s (y 0)) z :=
  (h.nice hz).phaseRate_sub (h.timid hz) (h.charge hz)

lemma jet_rate (hz : Ev (z ∈ D)) : TJetAt .base (r.v (z 0)) 1 r.rate z := by
  simpa only [sub_add_cancel] using ((h.rate_sub hz).mono (h.bounded hz)).add (h.nice hz).model

omit h [RetAPI] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.symb_dot (a : Mat 4 4) (k : Z) :
    symb a k = k ⬝ᵥ a *ᵥ k := by
  simp only [symb, boxJet, Matrix.mulVec, dotProduct, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit h [RetAPI] [Fintype I] [DecidableEq I] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.symb_add_smul (l : LC I ℝ) (k p : Z) (s : ℝ) :
    symb l.a (k + s • p) = symb l.a k - s * (p ⬝ᵥ l.vec (k + (s / 2) • p)) := by
  simp only [symb_dot, LC.vec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_neg, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [Matrix.dotProduct_mulVec p l.aᵀ k, Matrix.dotProduct_mulVec p l.aᵀ p,
    Matrix.vecMul_transpose, dotProduct_comm (_ *ᵥ _) k, dotProduct_comm (_ *ᵥ _) p]
  ring

attribute [local irreducible] LC.vec

/-- Eikonal through first order. -/
theorem phase_eik {x : Z} (hx : x ∈ D) :
    Teq (fun s => symb (r.l s x).a (r.ξ s x).1) (fun _ => 0) := by
  have he := ev_const.mpr hx
  have df := ev_const.mp (h.jet_φ he).oneDiff
  have dg := ev_const.mp (h.dphase_spec he).1.oneDiff
  let k := grad r.φ x
  let p := grad r.dphase x
  have cov (s : ℝ) : (r.ξ s x).1 = k + s • p := by
    funext i
    unfold ξ phase
    change pd i (r.φ + s • r.dphase) x = _
    rw [pd_add df (dg.const_smul s), pd_const_smul]
    rfl
  let b (s : ℝ) := p ⬝ᵥ (r.l s x).vec (k + (s / 2) • p)
  have dc : DifferentiableAt ℝ (fun s : ℝ => s / 2) 0 := by fun_prop
  have dl := (hasDerivAt_delta (h.nice he).coeff.diff_here).differentiableAt
  have dk : DifferentiableAt ℝ (fun s => k + (s / 2) • p) (0:ℝ) :=
    (differentiableAt_const k).add (dc.smul (differentiableAt_const p))
  have dv := (LC.vec_cd (n := 1)).differentiable (by simp) _ |>.comp _ (dl.prodMk dk)
  have db := (differentiableAt_const p).dotProduct dv
  change DifferentiableAt ℝ b 0 at db
  let q := delta (fun s y => symb (r.l s y).a (grad r.φ y)) x
  have dq : HasDerivAt (fun s => symb (r.l s x).a k) q 0 :=
    by
      have hd := hasDerivAt_delta (h.symb_est he).diff_here
      exact hd
  let τ := (r.l 0 x).tc k
  have ht : τ ≠ 0 := by
    have := h.tc_ne hx; rw [tc, ξ, phase_zero] at this; exact this
  have hv : (r.l 0 x).vec k = τ • (Pi.single 0 1 : Z) := by
    rw [← h.velocity x hx]
    exact (smul_inv_smul₀ ht _).symm
  have b0 : b 0 = q := by
    have dp : p 0 = τ⁻¹ * q := ev_const.mp (h.dphase_spec he).2
    simp only [b, zero_div, zero_smul, add_zero, hv, dotProduct_smul, dotProduct_single,
      mul_one, dp, smul_eq_mul]
    exact mul_inv_cancel_left₀ ht _
  refine Teq.zero_iff.mpr ⟨by rw [ξ, phase_zero]; exact h.eik x hx, ?_⟩
  simp only [cov, LC.symb_add_smul]
  have u := dq.sub ((hasDerivAt_id' _).mul db.hasDerivAt)
  simp only [one_mul, b0, zero_mul, add_zero, sub_self] at u
  exact u

/-! ## Base transport -/

lemma grows_rate : Grows r.μ D (r.rate 0) := by
  have p := h.openPast
  have c : ContinuousOn (fun y : Z => r.R 0 (y 0)) D :=
    ev_const.mp (rayRet.ev_contOn (a := fun _ => 1) fun _ hy => (h.nice hy).model.base)
  have c' : ContinuousOn (r.rate 0) D :=
    ev_const.mp (rayRet.ev_contOn (a := fun _ => 1) fun _ hy => (h.jet_rate hy).base)
  intro x
  refine RetAPI.perturb (I := rayRet.interval D x)
    (.of_forall fun hs ht => p.past ht hs)
    (.of_forall (rayRet.contOn c x)) (.of_forall (rayRet.contOn c' x))
    (h.grows x) r.ε h.pos ?_
  intro s t ht hs
  have m : Ev (tx s x ∈ D) := by
    filter_upwards [ht, hs] with i hi hj using p.past hi hj
  have e := Budget.bound_base.mp (h.rate_sub m).base.val
  simp only [tx_zero] at e
  have w := Budget.bound_base.mp (h.bounded (z := tx t x) ht)
  simp only [tx_zero] at w
  have f [UIdx] : r.η s = exp (-r.ε * (t - s)) * r.η t := by
    rw [η, η, ← exp_add]; congr 1; ring
  simp only [f] at e
  simp only [onRay, tx_zero]
  ugrow [e, w]

variable {B : Budget} {a w : Hy (ℝ → ℝ)} {U : Hy (Set Z)}

theorem ret_sub {f : Hy (Z → I → ℝ)} (p : Ev (PastOpen U)) (s : Ev (U ⊆ D))
    (ha : Falls B r.μ a)
    (hf : ∀ y : Hy Z, Ev (y ∈ U) → AllJetAt B (a (y 0)) f y)
    (hz : Ev (z ∈ U)) :
    AllJetAt B (a (z 0)) (r.ret f) z ∧
    Ev (pd 0 (r.ret f) z = r.rate 0 z *ᵥ r.ret f z + f z) := by
  have m {y : Hy Z} (hy : Ev (y ∈ U)) : Ev (y ∈ D) := by
    filter_upwards [hy, s] with i hi hj using hj hi
  have j (y : Hy Z) (hy : Ev (y ∈ U)) : AllJetAt B 1 (r.rate 0) y :=
    (h.jet_rate (m hy)).base.mono_budget B.base_le
  have g : Grows r.μ U (r.rate 0) := fun x u t ht => h.grows_rate x u t (m ht)
  unfold ret
  exact ⟨rayRet.jet p g j ha hf hz, rayRet.eq p g j ha hf hz⟩

theorem ret_spec {f : Hy (Z → I → ℝ)} (ha : Falls B r.μ a)
    (hf : ∀ y : Hy Z, Ev (y ∈ D) → AllJetAt B (a (y 0)) f y)
    (hz : Ev (z ∈ D)) :
    AllJetAt B (a (z 0)) (r.ret f) z ∧
    Ev (pd 0 (r.ret f) z = r.rate 0 z *ᵥ r.ret f z + f z) :=
  h.ret_sub (ev_const.mpr h.openPast) (ev_const.mpr Subset.rfl) ha hf hz

/-! ## Transport including tangent -/

private lemma daffine {x : Z} (hx : x ∈ D) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Z → E}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun s => fderiv ℝ (fun y => f y + s • g y) x (r.vel s x))
      (pd 0 g x + fderiv ℝ f x (delta r.vel x)) 0 := by
  have dv := hasDerivAt_delta (h.jet_vel (ev_const.mpr hx)).diff_here
  have e := (hasDerivAt_linearize (fderiv ℝ f x) (fderiv ℝ g x)).clm_apply dv
  rw [zero_smul, add_zero, h.vel_zero hx] at e
  have eq (s : ℝ) :
      fderiv ℝ (fun y => f y + s • g y) x = fderiv ℝ f x + s • fderiv ℝ g x :=
    (fderiv_add df (dg.const_smul s)).trans (by rw [fderiv_const_smul dg])
  simp only [eq]
  exact e

private lemma solve_eq {x : Z} (hx : x ∈ D) {f : ℝ → Z → I → ℝ}
    (df : DifferentiableAt ℝ (uncurry f) (0, x))
    (db : DifferentiableAt ℝ (r.ret (f 0)) x)
    (eb : pd 0 (r.ret (f 0)) x = r.rate 0 x *ᵥ r.ret (f 0) x + f 0 x)
    (dt : DifferentiableAt ℝ (r.ret (r.source f)) x)
    (et : pd 0 (r.ret (r.source f)) x =
      r.rate 0 x *ᵥ r.ret (r.source f) x + r.source f x) :
    Teq (fun s => r.adv (r.solve f) s x) (fun s => f s x) := by
  have dr := hasDerivAt_delta (h.jet_rate (ev_const.mpr hx)).diff_here
  have dl := (h.daffine hx db dt).sub
    (dr.cmat_vec (hasDerivAt_linearize (r.ret (f 0) x) (r.ret (r.source f) x)))
  unfold solve adv
  refine Teq.of_hasDeriv dl (hasDerivAt_delta df) ?_ ?_
  · simp only [h.vel_zero hx, zero_smul, add_zero]
    exact (sub_eq_iff_eq_add'.mpr eb)
  rw [zero_smul, add_zero, et, source]
  abel

theorem solve_sub {f : Hy (ℝ → Z → I → ℝ)} (p : Ev (PastOpen U)) (s : Ev (U ⊆ D))
    (ha : Falls B r.μ a) (hwa : Falls B r.μ (fun t => w t * a t))
    (hw : ∀ y : Hy Z, Ev (y ∈ U) → r.v (y 0) ≲[B] w (y 0))
    (hf : ∀ y : Hy Z, Ev (y ∈ U) → TJetAt B (w (y 0)) (a (y 0)) f y)
    (hz : Ev (z ∈ U)) :
    TJetAt B (w (z 0)) (a (z 0)) (r.solve f) z ∧
    Ev (Teq (fun t => r.adv (r.solve f) t z) (fun t => f t z)) := by
  have m {y : Hy Z} (hy : Ev (y ∈ U)) : Ev (y ∈ D) := by
    filter_upwards [hy, s] with i hi hj using hj hi
  have b {y : Hy Z} (hy : Ev (y ∈ U)) :=
    h.ret_sub p s ha (fun x hx => (hf x hx).base) hy
  have g (y : Hy Z) (hy : Ev (y ∈ U)) :
      AllJetAt B (w (y 0) * a (y 0)) (r.source f) y := by
    have v := (h.jet_vel (m hy)).tan.mono_budget B.base_le
    have r' := (h.jet_rate (m hy)).tan.mono_budget B.base_le
    exact ((hf y hy).tan.add
      ((r'.bilinear mulVecB (b hy).1).mono (by ugrow [hw y hy]))).sub
        (((b hy).1.fderiv.clm_apply v).mono (by ugrow [hw y hy]))
  obtain ⟨jt, et⟩ := h.ret_sub p s hwa g hz
  obtain ⟨jb, eb⟩ := b hz
  constructor
  · unfold solve; exact .linearize jb jt
  filter_upwards [m hz, (hf z hz).diff, jb.oneDiff, eb, jt.oneDiff, et]
    with i hi df db eb dt et using h.solve_eq hi df db eb dt et

theorem solve_spec {f : Hy (ℝ → Z → I → ℝ)}
    (ha : Falls B r.μ a) (hwa : Falls B r.μ (fun t => w t * a t))
    (hw : ∀ y : Hy Z, Ev (y ∈ D) → r.v (y 0) ≲[B] w (y 0))
    (hf : ∀ y : Hy Z, Ev (y ∈ D) → TJetAt B (w (y 0)) (a (y 0)) f y)
    (hz : Ev (z ∈ D)) :
    TJetAt B (w (z 0)) (a (z 0)) (r.solve f) z ∧
    Ev (Teq (fun t => r.adv (r.solve f) t z) (fun t => f t z)) :=
  h.solve_sub (ev_const.mpr h.openPast) (ev_const.mpr Subset.rfl) ha hwa hw hf hz

/-! ## Advection-invariant label -/

private lemma dshift_spec (hz : Ev (z ∈ D)) :
    AllJetAt .base (r.v (z 0) * r.η (z 0)) r.dshift z ∧
    Ev (pd 0 r.dshift z = -delta (fun s y => sp (r.vel s y)) z) := by
  unfold dshift
  have p := ev_const.mpr h.openPast
  refine ⟨rayRet.jet p .zero (fun _ _ => .zero) h.falls_tangent
    (fun _ hy => (h.vel_sp hy).tan.neg) hz, ?_⟩
  simpa only [Matrix.zero_mulVec, zero_add] using rayRet.eq p .zero (fun _ _ => .zero)
    h.falls_tangent (fun _ hy => (h.vel_sp hy).tan.neg) hz

theorem jet_shift (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.η (z 0)) r.shift z := by
  unfold shift
  simpa only [zero_add] using TJetAt.linearize .zero (h.dshift_spec hz).1

omit h [RetAPI] in
private theorem center (w : Hy ℝ) :
    TJetAt .base w 1 (fun _ y => y - z) z := by
  simp only [sub_eq_neg_add]
  refine .stationary ?_
  exact AllJetAt.comp_add_left (-z) (.id (by simp only [neg_add_cancel]; ugrow []))

theorem label_sub (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) 1 (fun s y => r.label s y - sp z) z := by
  refine (((center _).map (spCLM 3)).add ((h.jet_shift hz).mono (h.bounded hz))).cong ?_
  exact .of_forall fun _ _ => by rw [map_sub, label, add_sub_right_comm]; rfl

theorem label_adv {x : Z} (hx : x ∈ D) :
    Teq (fun s => fderiv ℝ (r.label s) x (r.vel s x)) (fun _ => 0) := by
  have he := ev_const.mpr hx
  have dv := hasDerivAt_delta (h.jet_vel he).diff_here
  have d := h.daffine hx (spCLM 3).differentiableAt
    (ev_const.mp (h.dshift_spec he).1.oneDiff)
  have ds : delta (fun s y => sp (r.vel s y)) x = sp (delta r.vel x) := dv.sp.deriv
  rw [(spCLM 3).fderiv, ev_const.mp (h.dshift_spec he).2, ds] at d
  change HasDerivAt (fun s => fderiv ℝ (r.label s) x (r.vel s x))
    (-sp (delta r.vel x) + sp (delta r.vel x)) 0 at d
  rw [neg_add_cancel] at d
  refine Teq.zero_iff.mpr ⟨?_, d⟩
  rw [show r.label 0 = ⇑(spCLM 3) from funext r.label_zero, (spCLM 3).fderiv, h.vel_zero hx]
  exact sp_single_zero 1

/-! ## The lift -/

omit [RetAPI] in
theorem jet_J_time (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.M (z 0)) (fun s y => r.J s (y 0)) z :=
  (h.jet_J hz).comp_centered (x := z) (g := r.J) (f := fun _ (y : Z) => y 0) ((center _).apply 0)

lemma jet_forcing (hz : Ev (z ∈ D)) (i : Fin 2) :
    TJetAt .base (r.v (z 0)) (r.η (z 0) * r.M (z 0)) (r.forcing i) z :=
  (h.rate_sub hz).mulVec (.pi fun j => (h.jet_J_time hz).entry j i)

private lemma lift_piece (i : Fin 2) (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.η (z 0) * r.M (z 0)) (r.solve (r.forcing i)) z ∧
    Ev (Teq (fun s => r.adv (r.solve (r.forcing i)) s z) (fun s => r.forcing i s z)) := by
  refine h.solve_spec (w := r.v) (a := fun t => r.η t * r.M t)
    ?_ ?_ (fun _ _ => .refl _) (fun _ hy => h.jet_forcing hy _) hz
  · simpa only [η, M, add_mul, exp_add] using Falls.exponential (B := .base)
      (show r.μ < r.ε + r.μ by linarith [h.pos])
  · simpa only [v, η, M, add_mul, exp_add] using Falls.exponential (B := .base)
      (show r.μ < r.ν + (r.ε + r.μ) by linarith [h.add_pos])

private def correction (r : TailRun I) (s : ℝ) (y : Z) :=
  Matrix.of fun i j => r.solve (r.forcing j) s y i

private lemma jet_correction (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.η (z 0)*r.M (z 0)) (correction r) z :=
  .matrix fun i j => (h.lift_piece j hz).1.apply i

theorem L_sub (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.η (z 0)*r.M (z 0)) (fun s y => r.L s y - r.J s (y 0)) z := by
  simp only [L, add_sub_cancel_left]
  exact h.jet_correction hz

theorem jet_L (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.M (z 0)) r.L z := by
  unfold L
  exact (h.jet_J_time hz).add ((h.jet_correction hz).mono (by ugrow [h.bounded hz]))

section
omit h [RetAPI] [DecidableEq I]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Teq.pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f g : ℝ → ∀ i, E i} (p : ∀ i, Teq (fun s => f s i) (fun s => g s i)) : Teq f g := by
  let d (i) := deriv (fun s => f s i) 0
  refine Teq.of_hasDeriv (f' := d) (hasDerivAt_pi.mpr fun i => (p i).left.hasDerivAt)
    (hasDerivAt_pi.mpr fun i => ?_) (funext fun i => (p i).eq) rfl
  change HasDerivAt _ (deriv (fun s => f s i) 0) 0
  rw [(p i).deriv]
  exact (p i).right.hasDerivAt

private def col (j : Fin 2) : Matrix I (Fin 2) ℝ →L[ℝ] (I → ℝ) :=
  LinearMap.toContinuousLinearMap { toFun := (·.col j), map_add' := fun _ _ => rfl,
                                     map_smul' := fun _ _ => rfl }

private lemma columns {f g : ℝ → Matrix I (Fin 2) ℝ}
    (p : ∀ j, Teq (fun s => col j (f s)) (fun s => col j (g s))) : Teq f g := by
  change Teq (fun s i j => f s i j) (fun s i j => g s i j)
  exact .pi fun i => .pi fun j => (p j).map (ContinuousLinearMap.proj i)

end

omit h [RetAPI] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.TJetAt.slices {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w a : Hy ℝ} {f : ℝ → X → E} {x : X}
    (hf : TJetAt B w a f x) :
    ∀ᶠ s in 𝓝 0, DifferentiableAt ℝ (f s) x :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (ev_const.mp hf.ediff_right)

private lemma correction_eq {x : Z} (hx : x ∈ D) :
    Teq (fun s => fderiv ℝ (correction r s) x (r.vel s x)
          - r.rate s x * correction r s x)
        (fun s => (r.rate s x - r.R s (x 0)) * r.J s (x 0)) := by
  refine columns fun j => ?_
  have p := ev_const.mp (h.lift_piece j (ev_const.mpr hx)).2
  change Teq _ (fun s => r.forcing j s x)
  apply p.congr_left
  filter_upwards [(h.jet_correction (ev_const.mpr hx)).slices] with s hs
  rw [map_sub]
  unfold adv
  congr 1
  have e : HasFDerivAt (r.solve (r.forcing j) s)
      ((col j).comp (fderiv ℝ (correction r s) x)) x :=
    by
      have e := (col (I := I) j).hasFDerivAt.comp _ hs.hasFDerivAt
      exact e
  rw [e.fderiv]
  rfl

lemma tc_eventually {x : Z} (hx : x ∈ D) : ∀ᶠ s in 𝓝 0, r.tc s x ≠ 0 :=
  (hasDerivAt_delta (h.jet_tc (ev_const.mpr hx)).diff_here).continuousAt.eventually_ne (h.tc_ne hx)

/-- The pair is transported. -/
theorem L_eq {x : Z} (hx : x ∈ D) :
    Teq (fun s => fderiv ℝ (r.L s) x (r.vel s x))
      (fun s => r.rate s x * r.L s x) := by
  have he := ev_const.mpr hx
  have c := h.jet_correction he
  have m := (hasDerivAt_delta ((h.jet_rate he).mat_mul c).diff_here).differentiableAt
  have e := (h.J_eq _ hx).add ((h.correction_eq hx).add (.refl m))
  simp only [sub_add_cancel, Matrix.sub_mul, ← add_assoc, add_sub_cancel, ← Matrix.mul_add] at e
  unfold L
  refine e.congr_left ?_
  filter_upwards [c.slices, (h.jet_J he).slices, h.tc_eventually hx] with s hc hj ht
  have d := (hj.hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_apply 0 x)).add hc.hasFDerivAt
  change fderiv ℝ ((r.J s ∘ fun y => y 0) + correction r s) x (r.vel s x) = _
  rw [d.fderiv]
  change r.vel s x 0 • deriv (r.J s) (x 0) + _ = _
  rw [show r.vel s x 0 = 1 from LC.vel_zero _ _ ht, one_smul]
  rfl

/-! ## Profiles -/

omit h [RetAPI] [DecidableEq I] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Teq.mulVec {J : Type} [Fintype J]
    {f g : ℝ → Matrix I J ℝ} {u v : ℝ → J → ℝ} (p : Teq f g) (q : Teq u v) :
    Teq (fun t => f t *ᵥ u t) (fun t => g t *ᵥ v t) :=
  p.bilinear mulVecB q

lemma smooth_label {x : Z} (hx : x ∈ D) : ContDiffAt ℝ ∞ (uncurry r.label) (0, x) :=
  (((spCLM 3).contDiff.comp contDiff_snd).contDiffAt).add
    (h.jet_shift (ev_const.mpr hx)).smooth_here

theorem wave_dir {x : Z} (hx : x ∈ D) {b : ℝ → Y → Fin 2 → ℝ}
    (hb : ContDiffAt ℝ 2 (uncurry b) (0, sp x)) :
    Teq (fun s => fderiv ℝ (r.wave b s) x (r.vel s x))
      (fun s => r.rate s x *ᵥ r.wave b s x) := by
  rw [← r.label_zero] at hb
  have hl := (h.smooth_label hx).of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
  have dp := differentiableAt_id.prodMk
    (hasDerivAt_delta (hl.differentiableAt (by norm_num))).differentiableAt
  have db : DifferentiableAt ℝ (fun s => b s (r.label s x)) 0 :=
    (hb.differentiableAt (by norm_num)).comp (f := fun s => (s, r.label s x)) 0 dp
  have db' : DifferentiableAt ℝ (fun s => fderiv ℝ (b s) (r.label s x)) 0 :=
    ((cd_fderiv hb (m := 1) (by norm_num)).differentiableAt (by simp)).comp (f := fun s => (s, r.label s x)) 0 dp
  have hL := h.jet_L (ev_const.mpr hx)
  have dL := (hasDerivAt_delta hL.diff_here).differentiableAt
  have e := ((Teq.refl dL).mulVec ((Teq.refl db').clm_apply (h.label_adv hx))).add
    ((h.L_eq hx).mulVec (.refl db))
  simp only [map_zero, Matrix.mulVec_zero, zero_add, ← Matrix.mulVec_mulVec] at e
  apply e.congr_left
  filter_upwards [hL.slices,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hl.eventually (by decide)),
    dp.continuousAt.eventually (hb.eventually (by decide))] with s hL hl hb
  have db : DifferentiableAt ℝ (b s) (r.label s x) :=
    (hb.differentiableAt (by norm_num)).comp _ ((differentiableAt_const s).prodMk differentiableAt_id)
  have dl : DifferentiableAt ℝ (r.label s) x :=
    (hl.differentiableAt (by norm_num)).comp _ ((differentiableAt_const s).prodMk differentiableAt_id)
  have d := (mulVecB.hasFDerivAt.comp x hL.hasFDerivAt).clm_apply
    (db.hasFDerivAt.comp x dl.hasFDerivAt)
  change HasFDerivAt (r.wave b s) _ _ at d
  rw [d.fderiv]
  rfl

theorem wave_eq {x : Z} (hx : x ∈ D) {b : ℝ → Y → Fin 2 → ℝ}
    (hb : ContDiffAt ℝ 2 (uncurry b) (0, sp x)) :
    Teq (fun s => r.adv (r.wave b) s x) (fun _ => 0) := by
  have p := h.wave_dir hx hb
  have e := p.sub (.refl p.right)
  simp only [sub_self] at e
  exact e

section

variable {w₀ b₀ : Hy ℝ} {b : Hy (ℝ → Y → Fin 2 → ℝ)}

theorem jet_wave (hz : Ev (z ∈ D)) (hw : r.v (z 0) ≲[B] w₀)
    (hb : TJetAt B w₀ b₀ b (sp z)) :
    TJetAt B w₀ (r.M (z 0)*b₀) (r.wave b) z := by
  simp only [← r.label_zero] at hb
  exact (((h.jet_L hz).mono_budget B.base_le).mono_w hw).mulVec
    (hb.comp_centered (f := r.label) <| by
      simpa only [label_zero] using (((h.label_sub hz).mono_budget B.base_le).mono_w hw))

end

/-! ## Gains for amplitudes

The benefit of exact transport is a differentiated estimate on
`(∂₀ - R) u`, giving gains when applying the residual operator.
-/

lemma transport_eq {x : Z} (hx : x ∈ D) {u : ℝ → Z → I → ℝ} {f : ℝ → I → ℝ}
    (p : Teq (fun s => r.adv u s x) f) :
    Teq (fun s => (r.l s x).transport (r.ξ s x) (j1 (u s) x)) (fun s => r.tc s x • f s) := by
  have d := (hasDerivAt_delta (h.jet_tc (ev_const.mpr hx)).diff_here).differentiableAt
  refine ((Teq.refl d).smul p).congr_left ?_
  filter_upwards [h.tc_eventually hx] with s hs
  rw [adv, fderiv_apply_eq_sum_pd]
  exact LC.transport_eq_rate _ _ _ hs

section

variable {w₀ a₀ : Hy ℝ} {u f : Hy (ℝ → Z → I → ℝ)}

theorem jet_adv (hz : Ev (z ∈ D)) (hw : r.v (z 0) ≲[B] w₀) (hu : TJetAt B w₀ a₀ u z) :
    TJetAt B w₀ a₀ (r.adv u) z :=
  ((hu.fderiv.clm_apply ((((h.jet_vel hz).mono_budget B.base_le).mono_w hw))).mono
    (by ugrow [])).sub
    (((((h.jet_rate hz).mono_budget B.base_le).mono_w hw).mulVec hu).mono (by ugrow []))

lemma vel_sub (hz : Ev (z ∈ D)) :
    TJetAt .base (r.v (z 0)) (r.η (z 0)) (fun s y => r.vel s y - Pi.single 0 1) z := by
  refine TJetAt.pi fun i => ?_
  cases i using Fin.cases with
  | zero =>
    refine TJetAt.zero.congr ?_
    filter_upwards [(h.jet_tc hz).ev_ne (h.charge hz)] with n hn
    filter_upwards [hn] with p hp
    simp only [uncurry, Pi.sub_apply, Pi.single_eq_same]
    exact sub_eq_zero.mpr (LC.vel_zero _ _ hp)
  | succ i =>
    refine ((h.vel_sp hz).apply i).cong ?_
    exact .of_forall fun _ _ => by
      rw [Pi.sub_apply, Pi.single_eq_of_ne i.succ_ne_zero, sub_zero]
      rfl

theorem time_gain (hz : Ev (z ∈ D)) (hw : r.v (z 0) ≲[B] w₀)
    (hu : TJetAt B w₀ a₀ u z)
    (hf : TJetAt B w₀ (r.η (z 0)*a₀) f z)
    (p : Ev (∀ᶠ y in 𝓝 z, Teq (fun s => r.adv u s y) (fun s => f s y))) :
    TJetAt B w₀ (r.η (z 0)*a₀)
      (fun s y => pd 0 (u s) y - r.R s (y 0) *ᵥ u s y) z := by
  have j := hf.congr_teq (h.jet_adv hz hw hu).cd p
  have v := ((h.vel_sub hz).mono_budget B.base_le).mono_w hw
  have a := ((h.rate_sub hz).mono_budget B.base_le).mono_w hw
  refine ((j.sub ((hu.fderiv.clm_apply v).mono (by ugrow []))).add (a.mulVec hu)).cong ?_
  exact .of_forall fun _ _ => by
    rw [pd, adv, map_sub, Matrix.sub_mulVec]
    abel

theorem resid_gain (hz : Ev (z ∈ D)) (hw : r.v (z 0) ≲[B] w₀)
    (hu : TJetAt B w₀ a₀ u z)
    (hf : TJetAt B w₀ (r.η (z 0)*a₀) f z)
    (p : Ev (∀ᶠ y in 𝓝 z, Teq (fun s => r.adv u s y) (fun s => f s y))) :
    TJetAt B w₀ (r.η (z 0)*a₀)
      (fun s y => (r.l s y).resid (j2 (u s) y)) z :=
  (((h.nice hz).mono_budget B.base_le).mono_w hw).resid_j2 hu (h.time_gain hz hw hu hf p)

end

theorem wave_spec {w₀ b₀ : Hy ℝ} {b : Hy (ℝ → Y → Fin 2 → ℝ)}
    (hz : Ev (z ∈ D)) (hw : r.v (z 0) ≲[B] w₀)
    (hb : TJetAt B w₀ b₀ b (sp z)) :
    TJetAt B w₀ (r.M (z 0)*b₀) (r.wave b) z ∧
    Ev (Teq (fun s => r.adv (r.wave b) s z) (fun _ => 0)) ∧
    TJetAt B w₀ (r.η (z 0) * (r.M (z 0)*b₀))
      (fun s y => pd 0 (r.wave b s) y - r.R s (y 0) *ᵥ r.wave b s y) z := by
  have j := h.jet_wave hz hw hb
  have e : Ev (∀ᶠ y in 𝓝 z, Teq (fun s => r.adv (r.wave b) s y) (fun _ => 0)) := by
    filter_upwards [hz, hb.cd 2] with n hn cd
    have t := tendsto_const_nhds (x := (0:ℝ)) |>.prodMk_nhds
      ((spCLM 3).continuous.continuousAt (x := z))
    filter_upwards [h.openPast.isOpen.mem_nhds hn, t.eventually (cd.eventually (by decide))]
      with y hy hb using h.wave_eq hy hb
  exact ⟨j, e.mono fun p => p.self_of_nhds, h.time_gain hz hw j .zero e⟩

end TailRun.Good
end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

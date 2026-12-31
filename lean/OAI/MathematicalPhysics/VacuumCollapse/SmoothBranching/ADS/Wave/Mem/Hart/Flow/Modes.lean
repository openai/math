module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow.Coupled

/-!
# Symmetries and closure of the pinned gap

Reflecting proof, ADS §hmem (transverse inversion from gaps).

* Longitude turns (rotate also the pin pair) and axis reflections.
* In the unmodulated problem, eigenvalue exclusion. Any tiny-eigenvalue
  eigenvector projects to single longitude modes: average
  (`batch`) over turns against a real sinusoid. Still solves, via symmetry
  and the integral pairing. Each projection vanishes by
  `Static.API.exclude`, so the eigenvector vanishes.
  Thus `Stable` (by the Fredholm proof): the full pinned solver applies.
* Covariance for this solver. Bandwidth control (all Sobolev orders)
  gives the actual, untruncated transverse inverse. `Stable.transOK`.
* In particular, get the response needed in the stress law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow

set_option autoImplicit false

@[expose] public section
noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

open scoped OClear ZoomCalc.KGrow

variable [Zoom]

variable {primary : Bool} {p q : Pairing} {w v u : States} {i : Species}
  {x y : FieldPin} {δ M L : K} {j : ℕ}
variable {α R : Type} [Reps α R] {s : Set α}
variable {t : K}

variable [Engine]

-- We carry the Engine assumption through the analysis for convenience,
-- including some elementary lemmas.

set_option linter.unusedSectionVars false

/-! ## Turns -/

/-- Turn through `t` on the last two pins. -/
def pitch {V : Type} [AddCommGroup V] [Module K V] (t : K) (a : Fin 4 → V) :
    Fin 4 → V :=
  arr4 (a 0) (a 1)
    (t.cos • a 2 + t.sin • a 3)
    (-t.sin • a 2 + t.cos • a 3)

def whirl (t : K) (x : FieldPin) : FieldPin := (turn t x.1, pitch t x.2)

theorem pitch_pair {V : Type} [AddCommGroup V] [Module K V] (t) (a : Pin) (b : Fin 4 → V) :
    ∑ k, pitch t a k • pitch t b k = ∑ k, a k • b k := by
  simp [Fin.sum_univ_succ, pitch]
  match_scalars
  · linear_combination a 2 * t.sin_sq_add_cos_sq
  · linear_combination a 3 * t.sin_sq_add_cos_sq

theorem pitch_zero (t) : pitch t (0 : Pin) = 0 := by
  funext k; fin_cases k <;> simp [pitch]

theorem pitch_id (a : Pin) : pitch 0 a = a := by
  funext k; fin_cases k <;> simp [pitch]

theorem whirl_id (x : FieldPin) : whirl 0 x = x := by
  refine Prod.ext ?_ (pitch_id x.2)
  funext i ψ
  simp [whirl, turn]

theorem whirl_smul (t e : K) (x : FieldPin) : whirl t (e • x) = e • whirl t x := by
  refine Prod.ext rfl ?_
  funext k; fin_cases k <;> simp [pitch, whirl] <;> ring

theorem narrow : Species.narrow ∈ active primary := by cases primary <;> simp [active]

theorem pinPitch (R σ d ψ t : K) (a : Orbital) :
    (fun k => pinLead R σ d (ψ-t) k a) = pitch t (fun k => pinLead R σ d ψ k a) := by
  funext k
  fin_cases k <;> simp [pinLead, sub_eq_add_neg, K.sin_add, K.cos_add, pitch] <;> module

theorem Fiber.turn (hu : Fiber primary u) (t) : Fiber primary (turn t u) where
  off hi := by funext; simp [Flow.turn, hu.off hi]
  half hi ψ := by unfold Flow.turn; rw [add_right_comm, hu.half hi]
  cov i hi := by unfold Flow.turn; oclear [hu.cov i hi]
  cyclic := ⟨fun hi ψ _ hk => by unfold Flow.turn; rw [add_right_comm, hu.cyclic.val hi _ hk]⟩
  high hi _ := hu.high hi _

theorem Domain.whirl (hx : Domain primary x) (t) : Domain primary (whirl t x) :=
  (hx.turn t).domain _

theorem Backdrop.periodic_row (h : Backdrop primary p w) (u' : Cyclic primary u) (k) :
    PeriodicAngle (pinRow p w u k) := by
  intro ψ n hn
  unfold pinRow
  rw [pin_periodic h.sound ψ hn, u'.val narrow ψ hn, h.cyclic.val narrow ψ hn,
    (h.sound.mass narrow).periodic ψ hn]

namespace Spun
variable (h : Spun primary t p q)
include h

theorem columns (ψ) (a : Orbital) (k) :
    q.pin ψ k a = pitch t (fun k => p.pin (ψ+t) k a) k := by
  unfold Pairing.pin
  rw [h.radius, h.D narrow, ← pinPitch]
  simp

theorem pinOp (i ψ g a) :
    q.pinOp i ψ (pitch t g) a = p.pinOp i (ψ+t) g a := by
  unfold Pairing.pinOp
  simp_rw [h.columns, pitch_pair]
variable (cw : Turned primary t w v)
include cw

theorem row (u k ψ) :
    pinRow q v (turn t u) k ψ = pitch t (fun k => pinRow p w u k (ψ+t)) k := by
  unfold pinRow turn
  rw [h.mass narrow, cw.eq narrow, h.columns]
  fin_cases k <;> simp [pitch, kip2_add_left, kip2_real_left, -neg_smul] <;> ring

theorem moment (l : Backdrop primary p w) (hu : Fiber primary u) :
    q.moment v (turn t u) = pitch t (p.moment w u) := by
  have e (k) : (∫ᶻ ψ, pinRow p w u k (ψ+t) ∂circleZ) = p.moment w u k :=
    circleZ_translate t (l.periodic_row hu.cyclic k) (l.lifts_row hu.cov k)
  funext k
  rw [moment_eq, show pinRow q v (turn t u) k = _ from funext (h.row cw u k)]
  fin_cases k <;> simp [pitch, integralZ_neg, integralZ_add, integralZ_const_mul, e]

theorem edge (x) (hi : i ∈ active primary) (ψ) :
    hook primary q v (whirl t x) i ψ = hook primary p w x i (ψ+t) := by
  have d : Turned primary t (tau w x.1) (tau v (turn t x.1)) :=
    ⟨fun hi ψ => by rw [tau, tau, cw.eq hi]; rfl⟩
  simp only [hook, whirl, h.exchange cw hi d, h.pinOp, cw.eq hi]

theorem commute (l : Firm primary p w) (r : Firm primary q v) (hx : Domain primary x) :
    A primary q v (whirl t x) = whirl t (A primary p w x) := by
  refine (r.domA (hx.whirl t)).ext ((l.domA hx).whirl t) ?_ ?_
  · intro i hi ψ
    rw [A_at _ _ _ hi, h.edge cw x hi, h.block cw hi, cw.eq hi]
    simp only [whirl, turn, A_at _ _ _ hi]
  · simp only [A_pin, whirl, h.moment cw l.toBackdrop hx.toFiber]
theorem solved (l : Stable primary p w) (r : Stable primary q v) (hx : Domain primary x) :
    solve primary q v (whirl t x) = whirl t (solve primary p w x) := by
  apply r.unique (r.domSolve (hx.whirl t)) ((l.domSolve hx).whirl t)
  rw [r.right (hx.whirl t), h.commute cw l.toFirm r.toFirm (l.domSolve hx), l.right hx]

end Spun

/-! ## Averaging an eigenproblem -/

def batchField (x : K → FieldPin) (i : Species) (ψ : K) : Orbital :=
  oint circleZ fun t => (x t).1 i ψ

def batch (x : K → FieldPin) : FieldPin :=
  ((fun i ψ => kProj ceiling (batchField x i ψ)), fun k => ∫ᶻ t, (x t).2 k ∂circleZ)

namespace DomainOn

variable {x : K → FieldPin} (hx : DomainOn primary x Set.univ)
include hx

theorem batch_cov : Covered primary 10 (batchField x) := by
  intro i hi
  unfold batchField
  apply ClearOn.integral
  oclear [hx.cov i hi]

theorem batch_half (hi : i ∈ active primary) (ψ) :
    batchField x i (ψ+K.pi) = reflect i 1 (batchField x i ψ) := by
  funext y
  simp only [reflect_half, batchField, oint_apply,
    fun t => (hx.dom t trivial).half hi ψ, integralZ_smul]

theorem domain : Domain primary (batch x) where
  off hi := by
    funext
    simp [batch, batchField, show ∀ t, _ from fun t => (hx.dom t trivial).off hi, oint_const,
      proj_zero]
  half hi ψ := by
    simp only [batch, hx.batch_half hi, proj_reflect _ _ (hx.batch_cov.soft hi _)]
  cov i hi := (hx.batch_cov i hi).proj (by norm_num) _
  cyclic := ⟨fun hi ψ _ hk => by
    simp only [batch, batchField, fun t => (hx.dom t trivial).cyclic.val hi ψ hk]⟩
  high hi ψ := Gal.kProj _ (hx.batch_cov.soft hi _)

theorem cell_batch (s : p.Sound primary) (hy : Domain primary y) (hi : i ∈ active primary) :
    cell p i y.1 (batch x).1 = ∫ᶻ t, cell p i y.1 (x t).1 ∂circleZ := by
  unfold cell
  rw [GenericAPI.FubiniTheory.integralZ_swap_finite]
  · congr 1
    funext ψ
    have c : ClearOn 10 (fun t => (x t).1 i ψ) circleZ.set := by oclear [hx.cov i hi]
    simp only [batch]
    rw [kip_proj (hy.high hi ψ) (hx.batch_cov.soft hi ψ), batchField,
      c.kip2_oint (hy.soft hi ψ).lifts, re_integralZ, integralZ_const_mul]
  · oclear (width := 10) [hx.cov i hi, hy.cov i hi, (s.mass hi).lifts]

theorem dot_batch (s : p.Sound primary) (hy : Domain primary y) :
    dot primary p y (batch x) = ∫ᶻ t, dot primary p y (x t) ∂circleZ := by
  unfold dot field pins
  rw [integralZ_add, integralZ_const_mul, integralZ_sum, integralZ_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun _ hi => hx.cell_batch s hy hi
  · simp [batch, integralZ_const_mul]

theorem lifts_dot (s : p.Sound primary) (hy : Domain primary y) :
    Lifts (fun t => dot primary p y (x t)) := by
  have l (i) (hi : i ∈ active primary) : Lifts (fun t => cell p i y.1 (x t).1) := by
    unfold cell
    oclear (width := 10) [hx.cov i hi, hy.cov i hi, (s.mass hi).lifts]
  unfold dot field pins
  oclear [l, hx.lifts]

end DomainOn

theorem dot_sep (s : p.Sound primary) (hx : Domain primary x) (hy : Domain primary y)
    (d : ∀ z, Domain primary z → dot primary p z x = dot primary p z y) : x = y := by
  refine sub_eq_zero.mp (definite s (hx.sub hy) ?_)
  have l := dot_add primary p (x-y) (x-y) y
  rw [sub_add_cancel, d _ (hx.sub hy)] at l
  simpa [energy] using l.symm

theorem Firm.batch_eigen (h : Firm primary p w) {x : K → FieldPin} {e : K}
    (hx : DomainOn primary x Set.univ)
    (eq : ∀ t, A primary p w (x t) = e • x t) :
    A primary p w (batch x) = e • batch x := by
  refine dot_sep h.sound (h.domA hx.domain) (hx.domain.smul _) fun y hy => ?_
  rw [h.symmA hy hx.domain, hx.dot_batch h.sound (h.domA hy), dot_smul, hx.dot_batch h.sound hy,
    ← integralZ_const_mul]
  congr 1
  funext t
  rw [← h.symmA hy (hx.dom t trivial), eq, dot_smul]

section

variable (hx : Domain primary x)
include hx

theorem Domain.whirl_periodic : PeriodicAngle fun t => Flow.whirl t x := by
  intro t n hn
  refine (hx.whirl _).ext (hx.whirl _) (fun i hi ψ => ?_) ?_
  · simp only [Flow.whirl, turn, ← add_assoc]; rw [hx.cyclic.val hi _ hn]
  · simp only [Flow.whirl, pitch, PeriodicAngle.sin t hn, PeriodicAngle.cos t hn]

theorem Domain.whirl_dom : DomainOn primary (fun t => Flow.whirl t x) Set.univ where
  dom _ _ := hx.whirl _
  cov i hi := by unfold Flow.whirl turn; oclear [hx.cov i hi]
  lifts := by
    apply LiftsOn.pi
    intro k
    fin_cases k <;> simp [Flow.whirl, pitch] <;> oclear

end

theorem DomainOn.smul {x : α → FieldPin} {c : α → K}
    (hx : DomainOn primary x s) (l : LiftsOn c s) :
    DomainOn primary (fun a => c a • x a) s where
  dom a ha := (hx.dom a ha).smul _
  cov i hi := by simp only [Prod.smul_fst, Pi.smul_apply]; oclear [hx.cov i hi]
  lifts := l.smul hx.lifts

def smear (k b : K) (x : FieldPin) (t : K) : FieldPin :=
  K.cos (k*t+b) • whirl t x

section
variable (hx : Domain primary x) {k : K} (hk : IntK k)
include hx

theorem smear_dom (k b) : DomainOn primary (smear k b x) Set.univ :=
  hx.whirl_dom.smul (by oclear)

include hk

theorem smear_periodic (b) : PeriodicAngle (smear k b x) := by
  intro t n hn
  rw [smear, smear, show whirl _ _ = _ from hx.whirl_periodic t hn,
    show k*(t + 2*K.pi*n)+b = k*t+b + 2*K.pi*(k*n) by ring, PeriodicAngle.cos _ (hk.mul hn)]

theorem smear_batch (b) (hi : i ∈ active primary) (ψ) :
    batchField (smear k b x) i ψ =
      K.cos (k*ψ) • oint circleZ (fun t => K.cos (k*t+b) • x.1 i t) +
      K.sin (k*ψ) • oint circleZ (fun t => K.sin (k*t+b) • x.1 i t) := by
  rw [← oint_smul, ← oint_smul, ← oint_add]
  funext y
  have p : PeriodicAngle (fun t => (smear k b x t).1 i ψ y) :=
    fun t _ hn => by simp only [smear_periodic hx hk b t hn]
  rw [batchField, oint_apply, oint_apply, ← circleZ_translate (-ψ) p]
  · congr 1
    funext t
    simp only [smear, whirl, Prod.smul_fst, turn, Pi.add_apply, Pi.smul_apply]
    rw [show k*(t+-ψ)+b = k*t+b + -(k*ψ) by ring, show ψ+(t+-ψ)=t by ring,
      K.cos_add, K.cos_neg, K.sin_neg]
    module
  · oclear (width := 10) [(smear_dom hx k b).cov i hi]

theorem smear_trig (b) : Static.Trig primary k (batch (smear k b x)).1 := by
  intro i hi
  simp only [batch, smear_batch hx hk b hi, proj_add, proj_smul]
  exact ⟨_, _, fun _ => rfl⟩

end

theorem Firm.kip (h : Firm primary p w) (hx : Domain primary x) (hi : i ∈ active primary) (ψ) :
    kip2 (w i ψ) ((A primary p w x).1 i ψ) = kip2 (w i ψ) (x.1 i ψ) := by
  rw [A_at _ _ _ hi, kip_proj (h.good hi ψ).gal ?_,
    kip2_add_right, kip_perp_zero (h.good hi ψ).unit,
    (h.seat hi ψ).kip (hx.soft hi ψ), add_zero]

  exact ((h.seat hi ψ).soft (hx.soft hi ψ)).add (h.edge_soft hx hi ψ)

theorem Tangent.tau_eq (h : Tangent primary w u) (hu : Fiber primary u) : tau w u = u := by
  funext i ψ
  by_cases hi : i ∈ active primary
  · exact perp_of (h.zero_at hi ψ)
  · simp [tau, hu.off hi, perp_zero]

theorem Tangent.A_eq (t : Tangent primary w x.1) (hx : Domain primary x) (p : Pairing)
    (hi : i ∈ active primary) (ψ) :
    (A primary p w x).1 i ψ = kProj ceiling (p.diagonal primary w i ψ (x.1 i ψ) +
      perp (w i ψ) (p.exchange primary w x.1 i ψ + p.pinOp i ψ x.2 (w i ψ))) := by
  rw [A_at _ _ _ hi, block, t.zero_at hi ψ, zero_smul, add_zero, hook, t.tau_eq hx.toFiber]

section
variable (h : Unmod primary p w) (hx : Domain primary x) {e : K}
  (he : e ≺ₖ[haze] 1) (eq : A primary p w x = e • x)
include h hx he eq

theorem eigen_tangent : Tangent primary w x.1 := by
  refine ⟨fun hi ψ => ?_⟩
  have r := (Firm.unmod h).kip hx hi ψ
  rw [eq, Prod.smul_fst, Pi.smul_apply, Pi.smul_apply, kip2_real_right] at r
  have ne : 1-e ≠ 0 := sub_ne_zero.mpr (fun r => he.lt.ne (congrArg _ r.symm))
  exact (smul_eq_zero.mp (by rw [sub_smul (1 : K) e, r, one_smul, sub_self])).resolve_left ne

theorem eigen_none {k} (hk : IntK k) (tr : Static.Trig primary k x.1) : x = 0 := by
  have t := eigen_tangent h hx he eq
  have sp : Static.Eigen primary p w k e x.1 x.2 := {
    int := hk
    trig := tr
    half := fun hi => hx.wave.half _ hi
    gal := hx.high
    tangent := t.zero_at
    station := fun hi ψ => by rw [← t.A_eq hx p hi, eq]; rfl
    moment := by rw [← A_pin _ _ x primary, eq]; rfl }
  obtain ⟨s, pin⟩ := Static.API.exclude h sp he
  exact hx.ext .zero (fun i hi ψ => by rw [s i hi]; rfl) pin

theorem eigen_null : x = 0 := by
  have f := Firm.unmod h
  have narrow (k b) (hk : IntK k) : batch (smear k b x) = 0 := by
    have d := smear_dom hx k b
    refine eigen_none h d.domain he (f.batch_eigen d (fun t => ?_)) hk (smear_trig hx hk _)
    rw [smear, A_smul, (Spun.uniform h.uniform).commute (.unmod h) f f hx,
      eq, whirl_smul, smul_comm]
  have z (k b) (hk : IntK k) :
      (∫ᶻ t, K.cos (k*t+b) * dot primary p x (whirl t x) ∂circleZ) = 0 := by
    have g := (smear_dom hx k b).dot_batch h.sound hx
    rw [narrow k b hk] at g
    simp_rw [smear, dot_smul] at g
    rw [← g]
    simpa using dot_smul primary p x x 0
  have m := real_mode_zero (hx.whirl_dom.lifts_dot h.sound hx) ?_
    (fun k hk => by simpa using z k 0 hk)
    (fun k hk => by simpa [K.cos_add] using z k (-(K.pi/2)) hk) 0
  · exact definite h.sound hx (by simpa [energy, whirl_id] using m)
  · intro t n hn
    exact congrArg _ (hx.whirl_periodic t hn)

end

theorem Stable.unmod (h : Unmod primary p w) : Stable primary p w where
  toFirm := Firm.unmod h
  mobile := ⟨1, Mobile.unmod h⟩
  gap := (Firm.unmod h).gap (.unmod h) fun _ hx _ => eigen_null h hx

/-! ## Axis reflections -/

def foldField (k : Fin 2) (u : States) : States :=
  fun i ψ => reflect i k (u i ψ)

def foldPin (k : Fin 2) (g : Pin) : Pin :=
  fun j => axisSign k (pinAxis j) * g j

def folded (k : Fin 2) (x : FieldPin) : FieldPin :=
  (foldField k x.1, foldPin k x.2)

theorem foldPin_zero (k) : foldPin k 0 = 0 := by funext; simp [foldPin]

theorem Fiber.fold (hu : Fiber primary u) (k) : Fiber primary (foldField k u) where
  off hi := by funext; simp [foldField, hu.off hi, reflect_zero]
  half hi ψ := by unfold foldField; rw [hu.half hi, reflect_comm]
  cov i hi := clear_reflect _ _ (hu.cov i hi)
  cyclic := ⟨fun hi ψ _ hn => by unfold foldField; rw [hu.cyclic.val hi ψ hn]⟩
  high hi ψ := gal_reflect _ _ (hu.high hi ψ)

theorem Domain.fold (hx : Domain primary x) (k) : Domain primary (folded k x) :=
  (hx.toFiber.fold k).domain _

theorem reflect_sum {α : Type} (s : Finset α) (f : α → Orbital) (i k) :
    reflect i k (∑ j ∈ s, f j) = ∑ j ∈ s, reflect i k (f j) := by
  simp [reflect, mirror_sum, Finset.smul_sum]

theorem soft_reflect {a : Orbital} (h : SoftZ a) (i k) :
    SoftZ (reflect i k a) :=
  o_smul _ (soft_mirror _ h)

namespace Backdrop
variable (h : Backdrop primary p w)
include h

theorem reflect_pin (ψ k j) :
    reflect .narrow k (p.pin ψ j (w .narrow ψ)) =
      axisSign k (pinAxis j) • p.pin ψ j (w .narrow ψ) := by
  have s := (h.good narrow ψ).soft
  rw [reflect, Pairing.pin, mirror_pinLead _ _ _ _ _ _ s,
    (h.good narrow ψ).centered.mirror_eq,
    pinLead_smul _ _ _ _ _ s, smul_comm, smul_smul (Species.axisParity _ _),
    Species.axisParity_mul, one_smul]

theorem fold_pinOp (i ψ k g) :
    p.pinOp i ψ (foldPin k g) (w i ψ) = reflect i k (p.pinOp i ψ g (w i ψ)) := by
  unfold Pairing.pinOp
  split
  · subst i
    rw [reflect_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [reflect_smul, h.reflect_pin, smul_smul, foldPin, mul_comm]
  · rw [reflect_zero]

theorem fold_moment (hu : Fiber primary u) (k) :
    p.moment w (foldField k u) = foldPin k (p.moment w u) := by
  funext j
  rw [foldPin, moment_eq, moment_eq, ← integralZ_const_mul]
  congr 1
  funext ψ
  unfold pinRow foldField
  have sf := (h.columns ψ j 0).soft
  rw [← kip_reflect .narrow k sf (soft_reflect (hu.soft narrow ψ) _ _),
    reflect_reflect, h.reflect_pin, kip2_real_left]
  simp; ring

theorem fold_exchange (hu : Fiber primary u) (hi : i ∈ active primary) (ψ k) :
    p.exchange primary w (foldField k u) i ψ =
      reflect i k (p.exchange primary w u i ψ) := by
  have mw := fun j (hj : j ∈ active primary) φ => (h.good hj φ).centered.mirror_eq k
  have mu : ∀ j ∈ active primary, ∀ φ,
      mirror k (u j φ) = j.axisParity k • foldField k u j φ :=
    fun _ _ _ => mirror_reflect ..
  have s := (h.good hi ψ).soft
  have nz := (Wide.width h.sound hi ψ).nz
  unfold Pairing.exchange
  rw [reflect, mirror_add, smul_add,
    h.sound.mirror_potential_cov hu.cov h.cov s nz k mu mw,
    h.sound.mirror_potential_cov h.cov hu.cov s nz k mw mu,
    ← Pairing.potential_smul_u, ← Pairing.potential_smul_u]
  rw [← reflect, h.reflect_fixed hi]

theorem fold_tau (hu : Fiber primary u) (k) :
    tau w (foldField k u) = foldField k (tau w u) := by
  apply (h.fiber_tau (hu.fold k)).toTrimmedField.ext
    ((h.fiber_tau hu).fold k).toTrimmedField
  intro i hi ψ
  unfold foldField tau
  rw [← perp_reflect _ _ (h.good hi ψ).soft (hu.soft hi ψ), h.reflect_fixed hi]

theorem fold_hook (hx : Domain primary x) (hi : i ∈ active primary) (ψ k) :
    hook primary p w (folded k x) i ψ = reflect i k (hook primary p w x i ψ) := by
  simp only [hook, folded, h.fold_tau hx.toFiber,
    h.fold_exchange (h.fiber_tau hx.toFiber) hi, h.fold_pinOp, reflect_add]

end Backdrop

theorem Firm.fold_A (h : Firm primary p w) (hx : Domain primary x) (k) :
    A primary p w (folded k x) = folded k (A primary p w x) := by
  refine (h.domA (hx.fold k)).ext ((h.domA hx).fold k) ?_ ?_
  · intro i hi ψ
    rw [A_at _ _ _ hi, h.fold_hook hx hi]
    simp only [folded, foldField, A_at _ _ _ hi]
    rw [← proj_reflect _ _ ?_, reflect_add, h.block_reflect hi (hx.soft hi ψ),
      ← perp_reflect _ _ (h.good hi ψ).soft ((h.covHook hx).soft hi ψ), h.reflect_fixed hi]
    exact ((h.seat hi ψ).soft (hx.soft hi ψ)).add (h.edge_soft hx hi ψ)
  · simp only [folded, A_pin, h.fold_moment hx.toFiber]

theorem Stable.fold_solve (h : Stable primary p w) (hx : Domain primary x) (k) :
    solve primary p w (folded k x) = folded k (solve primary p w x) := by
  apply h.unique (h.domSolve (hx.fold k)) ((h.domSolve hx).fold k)
  rw [h.right (hx.fold k), h.fold_A (h.domSolve hx), h.right hx]

/-! ## Preservation of lower bandwidth -/

variable {r : ℝ}

theorem lowHigh {a : Orbital} (hr : Bandwidth r) (ha : Band r a) : HighGal a :=
  gal_ceiling hr.1 (hr.2.trans_lt (by norm_num)) ha

theorem Domain.price (hx : Domain primary x) (hr : 0 ≤ r) (cx : Covered primary r x.1) :
    ∃ p, ∀ j : ℕ, Price (p - (j:ℝ)*r) (size primary j x) := by
  obtain ⟨p,hp⟩ := PriceFinite.exists_price (size primary 0 x)
  refine ⟨p,fun j => Price.add (Price.sum ?_) (Price.sum ?_)⟩
  · intro i hi
    obtain ⟨ψ,_,e⟩ := (peak_spec ((cx i hi).lifts_sob j)).1
    rw [← e]
    refine price_sob (cx.band hi ψ) hr ?_ j
    rw [← sob_zero (hx.soft hi ψ)]
    kgrow [hp, ((hx.top 0).caps.at_angle hi ψ).bound]
  · intro k _
    apply Price.abs
    apply Price.mono (p := p)
    · kgrow [hp, (hx.top 0).pin.at_index k]
    · exact sub_le_self _ (by positivity)

theorem Stable.wave (h : Stable primary p w) (hx : Domain primary x) (hr : 0 ≤ r)
    (cx : Covered primary r x.1) :
    ActiveWave primary r (solve primary p w x).1 where
  lifts := (h.domSolve hx).wave.lifts
  periodic := (h.domSolve hx).wave.periodic
  half := (h.domSolve hx).wave.half
  band i hi ψ := by
    obtain ⟨a,price⟩ := hx.price hr cx
    refine (band_iff_sob ((h.domSolve hx).soft hi ψ) hr).mpr ⟨a,fun j => ?_⟩
    kgrow [price j, ((h.bound (hx.top j)).caps.at_angle hi ψ).bound]

theorem Firm.low_A (h : Firm primary p w) (hx : Domain primary x)
    (t : Tangent primary w x.1) (hr : Bandwidth r) (c : Covered primary r x.1)
    (hi : i ∈ active primary) (ψ) :
    (A primary p w x).1 i ψ = p.diagonal primary w i ψ (x.1 i ψ) +
      perp (w i ψ) (p.exchange primary w x.1 i ψ + p.pinOp i ψ x.2 (w i ψ)) := by
  rw [t.A_eq hx p hi]
  apply Gal.proj
  apply lowHigh hr
  have cw := h.cov.widen hr.1
  have jt := h.sound.joint (S := (Set.univ : Set K))
  have d := jt.diagonal (fun _ _ => h.sound) (present_of_active hi) hr.1 cw.const
    (c i hi) (cw i hi) (by oclear)
  have e := jt.exchange (fun _ _ => h.sound) hi hr.1 cw.const c.const (ψ := id) (by oclear)
  have pa := jt.pinOp (fun _ _ => h.sound) (ψ := id) (by oclear)
    (cw i hi) (g := fun _ => x.2) (by oclear) i
  exact (d.add (clear_perp (cw i hi) (e.add pa))).band ψ trivial

/-! ## The transverse inverse -/

def input (primary : Bool) (w u : States) (a : Pin) : FieldPin :=
  (tau w (trimField primary u), a)

def trans (primary : Bool) (p : Pairing) (w u : States) (a : Pin) : FieldPin :=
  solve primary p w (input primary w u a)

theorem input_eq (w u a) (hi : i ∈ active primary) (ψ) :
    (input primary w u a).1 i ψ = perp (w i ψ) (u i ψ) := by
  simp [input, tau, trim_at hi]

theorem fiber_trim (hr : Bandwidth r) (hu : ActiveWave primary r u) :
    Fiber primary (trimField primary u) :=
  Fiber.of_trim u (hu.covered.widen (hr.2.trans (by norm_num))) hu.periodic
    (fun _ hi ψ => by funext; rw [reflect_half, hu.half _ hi])
    (fun _ hi ψ => lowHigh hr (hu.band _ hi ψ))

theorem exchange_trim (primary : Bool) (p : Pairing) (w u : States) (i ψ) :
    p.exchange primary w (trimField primary u) i ψ = p.exchange primary w u i ψ := by
  apply congrArg₂ (· + ·)
  · exact p.potential_congr _ _ _ _ (fun _ hi => trim_at hi u) (fun _ _ => rfl)
  · exact p.potential_congr _ _ _ _ (fun _ _ => rfl) (fun _ hi => trim_at hi u)

theorem moment_trim (primary : Bool) (p : Pairing) (w u : States) :
    p.moment w (trimField primary u) = p.moment w u := by
  unfold Pairing.moment; rw [trim_at narrow]

namespace Stable

variable (h : Stable primary p w) (hr : Bandwidth r) (hu : ActiveWave primary r u) (a : Pin)
include h hr hu

theorem domIn : Domain primary (input primary w u a) :=
  (h.fiber_tau (fiber_trim hr hu)).domain _

theorem domTrans : Domain primary (trans primary p w u a) :=
  h.domSolve (h.domIn hr hu a)

theorem rightTrans : A primary p w (trans primary p w u a) = input primary w u a :=
  h.right (h.domIn hr hu a)

theorem tangentTrans : Tangent primary w (trans primary p w u a).1 := by
  refine ⟨fun hi ψ => ?_⟩
  rw [← h.kip (h.domTrans hr hu a) hi ψ, h.rightTrans hr hu, input_eq _ _ _ hi,
    kip_perp_zero (h.good hi ψ).unit]

theorem waveTrans : ActiveWave primary r (trans primary p w u a).1 := by
  apply h.wave (h.domIn hr hu a) hr.1
  intro i hi
  change Clear r (fun ψ => _)
  simp_rw [input_eq _ _ _ hi]
  exact clear_perp ((h.cov.widen hr.1) i hi) (hu.covered i hi)

theorem solves : p.Solves primary w u a (trans primary p w u a).1 (trans primary p w u a).2 where
  tangent _ hi := (h.tangentTrans hr hu a).zero_at hi
  station _ hi ψ := by
    have e := h.low_A (h.domTrans hr hu a) (h.tangentTrans hr hu a) hr
      (h.waveTrans hr hu a).covered hi ψ
    rw [h.rightTrans hr hu, input_eq _ _ _ hi] at e
    rw [sub_sub, perp_sub, e, add_sub_cancel_right]
  pin := by rw [← A_pin _ _ _ primary, h.rightTrans hr hu]; rfl

theorem uniqueTrans {v g} (hv : ActiveWave primary r v) (e : p.Solves primary w u a v g) :
    (trimField primary v, g) = trans primary p w u a := by
  have d := (fiber_trim hr hv).domain g
  apply h.unique d (h.domTrans hr hu a)
  rw [h.rightTrans hr hu]
  refine (h.domA d).ext (h.domIn hr hu a) (fun i hi ψ => ?_) ?_
  · have t : Tangent primary w (trimField primary v) :=
      ⟨fun hi ψ => by rw [trim_at hi, e.tangent _ hi]⟩
    have c : Covered primary r (trimField primary v) :=
      fun i hi => by rw [trim_at hi]; exact hv.covered i hi
    rw [h.low_A d t hr c hi, input_eq _ _ _ hi]
    simp only [trim_at hi, exchange_trim, e.station i hi, sub_sub, perp_sub, sub_add_cancel]
  · rw [A_pin]
    exact (moment_trim ..).trans e.pin

theorem boundTrans (l : ∀ i ∈ active primary, ∀ ψ, sob j (u i ψ) ≲ₖ[haze] M) (m : SmallPin M a) :
    TopBound primary j M (trans primary p w u a) := by
  have d := h.domIn hr hu a
  apply h.bound
  refine ⟨d, ⟨d.cov, fun hi ψ => ?_⟩, m⟩
  rw [input_eq _ _ _ hi]
  exact (h.holds _ hi _).perp ⟨hu.covered.soft hi _, l _ hi _⟩

end Stable

theorem pitch_diff {a : Pin} (h : SmallPin M a) (t) : SmallPin (t*M) (pitch t a - a) := by
  have c : t.cos-1 ≲ₖ[haze] t := by
    apply KBound.of_abs_le; simpa using K.abs_cos_sub_cos_le t 0
  have s : t.sin ≲ₖ[haze] t := by
    apply KBound.of_abs_le; simpa using K.abs_sin_sub_sin_le t 0
  constructor; intro k
  fin_cases k <;> simp [pitch, KBound.zero]
  · convert (c.mul (h.at_index 2)).add (s.mul (h.at_index 3)) using 1; ring
  · convert (s.neg.mul (h.at_index 2)).add (c.mul (h.at_index 3)) using 1; ring

theorem Stable.turn_gap (h : Stable primary p w) (l : Stable primary q v)
    (sp : Spun primary t p q) (cw : Turned primary t w v)
    (d : Nearby primary p q w v δ)
    (b : TopBound primary j M x)
    (s : TopBound primary j L (whirl t (A primary p w x) - A primary p w x))
    (k : δ*M ≲ₖ[haze] L) :
    TopBound primary j L (whirl t x - x) := by
  apply l.inverse ((b.toDomain.whirl t).sub b.toDomain)
  rw [A_sub, sp.commute cw h.toFirm l.toFirm b.toDomain,
    ← sub_add_sub_cancel _ (A primary p w x)]
  exact s.add ((d.topA h.toFirm l.toFirm b).weaken k)

theorem Stable.shiftTrans (h : Stable primary p w) (l : Stable primary q v)
    (sp : Spun primary t p q) (cw : Turned primary t w v)
    (d : Nearby primary p q w v δ)
    (hr : Bandwidth r) (hu : ActiveWave primary r u) (a : Pin)
    (b : ∀ i ∈ active primary, ∀ ψ, sob (j+2) (u i ψ) ≲ₖ[haze] M)
    (m : SmallPin M a)
    (s : ∀ i ∈ active primary, ∀ ψ, sob j (u i (ψ+t) - u i ψ) ≲ₖ[haze] L) :
    TopBound primary j (|L| + (|δ| + |t|)*|M|)
      (whirl t (trans primary p w u a) - trans primary p w u a) := by
  let N := |L| + (|δ| + |t|)*|M|
  have k : δ*M ≲ₖ[haze] N := by unfold N; kgrow []
  apply h.turn_gap l sp cw d ((h.boundTrans hr hu a b m).down (by omega)) _ k
  rw [h.rightTrans hr hu]
  have inD := h.domIn hr hu a
  have sub := (inD.whirl t).sub inD
  refine ⟨sub, ⟨sub.cov, fun {i} hi ψ => ?_⟩, (pitch_diff m t).weaken (by unfold N; kgrow [])⟩
  simp only [Prod.fst_sub, Pi.sub_apply, whirl, turn, input_eq _ _ _ hi, ← cw.eq hi]
  have sf := hu.covered.soft hi
  have du : Holds j L (u i (ψ+t) - u i ψ) := ⟨(sf _).sub (sf _), s i hi ψ⟩
  have left := (l.holds j hi ψ).perp du
  have right := perp_diff (l.holds j hi ψ) (h.holds j hi ψ) (d.symm.diff _ hi _)
    (Holds.down ⟨sf ψ,b i hi ψ⟩ (by omega))
  rw [perp_sub] at left
  exact (left.weaken (by unfold N; kgrow [])).trans (right.weaken k)

/-- Solvers relative to a stationary branch. -/
def crew (b : Bool → Pairing → States) : Crew where
  branch := b
  trans n p := trans n p (b n p)
  solo n p := solo n p (b n p)

theorem Stable.transOK {b : Bool → Pairing → States} (h : Stable primary p (b primary p))
    (shift : ∀ {t δ}, p.Near (p.shift t) primary δ →
      ∃ q v, Stable primary q v ∧ Spun primary t p q ∧
        Turned primary t (b primary p) v ∧ Nearby primary p q (b primary p) v δ)
    (hr : Bandwidth r) (hu : ActiveWave primary r u) (a : Pin) :
    TransOK (crew b) primary p r u a where
  wave := h.waveTrans hr hu a
  solves := h.solves hr hu a
  unique hv e := by
    simp only [crew]
    rw [← h.uniqueTrans hr hu a hv e]
    exact ⟨fun _ hi => (trim_at hi _).symm, rfl⟩
  bound _ _ y m :=
    let k := h.boundTrans hr hu a y ⟨m⟩
    ⟨fun _ hi ψ => (k.caps.at_angle hi ψ).bound, k.pin.at_index⟩
  bound_shift _ _ _ _ _ n y m du _ hi ψ := by
    obtain ⟨_,_,l,sp,cw,d⟩ := shift n
    exact ((h.shiftTrans l sp cw d hr hu a y ⟨m⟩ du).caps.at_angle hi ψ).bound

theorem Patch.domTrans {p : α → Pairing} {w u : α → States} {a : α → Pin}
    (h : Patch primary p w s) (st : ∀ z ∈ s, Stable primary (p z) (w z))
    (cu : CoveredOn primary 10 u s) (l : LiftsOn a s)
    (hr : Bandwidth r) (hu : ∀ z ∈ s, ActiveWave primary r (u z)) :
    DomainOn primary (fun z => trans primary (p z) (w z) (u z) (a z)) s :=
  h.domSolve st ⟨fun _ hz => (st _ hz).domIn hr (hu _ hz) _, tau_cov h.ten (trim_cov cu), l⟩

/-! ## The stress test in the uniform distant chamber -/

theorem reflect_Y (i k j a) :
    reflect i k (yOp j a) = axisSign k j • yOp j (reflect i k a) := by
  rw [reflect, reflect, mirror_yOp, smul_comm, yOp_smul]

theorem reflect_P {a : Orbital} (i k j) (s : SoftZ a) :
    reflect i k (pOp j a) = axisSign k j • pOp j (reflect i k a) := by
  rw [reflect, reflect, mirror_pOp k j s, smul_comm, pOp_smul _ (soft_mirror _ s)]

theorem Patch.covOdd {p : α → Pairing} {w : α → States} (h : Patch primary p w s) :
    CoveredOn primary 0 (fun z => (p z).oddForce (w z)) s := by
  intro i hi
  unfold Pairing.oddForce
  oclear [h.cov i hi, h.joint.width h.sound i (present_of_active hi)]

namespace Firm

variable (h : Firm primary p w)
include h

theorem reflect_odd (hi : i ∈ active primary) (ψ k) :
    reflect i k (p.oddForce w i ψ) = axisSign k 1 • p.oddForce w i ψ := by
  rw [Pairing.oddForce, reflect_smul, reflect_sub, reflect_smul, reflect_smul,
    reflect_Y, reflect_P _ _ _ (h.good hi ψ).soft, h.reflect_fixed hi]
  module

theorem covOdd : Covered primary 1 (p.oddForce w) :=
  (h.const.covOdd.covered (Set.mem_univ (0:K))).widen zero_le_one

theorem half_odd (hi : i ∈ active primary) (ψ) :
    p.oddForce w i (ψ+K.pi) = reflect i 1 (p.oddForce w i ψ) := by
  rw [h.reflect_odd hi]
  unfold Pairing.oddForce
  rw [h.half hi, h.sound.width_half (present_of_active hi)]
  simp [axisSign, K.cos_add, K.sin_add]
  module

theorem waveOdd : ActiveWave primary 1 (p.oddForce w) where
  lifts i hi := by simpa using (h.covOdd i hi).lifts
  band _ hi := h.covOdd.band hi
  periodic i hi ψ _ hn := by
    unfold Pairing.oddForce
    rw [h.sound.width_periodic (present_of_active hi) ψ hn, h.cyclic.val hi ψ hn,
      PeriodicAngle.cos ψ hn, PeriodicAngle.sin ψ hn]
  half i hi ψ y := by rw [h.half_odd hi, reflect_half]

end Firm

theorem bandwidth_one : Bandwidth 1 := ⟨zero_le_one, le_rfl⟩

theorem Stable.fold_odd (h : Stable primary p w) :
    folded 0 (trans primary p w (p.oddForce w) 0) = trans primary p w (p.oddForce w) 0 := by
  have d := h.domIn bandwidth_one h.waveOdd 0
  rw [trans, ← h.fold_solve d]
  congr 1
  apply (d.fold 0).ext d _ (foldPin_zero 0)
  intro i hi ψ
  simp only [folded, foldField, input_eq _ _ _ hi]
  rw [← perp_reflect _ _ (h.good hi ψ).soft (h.covOdd.soft hi ψ), h.reflect_fixed hi,
    h.reflect_odd hi]
  simp [axisSign]

section
variable (h : Unmod primary p w)
include h

theorem odd_roll (hi : i ∈ active primary) (ψ t : K) :
    p.oddForce w i (ψ+t) =
      t.cos • p.oddForce w i ψ + t.sin • p.oddForce w i (ψ+K.pi/2) := by
  have c (t) := (Spun.uniform (t := t) h.uniform).width hi ψ
  unfold Pairing.oddForce
  rw [← c, ← c (K.pi/2), h.const hi (ψ+t), h.const hi ψ, h.const hi (ψ+K.pi/2)]
  simp [K.sin_add, K.cos_add]
  module

theorem odd_wave (t) :
    let x := trans primary p w (p.oddForce w) 0
    whirl t x = K.cos t • x + K.sin t • whirl (K.pi/2) x := by
  have l := Stable.unmod h
  have d := l.domTrans bandwidth_one l.waveOdd 0
  have b := l.domIn bandwidth_one l.waveOdd 0
  have r (t) := (Spun.uniform (t := t) h.uniform).commute (.unmod h) l.toFirm l.toFirm d
  refine l.unique (d.whirl _) ((d.smul _).add ((d.whirl _).smul _)) ?_
  rw [A_add, A_smul, A_smul, r, r, l.rightTrans bandwidth_one l.waveOdd]
  refine (b.whirl _).ext ((b.smul _).add ((b.whirl _).smul _)) (fun i hi ψ => ?_) ?_
  · simp only [whirl, turn, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      input_eq _ _ _ hi]
    rw [odd_roll h hi ψ t, perp_add, perp_smul, perp_smul, h.const hi (ψ+t), h.const hi ψ,
      h.const hi (ψ+K.pi/2)]
  · simp [whirl, input, pitch_zero]

end

theorem reflect_first (i a y) : reflect i 0 a y = a (arr2 (-y 0) (y 1)) := by
  simp [reflect, mirror, oPull, axisParity0, axis0]

theorem response (h : Unmod false p w) :
    Static.Response p w (trans false p w (p.oddForce w) 0).1 := by
  let x := trans false p w (p.oddForce w) 0
  have l := Stable.unmod h
  refine ⟨fun i _ => ⟨x.1 i 0,x.1 i (K.pi/2),fun ψ => ?_⟩,
    ⟨_,l.solves bandwidth_one l.waveOdd 0⟩, l.waveTrans bandwidth_one l.waveOdd 0, ?_⟩
  · simpa [whirl, turn] using congrArg (fun x : FieldPin => x.1 i 0) (odd_wave h ψ)
  · intro i _ ψ y
    simpa [folded, foldField, reflect_first] using congrArg (fun x => x.1 i ψ y) l.fold_odd

theorem lifts_column_cell {w : α → Orbital} {t : α → K} (cw : ClearOn 10 w s) (l : LiftsOn t s) :
    LiftsOn (fun a => ∫ᶻ x, let z := w a (arr2 x (t a)); (conj z * z).re) s := by
  refine LiftsOn.integralZ (by oclear (width := 10)) ?_
  rw [volumeZ_set]
  obtain ⟨u,c,p⟩ := exists_compactZ_of_price (A := K) (-10)
  refine ⟨u,c,Set.subset_univ _, fun a ha x _ hn => p x ?_⟩
  have nz : w a (arr2 x (t a)) ≠ 0 := by intro e; exact hn (by simp [e])
  simpa using ((cw.band a ha).support _ nz).apply 0

def cum (p : Pairing) (w : States) (t : K) :=
  ∫ᶻ x in 0..t, p.column w x

namespace Patch
variable {p : α → Pairing} {w : α → States} (h : Patch false p w s)
include h

theorem column {t : α → K} (l : LiftsOn t s) :
    LiftsOn (fun a => (p a).column (w a) (t a)) s := by
  refine LiftsOn.sum fun i hi => ?_
  have d : LiftsOn (fun a => (p a).width i 0) s := by
    oclear [h.joint.width h.sound i (present_of_active hi)]
  have nz := fun a ha => (Wide.width (h.sound a ha) hi 0).nz
  refine LiftsOn.mul (LiftsOn.div ?_ d nz) (lifts_column_cell ?_ (l.div d nz))
  · oclear [h.joint.mass i hi]
  · oclear [h.ten i hi]

theorem cumulative {t : α → K} (l : LiftsOn t s) :
    LiftsOn (fun a => cum (p a) (w a) (t a)) s := by
  refine IntegrationTheory.liftsOn_boxZ (by oclear) l ?_
  exact (h.fst.column (t := Prod.snd) (s := s ×ˢ Set.univ) (by oclear)).mono
    (fun _ hz => ⟨hz.1,trivial⟩)

theorem stress {v : α → States} (c : CoveredOn false 10 v s) :
    LiftsOn (fun a => (p a).stress (w a) (v a)) s := by
  have cl := h.fst.column (t := Prod.snd) (s := s ×ˢ Set.univ) (by oclear)
  have cp := h.fst.cumulative (t := Prod.snd) (s := s ×ˢ Set.univ) (by oclear)
  unfold cum at cp
  refine LiftsOn.sum fun i hi => LiftsOn.integralZ_finite ?_
  refine LiftsOn.mul ?_ (LiftsOn.integralZ ?_ ?_)
  · oclear [h.joint.mass i hi]
  · oclear (width := 10) [h.ten i hi, c i hi, h.joint.width h.sound i (present_of_active hi), cl, cp]
  · rw [volumeZ_set]
    obtain ⟨u,co,k⟩ := exists_compactZ_of_price (A := Y) (-10)
    refine ⟨u,co,Set.subset_univ _, fun a ha y _ hn => k y ?_⟩
    by_contra g
    have e : w a.1 i a.2 y = 0 := by
      by_contra nz
      exact g (((h.ten.covered ha.1).band hi _).support _ nz)
    have f : v a.1 i a.2 y = 0 := by
      by_contra nz
      exact g (((c.covered ha.1).band hi _).support _ nz)
    exact hn (by simp [e,f])

theorem response (st : ∀ z ∈ s, Stable false (p z) (w z)) :
    LiftsOn (fun z => (p z).stress (w z)
      (trans false (p z) (w z) ((p z).oddForce (w z)) 0).1) s :=
  h.stress (h.domTrans st (h.covOdd.widen (by norm_num)) (by oclear)
    bandwidth_one (fun _ hz => (h.firm _ hz).waveOdd)).cov

end Patch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow

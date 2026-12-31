module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Refrain

/-!
# Low transfer and crossing traces

ADS hstable. When k has price zero, lead the small-mixer
term by the profile kernel. Dyad masses and trap terms simplify
using the explicit tapers; here even after tilting the integral
against the broad window is exactly the thread mass.

* `approxNote` and `leadCard`.
* `Spool.sustain`: frequency differences for the approximation to
  `score`.
* `readout`: specialization of crossing probe to two quadratures.
* `Spool.corner`: low-mass simple crossing estimate from cusp.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Sideband Edge

/-! ## Low / mode conditions -/

structure LowMode (k : K) : Prop where
  int : IntK k
  price : Price 0 k

variable {p q : Pair} {k ξ : K} {X : Desk}

namespace Spool
variable (l : Spool r m ℓ)
include l

theorem low_close (c : LowMode k) : Close r k :=
  ⟨c.int,c.price.mono (by price [l.positive])⟩

theorem low_tilt (c : LowMode k) : High 0 (ℓ*k) := by
  zprice [c.price,l.price,l.positive]

theorem low_bump (c : LowMode k) : Price (2*r) (bump ℓ k) := by
  unfold bump; zprice [l.price,c.price]

end Spool

/-! ## Center lead -/

def trapRow (p q : Pair) (X : Desk) (θ : K) : State :=
  logTrap (p.a.width X.1) (q.a.width X.2) (p.a.L.σ * θ/2) q.u q.v p.u

def trapTerm (p q : Pair) (X : Desk) (θ : K) : KC := kip2 p.v (trapRow p q X θ)

def ff (p q : Pair) (X : Desk) := p.a.f X.1 * q.a.f X.2

def massPair (p q : Pair) := kip2 p.v p.u * kip2 q.v q.u

abbrev trapped (p q : Pair) := (p.a.bowl 0).Opp (q.a.bowl 0)

def pool (p q : Pair) (X : Desk) (θ k : K) :=
  (1 - K.cos θ) • (KC.phase (k*θ) * trapTerm p q X θ)

def surf (ℓ k : K) (p q : Pair) (θ : K) :=
  coast .flat (ℓ^10) ℓ p.a.L q.a.L θ • KC.phase (k*θ)

open Classical in
def approxNote (ℓ k : K) (p q : Pair) (X : Desk) (θ : K) : KC :=
  ff p q X • (surf ℓ k p q θ * massPair p q -
    if trapped p q then pool p q X θ k else 0)

namespace Pure

private theorem trap_scale (u v w z : State) (a b θ : K) (i j k l : KC) :
    kip2 (j • v) (logTrap a b θ (k • w) (l • z) (i • u)) =
      i * conj j * (k * conj l * kip2 v (logTrap a b θ w z u)) := by
  rw [← logTrapβ_nil, logTrapβ_smul_u, logTrapβ_smul_w, logTrapβ_smul_v, logTrapβ_nil,
    kip2_smul_right,kip2_smul_left,kip2_smul_right,kip2_smul_right]
  simp only [mul_assoc]

variable [Rack] (hm : 0 < m) (hx : X ∈ zone p q) (hf : High 0 ξ)
include hm hx hf

theorem trap_eq (α β : K) :
    (chord m p q X ξ α β).centerTrap = ff p q X • trapTerm p q X (α-β) := by
  rw [ff, mul_smul, ← beat_mass (ξ := ξ) (η := 0) hm hx.1 (by rwa [sub_zero])]
  refine integralZ_congr' (fun t _ => ?_)
  rw [← beat_mass (ξ := 0) (η := ξ) hm hx.2 (by rw [zero_sub]; exact hf.neg),
    ← integralZ_const_mul_c]
  refine integralZ_congr' (fun t' _ => ?_)
  simp only [chord,std_top hx.1,std_bot hx.1,std_top hx.2,std_bot hx.2]
  exact trap_scale ..

theorem chord_lead (ℓ k α β : K) :
    KC.phase (k*(α-β)) * (chord m p q X ξ α β).flatLead ℓ = approxNote ℓ k p q X (α-β) := by
  rw [Chord.flatLead, trap_eq hm hx hf]
  simp only [chord,std_mass hm hx.1 (show High 0 (ξ-0) by rwa [sub_zero]),
    std_mass hm hx.2 (show High 0 (0-ξ) by rw [zero_sub]; exact hf.neg)]
  classical
  let θ := α-β
  change KC.phase (k*θ) * (coast .flat (ℓ^10) ℓ p.a.L q.a.L θ •
    ((p.a.f X.1 • kip2 p.v p.u) * (q.a.f X.2 • kip2 q.v q.u)) -
    if trapped p q then (1-K.cos θ) • (ff p q X • trapTerm p q X θ) else 0) =
    approxNote ℓ k p q X θ
  simp only [approxNote, massPair,surf,pool,ff,KC.smul_def,KC.ofK_mul]
  split <;> ring

end Pure

theorem ff_price (hx : X ∈ zone p q) : ExactPrice 0 (ff p q X) := by
  unfold ff
  zprice [hx.1.price_f,hx.2.price_f]

theorem ratio_price (hx : X ∈ zone p q) : Price (0-0) (p.a.width X.1 / q.a.width X.2) := by
  zprice [hx.1.width_exact,hx.2.width_exact]

theorem fit_norm_price [Rack] {u : State} (hu : Sideband.Fit u) :
    Price 0 (knorm2 u) :=
  (hu.band.price_knorm2 hu.price).mono (by simp)

theorem fit_kip [Rack] {u v : State} (hu : Sideband.Fit u) (hv : Sideband.Fit v) :
    Price 0 (kip2 u v) :=
  (hu.band.softZ.integrableZ.price_kip2 hv.band.softZ.integrableZ
    (fit_norm_price hu) (fit_norm_price hv)).mono (by price [])

abbrev leadCard (ℓ k : K) (p q : Pair) : Paper :=
  Function.uncurry (lead ℓ k p q)

open Classical in
theorem lead_eq (ℓ k : K) (p q : Pair) (X : Desk) :
    leadCard ℓ k p q X = ff p q X • (Sideband.delay ℓ k p.a q.a * massPair p q -
      if trapped p q then tide k p q X.1 X.2 else 0) := by
  rw [massPair,← mul_assoc]; rfl

namespace Duet

variable [Rack] (h : Duet p q)
include h

theorem mass_price : Price 0 (massPair p q) := by
  unfold massPair
  zprice [fit_kip h.pv h.pu,fit_kip h.qv h.qu]

variable [QuadTheory]

section
variable (hx : X ∈ zone p q)
include hx

omit [Rack] in
theorem trap_band (θ : K) : Band 0 (trapRow p q X θ) :=
  band_logTrapβ h.qu.band h.qv.band h.pu.band le_rfl le_rfl hx.1.width_exact.ne_zero
    hx.2.width_exact.ne_zero (ratio_price hx) [] _

omit [Rack] in
theorem lifts_row :
    LiftsOn (Function.uncurry (trapRow p q X)) (Set.univ ×ˢ Set.univ) :=
  liftsOn_logTrapβ (LiftsOn.id.snd.post h.qu.band.lifts) (LiftsOn.id.snd.post h.qv.band.lifts)
    (LiftsOn.id.snd.post h.pu.band.lifts) (.const _) (.const _)
    ((LiftsOn.mul (.const _) .id).div (.const _) (fun _ _ => two_ne_zero))
    (fun _ _ => h.qu.band) (fun _ _ => h.qv.band) (fun _ _ => h.pu.band)
    (fun _ _ => hx.1.width_exact.ne_zero) (fun _ _ => hx.2.width_exact.ne_zero)
    (fun _ _ => ratio_price hx) []

theorem pool_lifts (k : K) : Lifts (fun θ => pool p q X θ k) :=
  ((LiftsOn.const _).sub LiftsOn.id.cos).smul
    (((LiftsOn.const _).mul LiftsOn.id).phase.mul
      (liftsOn_kip2 (LiftsOn.id.snd.post h.pv.band.lifts) (h.lifts_row hx)
        (fun _ _ _ hx _ => h.pv.band.support _ hx)))

theorem approx_lifts [CLogTheory] (he : 0 < ℓ) (k : K) : Lifts (approxNote ℓ k p q X) := by
  have d : Lifts (surf ℓ k p q) :=
    (coast_lifts .flat (pow_pos he _) ..).smul (((LiftsOn.const _).mul .id).phase)
  refine (LiftsOn.const _).smul ((d.mul (.const _)).sub ?_)
  by_cases g : trapped p q
  · simp only [ite_eq_left g]; exact h.pool_lifts hx k
  · simp only [ite_eq_right g]; exact .const _

end

section
variable {v : K → Desk} (x : LineArc p.a (fun t => (v t).1))
  (y : LineArc q.a (fun t => (v t).2))
include x y

theorem pool_arc (θ k : K) : Arc (fun t => pool p q (v t) θ k) := by
  have m t (ht : t ∈ delta) : v t ∈ zone p q := ⟨x.clear t ht,y.clear t ht⟩
  have wx := x.width
  have wy := y.width
  have a : Arc (fun t => trapRow p q (v t) θ) :=
    arc_logTrapβ (.const _) (.const _) (.const _) wx.arc wy.arc (.const _)
      (fun _ _ => h.qu.band) (fun _ _ => h.qv.band) (fun _ _ => h.pu.band)
      le_rfl le_rfl (ratio_price (m _ zero_mem_delta))
      (fun _ ht => by rw [mul_zero]; exact wx.ratio ht)
      (fun _ ht => by rw [mul_zero]; exact wy.ratio ht)
      (fun _ _ => by rw [sub_self]; zprice []) []
  exact (Arc.const _).smul ((Arc.const _).mul
    (arc_kip2 (.const _) a (fun _ _ => h.pv.band.softZ.integrableZ)
      (fun _ ht => (h.trap_band (m _ ht) θ).softZ.integrableZ)))

theorem lead_arc (ℓ k : K) : Arc (fun t => leadCard ℓ k p q (v t)) := by
  simp only [lead_eq]
  refine (x.freq.arc.mul y.freq.arc).smul ((Arc.const _).sub ?_)
  by_cases g : trapped p q
  · simp only [ite_eq_left g]
    exact arc_integralZ_finite (fun _ _ => h.pool_arc x y _ k)
      (fun _ ht => (h.pool_lifts (X := _) ⟨x.clear _ ht,y.clear _ ht⟩ k).restrict _)
  · simp only [ite_eq_right g]; exact .const _

end

theorem lead_smooth (ℓ k : K) {d : ℝ} (hd : 0 ≤ d) :
    Smooth (zone p q) d (leadCard ℓ k p q) := by
  intro A X hx
  obtain ⟨dx,dy⟩ := Dither.axes d A X
  have m t ht := factor_mem A spread_zone hd hx (t := t) ht
  exact h.lead_arc ⟨fun _ ht => (m _ ht).1,dx.arc⟩ ⟨fun _ ht => (m _ ht).2,dy.arc⟩ ℓ k

end Duet

/-! ## Approximation -/

theorem Hot.single {w : K → K} (h : Hot w) : Weight (fun z => w z.2) :=
  ⟨fun _ => h.pos _,LiftsOn.id.snd.post h.lifts,by simp only [avg,circleZ_const]; exact h.total⟩

abbrev silk : Lane := .silk .flat

namespace Spool

variable [Rack] [CLogTheory] (l : Spool r m ℓ) (h : Duet p q)
include l h

section
variable (c : LowMode k) (hx : X ∈ zone p q)
include c hx

omit [Rack] in
theorem surf_error :
    Price (10*r) (Sideband.delay ℓ k p.a q.a - integralZ circleZ (surf ℓ k p q)) := by
  have e := delay_approx le_rfl (gutters (h.geometry hx) hx.1.valid)
    (PeriodicAngle.phase.comp_neg.comp_mul c.int)
    (.phase (.neg (.mul (.const _) .id))) (q := 0) (fun _ => by zprice [])
    (pow_pos l.pos 10) (show Price (10*r) _ by zprice [l.price]) .flat ℓ 0
  simp only [delayClip,zero_sub,mul_neg,neg_neg,sub_zero,add_zero] at e
  exact e

theorem approx_error :
    Price (10*r) (leadCard ℓ k p q X - integralZ circleZ (approxNote ℓ k p q X)) := by
  classical
  have e :
      (∫ᶻ θ, if trapped p q then pool p q X θ k else 0 ∂circleZ) =
      if trapped p q then tide k p q X.1 X.2 else 0 := by
    by_cases g : trapped p q
    · simp only [ite_eq_left g]; rfl
    · simp only [ite_eq_right g,integralZ_zero]
  unfold approxNote
  rw [lead_eq,integralZ_smul,integralZ_sub,e,integralZ_mul_const_c,← smul_sub,
    sub_sub_sub_cancel_right,← sub_mul]
  zprice [ff_price hx,l.surf_error h c hx,h.mass_price]

end

variable [QuadTheory] [EdgeTheory]

section
variable (c : LowMode k) (hx : X ∈ zone p q)
include c hx

theorem verse_error (θ β : K) :
    Price (r-tax m) ((silk.weight ℓ p.a.L q.a.L θ)⁻¹ •
      (verse r m ℓ k (arrange p q (ℓ*k) 0 X) (β,θ) - approxNote ℓ k p q X θ)) := by
  let a := joinChord m (arrange p q (ℓ*k) 0 X) (θ+β) β
  have d := l.arranged h (l.low_close c) (b := 0) (by zprice []) hx
  have g := l.joined_good d (θ+β) β
  have z : Chart silk m a :=
    ⟨g.x,g.y,⟨g.frame,(gutters (h.geometry hx) hx.1.valid).mono l.nonneg,
      fun h => (by cases h)⟩⟩
  have er := l.value_error z (matched ..) (fun _ => l.joined_cross d (θ+β) β)
  have eq : KC.phase (k*θ) * silk.center ℓ a = approxNote ℓ k p q X θ := by
    have e := Pure.chord_lead l.active hx (l.low_tilt c) ℓ k (θ+β) β
    rw [add_sub_cancel_right,← Pure.chord_eq] at e
    exact e
  have weight : silk.weight ℓ p.a.L q.a.L θ = silk.cost ℓ a := by
    have t : a.θ = θ := add_sub_cancel_right ..
    rw [Lane.cost,t]; rfl
  show Price _ (_ • (KC.phase (k*θ) * silk.value r m ℓ a - _))
  rw [← eq, weight,← mul_sub, ← mul_smul_comm]
  zprice [er]

theorem refrain_ideal_error :
    Price (r-tax m) (refrain r m ℓ k p q 0 X - leadCard ℓ k p q X) := by
  have d := l.arranged h (l.low_close c) (b := 0) (by zprice []) hx
  have e := (l.weight_hot silk p.a.L q.a.L).single.bound
    ((l.verse_lifts d joined).sub (LiftsOn.id.snd.post (h.approx_lifts hx l.pos k)))
    (fun z => l.verse_error h c hx z.2 z.1)
  rw [avg_sub] at e
  have a : avg (fun z => approxNote ℓ k p q X z.2) =
      integralZ circleZ (approxNote ℓ k p q X) := by simp only [avg,circleZ_const]
  rw [a] at e
  rw [← sub_sub_sub_cancel_right _ _ (integralZ circleZ (approxNote ℓ k p q X))]
  exact e.sub ((l.approx_error h c hx).mono (by price [l.active,l.room]))

end

variable (c : LowMode k)
include c

omit [CLogTheory] in
theorem refrain_low_move (hx : X ∈ zone p q) :
    Price (2*r-toll m) (refrain r m ℓ k p q (bump ℓ k) X - refrain r m ℓ k p q 0 X) :=
  (l.refrain_dilate h (l.low_close c) hx
    (fun _ hb => l.refrain_price h (l.low_close c) hb hx)
    (l.low_bump c)).mono (by price [])

theorem sustain :
    SmoothPrice (zone p q) (toll m) (r-tax m)
      (refrain r m ℓ k p q (bump ℓ k) - leadCard ℓ k p q) := by
  refine ⟨(l.refrain_actual_smooth h (l.low_close c)).sub
    (h.lead_smooth ℓ k l.toll_nonneg),?_⟩
  intro X hx
  rw [Pi.sub_apply,← sub_add_sub_cancel _ (refrain r m ℓ k p q 0 X)]
  exact ((l.refrain_low_move h c hx).mono (by price [l.active,l.room])).add
    (l.refrain_ideal_error h c hx)

theorem score_low [RibbonTheory] {s : Stencil} (w : SetMark ℓ p q s) :
    Price (r - tick m 61) (s.atMark (scoreCard ℓ k p q - leadCard ℓ k p q)) := by
  rw [s.sub,score_split s r m,w.congr (l.light_eq h (l.low_close c)),
    add_sub_assoc,← s.sub]
  exact ((l.marked_dark h (l.bump_step (l.low_close c)) w).mono (l.large_min s)).add
    ((w.pay l.toll_nonneg (l.sustain h c)).mono (by price [l.active,s.cost_two l.toll_nonneg]))

end Spool

/-! ## Traces at crossing -/

abbrev meet (p q : Pair) := (p.a.bowl 0).root (q.a.bowl 0)
abbrev spanK (p q : Pair) := (p.a.bowl 0).span (q.a.bowl 0)

def horizontal (p q : Pair) (z w : Y) : K :=
  p.a.L.σ*z 0 - q.a.L.σ*w 0

def onChord (p q : Pair) (g : K → K → KC) (z w : Y) : KC :=
  g (horizontal p q z w) (z 1+w 1)

/-- A quadrature. -/
structure Mic where
  angle : K
  span : K

namespace Mic

def left (p q : Pair) : Mic := ⟨meet p q / 2, spanK p q⟩
def right (p q : Pair) : Mic := ⟨-(meet p q / 2), spanK p q⟩

def pos (v : Mic) (p : Pair) := p.a.L.β * K.cos v.angle - v.span/2
def freq (v : Mic) (p : Pair) (x : K) := - K.sin v.angle / p.a.f x

def dens (v : Mic) (p : Pair) (x y z : K) : State :=
  qDens (v.pos p) (v.freq p x) (p.a.env p.u y) (p.a.env p.v z)

end Mic

/-- Kernel on disruptions tested against two densities. -/
def monitor (F : Y → Y → KC) (u v : State) : KC :=
  ∫ᶻ z, ∫ᶻ w, F z w * (u z * v w)

def leftD (p q : Pair) (b x : K) := (Mic.left p q).dens p x (x+b) x
def rightD (p q : Pair) (b y : K) := (Mic.right p q).dens q y y (y+b)

def meter (p q : Pair) (g : K → K → KC) (b : K) (X : Desk) :=
  monitor (onChord p q g) (leftD p q b X.1) (rightD p q b X.2)

def readout (p q : Pair) (g : K → K → KC) (b : K) (X : Desk) :=
  (ff p q X * (1-K.cos (meet p q))) • meter p q g b X

abbrev seat (m : ℝ) (p q : Pair) (ξ b : K) (X : Desk) (β : K) :=
  joinChord m (arrange p q ξ b X) 0 β

theorem slope_root [CLogTheory] (d : Chord) (h : d.θ = d.root) : d.slope = d.span := by
  have e := CLogTheory.root_spec d.x.bowl d.y.bowl
  rw [Chord.slope,h,Chord.root,Chord.span,← e.2.1,← e.2.2]
  generalize _ / (2:K) = θ; generalize d.x.bowl.span _ = s
  calc
    _ = (K.sin θ ^ 2 + K.cos θ ^ 2)*s := by ring
    _ = s := by rw [K.sin_sq_add_cos_sq,one_mul]

theorem readout_eq [Rack] [CLogTheory] (hm : 0 < m)
    {f : K} (h : High 0 (f+ξ)) (p q : Pair) (b : K) (X : Desk) (β : K) (g : K → K → KC) :
    ((seat m p q ξ b X β).set (meet p q)).probe f g = readout p q g b X := by
  let u := arrange p q ξ b X
  let d := joinChord m u (meet p q + β) β
  have e : d.θ = meet p q := add_sub_cancel_right ..
  have he : d.slope = spanK p q := slope_root d e
  have L : d.x.traceDensity d.posX d.freqX f = leftD p q b X.1 := by
    have s : High 0 (f+(u.x.ξ-u.z.ξ)) :=
      show High 0 (f+(ξ-0)) by rwa [sub_zero]
    change (twoSpots m u.x u.z _).traceDensity _ _ _ = _
    rw [Blend.trace hm s,Chord.posX,Chord.freqX,e,he,← neg_div]
    rfl
  have R : d.y.traceDensity d.posY d.freqY (-f) = rightD p q b X.2 := by
    have s : High 0 (-f+(u.y.ξ-u.w.ξ)) :=
      show High 0 (-f+(0-ξ)) by rw [zero_sub,← neg_add]; exact h.neg
    change (twoSpots m u.y u.w _).traceDensity _ _ _ = _
    have a : K.cos (meet p q/2) = K.cos (-(meet p q/2)) := (K.cos_neg _).symm
    have c : K.sin (meet p q/2) = - K.sin (-(meet p q/2)) := by rw [K.sin_neg,neg_neg]
    rw [Blend.trace hm s,Chord.posY,Chord.freqY,e,he,a,c]
    rfl
  change d.probe f g = _
  rw [Chord.probe,L,R,Chord.wt,e]
  simp only [mul_assoc]
  rfl

theorem seat_cusp [Rack] [CLogTheory] (hm : 0 < m) (h : High 0 ξ)
    (p q : Pair) (X : Desk) (β : K) (ℓ k : K) :
    (seat m p q ξ 0 X β).cusp ℓ (-k) = Sideband.cusp ℓ k p q X.1 X.2 := by
  have e : (seat m p q ξ 0 X β).root = meet p q := rfl
  rw [Chord.cusp,e,neg_mul,neg_neg,readout_eq hm (by rwa [zero_add]),readout,
    mul_smul_comm,smul_smul,← mul_assoc]
  simp only [meter,leftD,rightD,add_zero,monitor,onChord,Sideband.cusp,KC.smul_def]
  rfl

def gate (ℓ k s x y : K) : KC :=
  let u := 2*ℓ/s
  K.exp (-(|k| * u * |y|)) • KC.phase (-k*u*x)

/-- Simple-edge high-mode contribution. -/
def rasp (ℓ k : K) (p q : Pair) (b : K) : Paper :=
  fun X => (2*|k|)⁻¹ • (KC.phase (k*meet p q) *
    readout p q (gate ℓ k (spanK p q)) b X)

theorem seat_edge [Rack] [CLogTheory] (hm : 0 < m)
    (p q : Pair) (X : Desk) (β b ℓ k : K) :
    (seat m p q (ℓ*k) b X β).edge ℓ (-k) = rasp ℓ k p q b X := by
  have e : (seat m p q (ℓ*k) b X β).root = meet p q := rfl
  rw [Chord.edge,e,abs_neg,neg_mul,neg_neg,
    readout_eq hm (by rw [mul_neg,neg_add_cancel]; zprice [])]
  rfl

abbrev Separate (p q : Pair) := 1 ≲ₖ[haze] p.a.L.τ - q.a.L.τ

theorem Separate.ne (h : Separate p q) : p.a.L ≠ q.a.L := by
  intro e
  have t := h.nz one_ne_zero
  rw [e,sub_self] at t
  exact t rfl

/-! ## Corner rule -/

namespace Spool

variable (l : Spool r m ℓ)
include l

theorem sep_low (hs : Separate p q) :
    Low (smallW m) (p.a.L.τ - q.a.L.τ) :=
  (haze_low hs).mono (by price [l.active])

variable [Rack] [QuadTheory] (h : Duet p q)
include h

theorem mass_seat (hx : X ∈ zone p q) (β : K) (hf : High 0 ξ)
    (g : (seat m p q ξ 0 X β).Good (smallW m) (bigW m)) :
    (seat m p q ξ 0 X β).x.mass = kip2 p.v p.u ∧
    (seat m p q ξ 0 X β).y.mass = kip2 q.v q.u := by
  rw [seat,Pure.chord_eq] at g ⊢
  exact ⟨Pure.mass l.active hx.1 (show High 0 (ξ-0) by rwa [sub_zero]) h.pu h.pv g.x,
    Pure.mass l.active hx.2 (show High 0 (0-ξ) by rw [zero_sub]; exact hf.neg) h.qu h.qv g.y⟩

variable [EdgeTheory] [CLogTheory] (hs : Separate p q) (c : LowMode k)
    (hy : Price r (kip2 p.v p.u)) (hz : Price r (kip2 q.v q.u))
include hs c hy hz

theorem cusp_est (hx : X ∈ zone p q) :
    Price (3*r/2 - toll m)
      (refrain r m ℓ k p q 0 X - Sideband.cusp ℓ k p q X.1 X.2) := by
  have d := l.arranged h (l.low_close c) (b := 0) (by zprice []) hx
  refine l.singing_sub d joined (fun β => ?_)
  rw [stanza_mode,← seat_cusp l.active (l.low_tilt c) _ _ _ β]
  have g : (seat m p q (ℓ*k) 0 X β).Good _ _ := l.joined_good d _ _
  obtain ⟨a,b⟩ := l.mass_seat h hx β (l.low_tilt c) g
  refine l.law.low_cross g (matched ..) (l.joined_cross d _ _) (l.sep_low hs)
    ?_ ?_ c.int.neg ?_
  · rw [a]; exact hy.mono (by price [l.active])
  · rw [b]; exact hz.mono (by price [l.active])
  · exact c.price.neg.mono (by price [l.active])

theorem corner [RibbonTheory] (hx : X ∈ actual ℓ p q) :
    Price (3*r/2 - toll m)
      (scoreCard ℓ k p q X - Sideband.cusp ℓ k p q X.1 X.2) := by
  have g := l.low_close c
  have a := actual_zone hx
  rw [l.score_ne h (l.bump_step g) hs.ne hx,l.light_eq h g hx,
    ← sub_add_sub_cancel _ (refrain r m ℓ k p q 0 X)]
  exact ((l.refrain_low_move h c a).mono (by price [l.positive])).add
    (l.cusp_est h hs c hy hz a)

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

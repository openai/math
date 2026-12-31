module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Primer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Energy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotNodes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

/-!
# Precision on a ray segment

Finish the RetKit milestone by the sharp discrepancy estimate.
One early shot, one emission epoch, a clean low variation around
calibration input. Comparison from `Session` gives the canonical
variation wave and comparison identifying it with actual variation
plus corrections. Analyze that canonical wave under SZ:

* Resonant variation density: sharp value estimate on prism from
  Canon at a resonant pixel, thus also amplitude estimate there by
  interpolation.
* Ret sharp propagation: outgoing amplitude near target controlled
  to the sharp cost. And multiplier law: variation wave approximated
  by multiplier (incoming multiplier minus i times a ray integral)
  times **full nominal** wave.
* At Q target: identify this multiplier with the discrepancy.
  This uses the central frequency geometry and a change of
  variables along ray for the phase term.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

noncomputable section

open scoped BdRewrite Dominance EvRW Price

open ER Canon
open scoped Accelerate

open Ep (K l j Prism linLowLF lineScene BurstKit ToneKit PrintKit)
open Ep (nom dPrint dCanon printFix printObs printBias calBurst)
open Session

variable [Epoch] {c : Tint} {q : ℋ (Seat c)} {k : ℋ (X 3)} {b : ℋ Glyph}
variable {i : ℋ ℤ} {x : ℋ (X 4)}

/-! ## Specialization for the sharp estimates; quantities for the discrepancy computation -/

section
variable [Cur]

/-- Canonical wave coefficient variation. -/
abbrev varEq (c : Tint) (i : ℤ) (a : LF) :=
  (nom c.sender).dp ((printFix i a).trim (nom c.sender) (dPrint false i a))

/-- Canonical variation density. -/
abbrev Seat.varPaint (q : Seat c) (k : X 3) (b : Glyph) (i : ℤ) (a : LF) :=
  q.density k b ((live q i a).fresh c i)

end

/-- The result of synthesis. -/
def Duet (q : ℋ (Seat c)) (k : ℋ (X 3)) (b : ℋ Glyph)
    (i : ℋ ℤ) (a : ℋ LF) (w : ℋ CT) (V : ℋ (Packet.CF (Fin 4))) : Prop :=
  Compared c.x c.h (nom c.sender) (dPrint false i a) (printFix i a)
    (q.front k) ((live q i a).record q i k b) ((live q i a).run q i k b) w V

variable {a : ℋ LF} {d : ℝ}
variable {w : ℋ CT} {V : ℋ (Packet.CF (Fin 4))}

theorem Duet.pair (p : Duet q k b i a w V) (hc : c ≠ .act) :
    Ret.Sol c.x (nom c.sender).p (q.paintLoad k b (scene c) i) (q.U k b (scene c) i) ∧
    Ret.Sol c.x (nom c.sender).p (Ret.varSource (varEq c i a) (q.front k)
      (q.varPaint k b i a) (q.U k b (scene c) i)) w := by
  have h := And.intro (Compared.nominal p) (Compared.variation p)
  simp only [record_F, record_new, run, live, fun [Cur] => line_scene_zero hc a] at h
  exact h

section
variable [Cur] (q : Seat c) (i : ℤ) (a : LF)

/-- Incoming multiplier (the contribution of both beams). -/
def Seat.credit (m : Pixel) (x : X 4) : ℂ :=
  incoming m.polar (calBurst i c m) ((live q i a).vel m) (live q i a).window x

theorem Seat.obs (hc : c ≠ .act) (k : X 3) (b : Glyph) (p : X 4 × ℝ) (j : Bool) :
    let m := q.resonant k b p
    readObs m.polar (calBurst i c m) ((live q i a).vel m) (live q i a).window j =
      printObs i a (q.beam j) := by
  change observe (nom c.sender) _ _ _ _ _ = _
  rw [early_sender hc]
  rfl

end

section
variable [Cur] (q : Seat c) (k : X 3) (b : Glyph) (i : ℤ) (a : LF)

/-- Ray-integral term in Ret (real phase). -/
def Seat.debit (x : X 4) : ℝ :=
  Ret.discrepancy (varEq c i a).prin (q.front k) x

/-- Incoming multiplier at level zero on ray through x; subtract i times
`debit` for the outgoing multiplier. -/
def Seat.deposit (x : X 4) : ℂ :=
  let y := (q.front k).screen x
  q.credit i a (q.targetPixel k b y) y

end

/-! ## Consequences of SZ -/

/-- The inputs needed at this frequency and pair of beams. -/
structure Precision (q : ℋ (Seat c)) (k : ℋ (X 3)) (b : ℋ Glyph)
    (i : ℋ ℤ) (a : ℋ LF) (d : ℝ) : Prop extends Shot q k b where
  early : c ≠ .act
  prep : Prepared (live q i a) q i
  clean : Clean (nom c.sender) (dPrint false i a) (printFix i a)
  floor : -0.65 ≤ d
  metric {x : ℋ (X 4)} (hx : Prism x) :
    K.Sym j (d - c.x - 2*j) ((printFix i a).metric (nom c.sender) (dPrint false i a)) x
  label (m : Bool) {x : ℋ (X 4)} (hx : Prism x) :
    K.Sym c.h (d - c.x) (printObs i a (q.beam m)).δY x
  response (m : Bool) {x : ℋ (X 4)} (hx : Prism x)
      {ξ : ℋ (X 3)} (hξ : K.Bd c.x ξ) :
    K.Sym c.h d (fun y => (printObs i a (q.beam m)).p (printBias i a) y ξ) x

theorem Seated.atV [Ep.SightKit] (hq : Seated q) (hx : Prism x) (m : Bool)
    {z : ℋ ℝ} (hz : Ev (|z| ≤ |x 1|)) :
    Prism ((q.eye m).atV x z) := by
  have h1 : K.Bd (-j) (x 1) := hx 1
  exact Ep.SightKit.prism_atV (hq.beam_member m) hx (by dominance only [h1, hz])

section
variable [Ladder]

theorem allocation (hc : c ≠ .act) :
    Ep.q ≤ c.x ∧ c.x - Ep.q + 2*j ≤ c.loss ∧ Ep.d0 * (c.x - Ep.q) ≤ c.loss := by
  cases c <;> try contradiction
  all_goals dsimp only [Tint.loss, Tint.x]
  all_goals price

theorem budget (c : Tint) : j ≤ c.h := by price only [height c]

/-- Convert SZ to sharp estimates at the frequency under consideration. -/
theorem Shot.precise [PrintKit] [BurstKit] (s : Shot q k b) (hc : c ≠ .act) (i : ℋ ℤ)
    {h : ℋ TenF} (hh : Ep.Clean h) {e : ℝ} (lo : -0.44 ≤ e)
    (sz : Ep.SZ e i (linLowLF h)) : Precision q k b i (linLowLF h) (e + c.loss) := by
  have hm (m : Bool) : Ev (q.beam m ∈ Ep.fibres ∧ (q.beam m).sender = false) := by
    rw [← early_sender hc]
    exact (s.seated.beam_member m).and (s.seated.beam_sender m)
  obtain ⟨h₁, h₂, h₃⟩ := allocation hc
  exact {
    toShot := s
    early := hc
    prep := live_prepared q i hc hh
    clean := by rw [early_sender hc]; exact PrintKit.clean i hh
    floor := by price
    metric hx := by rw [early_sender hc]; exact (sz.metric hx).kmono (by price)
    label m _ hx := ((sz.label (hm m) hx).kcost (budget c)).kmono (by price)
    response m _ hx _ hξ :=
      ((sz.response (hm m) hx h₁ hξ).kcost (budget c)).kmono (by price)
  }

/-! ## Wave coefficient control; variation of the resonant density -/

namespace Precision
variable (s : Precision q k b i a d)
include s
variable {p : ℋ (X 4 × ℝ)}

theorem dp_global (hx : Here x) :
    K.Sym c.h 0.003 (varEq c i a) x :=
  (s.clean.dp hx).kcost (by price only [height c])

theorem dp [Ep.Photo] (hx : Prism x) :
    K.Sym c.h (d - c.x) (varEq c i a) x :=
  ((s.clean.tight (prism_here hx) (by price) (s.metric hx)).2.kcost (budget c)).kmono (by price)

theorem discrepancy [Ep.SightKit] (hx : Prism x) (p : ℋ (X 4 × ℝ)) :
    let m : ℋ Pixel := q.resonant k b p
    DiscBound c.x c.h m.polar (calBurst i c m) ((live q i a).vel m) (live q i a).window x d := by
  dsimp only
  refine ⟨s.floor, ?_, ?_, ?_⟩
  · intro j ξ hξ
    simp only [fun [Cur] => q.obs i a s.early k b p j]
    exact s.response j hx hξ
  · intro j z hz
    simp only [fun [Cur] => q.obs i a s.early k b p j]
    exact s.label j (s.seated.atV hx j hz)
  · intro j z hz
    exact (((s.metric (s.seated.atV hx j hz)).kcost (budget c)).kmono (b := d - c.x) (by price) :)

variable [Ep.Photo] [ShortRoutes] [Anchor] [Ep.SightKit] [Ep.TiltKit] [PrintKit] [BurstKit]

/-- Canon's estimate at resonance against incoming multiplier times **full** density. -/
theorem variation (hp : Prism p.1) (tiny : K.Fine 0 p.2) :
    let D : ℋ ℂ := q.credit i a (q.resonant k b p) p.1
    K.Bd d D ∧ K.Bd (d - 0.8*c.x)
      (q.varPaint k b i a p - D • q.paint k b (scene c) i p) := by
  intro D
  have hx := prism_here hp
  have hm := s.resonant hx tiny
  obtain ⟨(bd : K.Bd d D), err⟩ := s.prep.fresh_error hm hx (s.discrepancy hp p)
  refine ⟨bd, ?_⟩
  unfold Seat.varPaint Seat.paint
  bdrew [s.prep.fresh_channel.resonates s.toShot hx tiny,
    (nominal q i).resonates s.toShot hx tiny] only [bd]
  exact err

theorem var_bd (hp : Prism p.1) (tiny : K.Fine 0 p.2) :
    K.Bd d (q.varPaint k b i a p) := by
  have h : K.Bd 0 (q.paint k b (scene c) i p) :=
    ((nominal q i).density_cap s.toShot (prism_here hp)).kval
  obtain ⟨u, v⟩ := s.variation hp tiny
  dominance only [u, v, h, gaps c]

theorem var_cap (hx : Prism x) :
    K.Sym c.h d (q.varPaint k b i a) (x, 0) := by
  have step (p : ℋ (X 4 × ℝ)) (hp : K.Bd (-c.h) (p - (x, 0))) : Prism p.1 :=
    prism_shift (c := c) hx (by simpa only [Prod.fst_sub] using hp.fst)
  refine Ret.renew (b := 200000) ?_ ?_
  · intro p hp
    exact (s.prep.fresh_channel.density_cap s.toShot (p := p) (prism_here (step p hp)) :)
  · intro p hp
    have h : K.Bd (-c.h) (p.2 - 0) := hp.snd
    exact s.var_bd (step p hp) (by dominance only [h, height c])

/-! ## Outgoing comparison -/

/-- Ret's sharp propagation gives the outgoing multiplier law. -/
theorem outgoing (g : Duet q k b i a w V) (hx : NearOut q.page x) :
    K.Sym c.h d (Ret.demod (q.front k) w) x ∧
    K.Bd d (q.deposit k b i a x) ∧
    K.Bd (d - 0.8*c.x)
      (Ret.demod (q.front k) w x -
        (q.deposit k b i a x - Complex.I * q.debit k i a x) • q.H k b (scene c) i x) := by
  have h := s.seated.screen_prism s.wide hx
  obtain ⟨u, v⟩ := s.variation (p := (_, 0)) h (by dsimp only; dominance)
  have n := nominal q i
  obtain ⟨r₀, r₁⟩ := g.pair s.early
  have r := s.setup_nom.outgoing_var (n.density s.toShot)
    (s.prep.fresh_channel.density s.toShot) (fun _ => s.dp_global)
    r₀ r₁ (hx.out s.seated.toReady)
    (c := d)
    (n.density_cap s.toShot (prism_here h)) (by rw [zero_add]; exact s.var_cap h)
    (fun _ hz => s.dp (s.seated.segment_prism s.wide hx hz)) u v
  rw [zero_add, max_self] at r
  exact ⟨r.1, u, r.2⟩

end Precision

end

/-!
## Incoming at the center

Now special case Q, k the central frequency. Identify the incoming
part at target exactly with that in the discrepancy: read label
frequencies at the spot center, with the factor `depth` converting
between frequency scales.
-/

section Center
variable {q : ℋ (Seat .Q)}

namespace Seat
variable [Cur] (q : Seat .Q)

def depth := q.aim.L / K.val ^ Ep.q

abbrev charge (i : ℤ) (a : LF) (j : Bool) :=
  Ep.reading i a (q.beam j) q.center (q.depth • q.part j)

def correction (i : ℤ) (a : LF) : ℝ :=
  q.depth * Ep.rayPhi i a (q.time, q.aim.origin)

abbrev centerDot (b : Glyph) :=
  q.targetPixel q.aim.ξ b q.center

end Seat

namespace Seated
variable (hq : Seated q) (b : ℋ Glyph) (i : ℋ ℤ) (a : ℋ LF)
include hq

variable [Ladder] [Ep.Photo] [ShortRoutes] [Anchor] [Ep.SightKit] [Ep.TiltKit]

theorem center_resonance (j : Bool) :
    Ev (gradY ((q.centerDot b).beta j) (q.label j) = q.dir j) := by
  evt [hq.mu_center, hq.center_gradient b true j] with u g
  unfold Seat.centerDot Seat.targetPixel Seat.resonant Seat.nu
  dsimp only
  rw [show Aim.dir q.aim.ξ = q.aim.w from rfl, u, sub_zero, g]

theorem balance :
    Ev (q.deposit q.aim.ξ b i a q.page.exit = ∑ j : Bool, q.charge i a j) := by
  evt [hq.screen_exit, hq.center_resonance b false, hq.center_resonance b true] with e f t
  simp only [Seat.deposit, e, Seat.credit, incoming]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let m := q.centerDot b
  have pos : m.polar.positive j = true := by cases j <;> rfl
  have o : readObs m.polar _ _ _ j = _ := q.obs i a (by decide) q.aim.ξ b (q.center, 0) j
  have g : gradY (m.polar.beta j) ((m.polar.eye j).Y q.center) = q.dir j := by
    cases j
    · exact f
    · exact t
  have l : K.val ^ Ep.q * q.depth = m.polar.L := by
    change _ = q.aim.L
    rw [Seat.depth, mul_div_cancel₀ _ (Real.rpow_pos_of_pos K.pos Ep.q).ne']
  rw [o, g, ite_eq_left pos]
  simp only [Seat.charge, Ep.reading, Mat.mv_smul, smul_smul, l]
  rfl

theorem match_disc :
    Ev (q.aim.disc i a q.j =
      q.deposit q.aim.ξ b i a q.page.exit - Complex.I * q.correction i a) := by
  evt [hq.sender, hq.balance b i a] with f h
  rw [h, Fintype.sum_bool, add_comm]
  simp only [Aim.disc, Ep.trialDisc, Ep.trialTrio]
  rw [f]
  rfl

end Seated

/-! ## Change of parameter along a segment -/

section Substitution
omit [Epoch]

open Set intervalIntegral

structure ChartPoint (u u' f g : ℝ → ℝ) (t : ℝ) : Prop where
  deriv : HasDerivAt u (u' t) t
  slope : ContinuousAt u' t
  input : ContinuousAt f (u t)
  output : ContinuousAt g t

theorem substitution {T : ℝ} {u u' f g : ℝ → ℝ}
    (h : ∀ t ∈ uIcc 0 T, ChartPoint u u' f g t) :
    (∫ x in u 0..u T, f x) - ∫ t in 0..T, g t =
      ∫ t in 0..T, (f (u t) * u' t - g t) := by
  have h' : ContinuousOn u' (uIcc 0 T) :=
    fun t ht => (h t ht).slope.continuousWithinAt
  have hf : ContinuousOn f (u '' uIcc 0 T) := by
    rintro _ ⟨t, ht, rfl⟩
    exact (h t ht).input.continuousWithinAt
  have hc : ContinuousOn (f ∘ u) (uIcc 0 T) := fun t ht =>
    ((h t ht).input.comp (h t ht).deriv.continuousAt).continuousWithinAt
  have hg : ContinuousOn g (uIcc 0 T) :=
    fun t ht => (h t ht).output.continuousWithinAt
  rw [← integral_comp_mul_deriv' (fun t ht => (h t ht).deriv) h' hf]
  exact (integral_sub (hc.mul h').intervalIntegrable hg.intervalIntegrable).symm

variable {T : ℋ ℝ} {u u' f g : ℋ (ℝ → ℝ)}

theorem change_level (hT : K.Bd 0 (T - 0))
    (h : ∀ t : ℋ ℝ, Ev (t ∈ uIcc 0 T) →
      Ev (ChartPoint u u' f g t) ∧ K.Bd d (g t) ∧ K.Negl (f (u t) * u' t - g t)) :
    K.Bd d (∫ t in 0..T, g t) ∧
    K.Negl ((∫ x in u 0..u T, f x) - (∫ t in 0..T, g t)) := by
  have h' : Ev (∀ t ∈ uIcc 0 T, ChartPoint u u' f g t) :=
    Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => (h t ht).1
  refine ⟨(Ret.int_bd (fun t ht => (h t ht).2.1) hT).mono (le_of_eq (add_zero d)), ?_⟩
  evrw [h'.mono fun hv => substitution hv]
  exact Ret.int_negl (fun t ht => (h t ht).2.2) hT

end Substitution

/-!
## Outgoing discrepancy at the center

Identify Ret's ray-integral term (`debit`) with that in the discrepancy
(`correction`), to all powers. Change parameter from screen level back
to time. Use nullity and the contraction identity for the canonical
variation of wave principal part (`dp_quad`).

Both terms will be written as integrals **from slice to spot center**.
Thus the level integrand (`tax`) includes a minus sign and factor of L,
while the time integrand (`due`) includes L.
-/

open Tint (Q)

namespace Seat

open Ret (grad varied)

variable [Cur] (q : Seat Q) (i : ℤ) (a : LF)

-- For Ret's term:

def ratioAt (x : X 4) : ℝ :=
  let g := q.front q.aim.ξ
  let v := grad g.phase x
  (varied ((varEq Q i a).prin x)).bil v v / g.b x

def tax (z : ℝ) : ℝ :=
  -q.aim.L * q.ratioAt i a ((q.front q.aim.ξ).ray (q.page.exit, z))

-- For the discrepancy's term:

def numerator (p : Route) : ℝ :=
  (tensor (dCanon i a) (event Q p)).bil (raised Q p) (raised Q p)

def fare (p : Route) : ℝ :=
  numerator i a p / (2 * raised Q p 0)

def leg (t : ℝ) : Route := (q.aim.origin, t)
def due (t : ℝ) : ℝ := q.aim.L * fare i a (q.leg t)
def altitude (t : ℝ) : ℝ := q.level (q.leg t)
def ascent (t : ℝ) : ℝ := q.slope (q.leg t)

omit [Epoch] [Cur] in
theorem leg_deriv (t : ℝ) : HasDerivAt q.leg (0, 1) t :=
  (hasDerivAt_const t q.aim.origin).prodMk (hasDerivAt_id' t)

open intervalIntegral

theorem endpoint₀ :
    q.altitude 0 = (q.front q.aim.ξ).s q.page.exit := by
  change q.s (event Q (q.aim.origin, 0)) = _
  rw [event_zero]
  rfl

theorem endpoint₁ : q.altitude q.time = 0 :=
  s_center q

theorem tax_total :
    ∫ z in q.altitude 0..q.altitude q.time, q.tax i a z =
      q.debit q.aim.ξ i a q.page.exit := by
  rw [endpoint₀, endpoint₁, integral_symm]
  unfold tax
  rw [integral_const_mul, neg_mul, neg_neg]
  rfl

theorem due_total :
    (∫ t in 0..q.time, q.due i a t) = q.correction i a := by
  rw [correction, Ep.rayPhi, ← integral_const_mul]
  apply integral_congr
  intro t _
  change q.aim.L * (numerator i a (q.leg t) / _) =
    q.depth * (K.val ^ Ep.q * numerator i a (q.leg t) / (2 * raised Q (q.leg t) 0))
  rw [mul_div_assoc, ← mul_assoc q.depth, depth,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos K.pos Ep.q).ne']

end Seat

open Seat hiding j

-- Scalar algebra in the integrand comparison: rise r, raised time
-- component v, m the inverse metric 00 component.

theorem adjust {L m r v n y : ℋ ℝ} (cost : K.Mag Q.x L)
    (hm : K.Mag 0 m) (hr : K.Mag 0 r) (hv : K.Mag 0 v) (h : K.Negl (y + n / m)) :
    K.Negl (-L * (y / (m⁻¹ * (2*r))) * (r / v) - L * (n / (2*v))) := by
  have g : K.Negl ((-L * m / (2*v)) * (y + n / m)) := by dominance
  apply g.congr
  evt [show Ev (m ≠ 0) by dominance, show Ev (r ≠ 0) by dominance,
    show Ev (v ≠ 0) by dominance]
  field_simp
  ring

variable [Ep.Photo]

theorem Seated.leg_local (hq : Seated q) {t : ℋ ℝ} (ht : K.Bd (-l) t) :
    Around start (q.leg t) ∧ Prism (event Q (q.leg t)) :=
  ⟨(hq.origin_ball.pair (short_here ht).around :), event_prism (c := Q) hq.origin_box ht⟩

namespace Precision
variable (s : Precision q (q.aim.ξ) b i a d)
variable {p : ℋ Route} {t : ℋ ℝ}
include s

variable [Ladder] [ShortRoutes]

theorem numerator_cap (hp : Around start p) (hx : Prism (event Q p)) :
    K.Sym j (d - Q.x) (numerator i a) p := by
  have m := (s.metric hx).clm unpackCLM
  have r := flight Q hp
  have v := (r.raised_glide.cap r.raised_bd).kcost (e := j) (by price)
  have g : K.Wander j (-j) (event Q) p :=
    ((event_sends Q).glide hp).kpay (by price) (by price)
  exact (Ret.bil_sym (g.kthen m) v v).kmono (by price)

theorem due_bd (ht : K.Bd (-l) t) : K.Bd d (q.due i a t) := by
  obtain ⟨p, v⟩ := s.seated.leg_local ht
  unfold due fare
  dominance +defeq only [s.seated.mag, (flight Q p).mag, (s.numerator_cap p v).kval]

open Ret (varied) in
theorem refund (hp : Around start p) :
    K.Negl ((varied ((varEq Q i a).prin (event Q p))).bil (mom Q p) (mom Q p) +
      numerator i a p / form Q p 0 0) := by
  have m : Ev (tensor (nom Q.sender).g = Screen.metric Q) :=
    Ev.all (by intro; exact nom_metric Q)
  have r := flight Q hp
  have h := s.clean.dp_quad (event_here Q hp) (mom Q p) (by dominance only [r.mom_bd]) ?_
  · dsimp only at h
    evrw [m] at h
    exact h
  · evrw [m, r.null]
    exact Scale.Negl.zero

variable [Anchor] [Ep.SightKit] [Ep.TiltKit]

theorem integrand (ht : K.Bd (-l) t) :
    K.Negl (q.tax i a (q.altitude t) * q.ascent t - q.due i a t) := by
  have p := (s.seated.leg_local ht).1
  have r : Ev ((q.front q.aim.ξ).ray (q.page.exit, q.altitude t) =
      event Q (q.leg t)) := s.seated.ray_exit_level (short_here ht)
  have e := trace_event q p (k := q.aim.ξ) (Ev.all (by intro; rfl))
  simp only [tax, ratioAt]
  evrw [r, e.mono Trace.cov, e.mono Trace.b]
  exact (adjust s.seated.mag (form_mag Q p) (s.seated.rise_mag p) (flight Q p).mag (s.refund p) :)

theorem height_cont (hp : Around start p) (hx : Prism (event Q p)) :
    Ev (ContinuousAt q.slope p ∧ ContinuousAt (fare i a) p) := by
  have u := s.numerator_cap hp hx
  have r := flight Q hp
  evt [u.uc.continuous, (s.seated.rise_cap hp).uc.continuous, r.raised_glide.diff, r.pos]
    with c f g v
  have w : ContinuousAt (fun p => raised Q p 0) p :=
    (continuous_apply 0).continuousAt.comp g.continuousAt
  exact ⟨f.div w v.ne', c.div (continuousAt_const.mul w) (mul_ne_zero (by norm_num) v.ne')⟩

variable [PrintKit]

theorem ratio_cap (hx : Here x) :
    K.Sym Q.h 0.003 (q.ratioAt i a) x := by
  have u := Ret.varied_sym (s.dp_global hx).fst
  have v := s.setup_nom.dφ hx
  unfold ratioAt
  simp only [div_eq_mul_inv]
  exact ((Ret.bil_sym u v v).kmul (s.setup_nom.b_inv hx)).kmono (by price)

theorem tax_cont {z : ℋ ℝ} (hz : Here z) :
    Ev (ContinuousAt (q.tax i a) z) := by
  have h := prism_here s.seated.exit_prism
  have u := s.ratio_cap (s.setup_nom.patch_ray h hz)
  evt [u.uc.continuous, s.setup_nom.ray_deriv h hz] with c d
  have r := c.comp (f := fun t => (q.front q.aim.ξ).ray (q.page.exit, t)) d.continuousAt
  unfold tax
  exact continuousAt_const.mul r

theorem chart (ht : K.Bd (-l) t) :
    Ev (ChartPoint q.altitude q.ascent (q.tax i a) (q.due i a) t) := by
  obtain ⟨hp, v⟩ := s.seated.leg_local ht
  evt [s.tax_cont (s.seated.level.go hp).here, s.height_cont hp v,
    s.seated.level_time hp] with f c r
  have g := q.leg_deriv t
  refine ⟨?_, c.1.comp g.continuousAt, f, continuousAt_const.mul (c.2.comp g.continuousAt)⟩
  have h := (r 1).diff.hasFDerivAt.comp_hasDerivAt t g
  rwa [(r 1).eqn, mul_one] at h

theorem debit_correction :
    K.Bd d (q.correction i a) ∧
    K.Negl (q.debit q.aim.ξ i a q.page.exit - q.correction i a) := by
  simp only [← due_total, ← tax_total]
  refine change_level (u' := q.ascent) (by dominance only [s.seated.time_bd]) ?_
  intro t ht
  have hp := segment_bound s.seated.time_bd ht
  exact ⟨s.chart hp, s.due_bd hp, s.integrand hp⟩

end Precision
end Center

/-! ## Assembly -/

omit [Epoch] in
theorem undress {f : ℋ Ret.Front} {u : ℋ CT} {D : ℋ ℂ}
    (h : K.Bd d (Ret.demod f w x - D • Ret.demod f u x)) :
    K.Bd d (w x - D • u x) := by
  intro r hr
  evt [h r hr] with g
  rwa [Ret.demod, Ret.demod, smul_comm D, ← smul_sub, norm_smul,
    Ret.expi, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul] at g

variable [Ladder] [Ep.Photo] [ShortRoutes] [Anchor] [Ep.SightKit] [Ep.TiltKit]
variable [PrintKit] [BurstKit]
variable [Ep.FilmKit]

theorem Precision.comparison (s : Precision q k b i a d) (g : Duet q k b i a w V) :
    Comparison q k b i a d w V where
  agree {x} hx := by
    refine (Compared.comparison g x hx).congr ?_
    evt [Ep.FilmKit.data] with data
    dsimp only
    have base : lens c (lineScene a 0) i = Ep.printGlass c.sender 0 0 := by
      rw [line_scene_zero s.early]
      exact data.base c.sender i
    rw [base, Track.du, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Scale.pcoeff_apply]
    rw [early_sender s.early]
    rfl
  gauge hx := Compared.wkb g _ hx
  sharp hx := (s.outgoing g hx).1
  disc hc hk := by
    subst c
    change @k = _ at hk
    subst k
    have h : NearOut q.page q.page.exit := by
      simp only [NearOut, sub_self]
      exact .zero
    have nom := (s.nom i (h.out s.seated.toReady)).1.kval
    obtain ⟨_, p, y⟩ := s.outgoing g h
    obtain ⟨cost, delta⟩ := s.debit_correction
    bdrew [delta] only [nom] at y
    constructor
    · evrw [s.seated.match_disc b i a]
      dominance only [p, cost]
    · evrw [s.seated.match_disc b i a]
      simp only [fun [Cur] => line_scene_zero s.early a]
      exact (undress (f := q.front q.aim.ξ) y).mono (by dsimp only [Tint.x]; price)

variable [ToneKit] [Ep.FaceKit]

/-- Calibration plus sharp comparison; completes the RetKit milestone on a shot. -/
public theorem Shot.glaze (s : Shot q k b) : Glaze q k b where
  nom i _ hx := (s.nom i hx).1
  principal := s.principal
  con i _ hx := s.constraint i hx
  dCon hc i _ hh _ hx := s.dConstraint hc i hh hx
  compare hc i _ hh _ lo _ sz := by
    have p := s.precise hc i hh lo sz
    obtain ⟨w, V, g⟩ := p.prep.synthesize s
    exact ⟨w, V, p.comparison g⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

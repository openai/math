module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Reset
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Principal detector response

Conclude the contour calculation
for a resonant probe. Insertion gives a weight with matched phase;
virtual screen collapse uses half-step cancellation from Contour,
then needle moments. The resulting coefficient on receiver slot
is therefore pinned; apply the smoothing triple, then project
through the reset.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

set_option linter.unusedSectionVars false -- uniform standing hypotheses

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price

open scoped Accelerate FastAdditive
open Ep (K q qbar)

variable [Epoch] [Ladder] [Standing]
open scoped Standing

open Complex (I)

/-! ### Coefficient insertion -/

namespace Beat

variable {g : ℋ Beat} (hg : Good g none false)
variable {u : ℋ (Addr → Profile)} {d c : ℝ}

def dw [Cur] (g : Beat) (M : X 4 → ℝ) (x : X 4) :=
  g.color x * I * M x

include hg

lemma dw_pays {M : ℋ (X 4 → ℝ)} (h : K.Pays c M) : K.Pays c (g.dw M) := by
  intro x
  simp only [dw]
  dominance only [hg.color_mag x, h x]

lemma dw_cont {M : ℋ (X 4 → ℝ)} (h : Ev (Continuous M)) :
    Ev (Continuous (g.dw M)) := by
  evt [hg.cont_color, h] with hg h
  unfold dw
  fun_prop

def dc [Cur] (g : Beat) (e : LF) (n : ℤ) (u : Addr → Profile) :=
  K.pcoeff .arc (fun t => g.bare (t • e) n u) 1

def din [Cur] (g : Beat) (e : LF) (n : ℤ) (u : Addr → Profile) (x : X 4) :=
  g.color x * (I * Eikonal.increment g.gate g.key n e x) *
    (g.hit u 0 x * g.hit u 1 x * star (g.hit u 2 x))

lemma din_eq {e : ℋ LF} {n : ℋ ℤ} {M : ℋ (X 4 → ℝ)} {x : ℋ (X 4)}
    (h : Ev (M x = Eikonal.increment g.gate g.key n e x)) :
    Ev (g.gate.integrand g.key (g.dw M) (g.gate.readPos u) x = g.din e n u x) := by
  evt [hg.cis_one, h] with hc h
  unfold Gate.integrand dw din
  unfold cis at hc
  rw [hc, mul_one, h, mul_assoc (g.color x) I]
  congr 1
  change ∏ i, Far.signAct i (g.hit u i x) = _
  rw [Fin.prod_univ_three]
  rfl

/-- The arc coefficient is still tight, and the phase insertion gives
its scalar integrand (`din`). -/
lemma Good.dc_result [InsertionLaw] {D : ℝ} (hD : D ≤ c+0.005)
    (hd : 0 ≤ d) (hd' : d ≤ 2*q)
    (hu : RowCost g.row c (fun i p => Fit (g.gate.consumes i) 0.95 d p (u i)))
    {e : ℋ LF} (he : Ep.LFGood (d+Ep.a) 1.001 e) {n : ℋ ℤ}
    (hes : ∀ x : ℋ (X 4), ¬ K.Bd (-Ep.a) (x - (Ep.sillAt g.gate.addr n).x) → Ev (e x = 0)) :
    Tight g.output d (c+0.001) (g.dc e n u) ∧
    (∀ x : ℋ (X 4), K.Bd 0 x → K.Modt (I * Eikonal.increment g.gate g.key n e x)) ∧
    ∀ y : ℋ (X 3), K.Bd 0 y →
      K.Promise (-D) (g.output.pos (g.dc e n u) y) (fun t => g.din e n u (g.line y t)) := by
  obtain ⟨M, mc, mp, me, ms⟩ := InsertionLaw.variation hg.onBoard hg.key hg.link n
    (he.mono le_rfl (by price) le_rfl) hes (u := u)
    (hu.map fun _ _ _ h => h.mono (by price) le_rfl)
  have hr : Ready g d c false u := ⟨hd, hd', hu.map fun _ _ _ h =>
    ⟨h.mono_shift le_rfl le_rfl (by price), by simp⟩⟩
  let z : ℋ (X 3 → ℂ) := g.gate.scalar g.key (g.dw M) (g.gate.readPos u)
  have hs : Split g.output 0.91 (c+0.005) (g.dc e n u - g.output.liftPos z) := by
    apply ms.congr
    evt [hg.gainEq] with h
    simp only [dc, bare, h, Bool.false_eq_true, ↓reduceIte, one_smul]
    rfl
  have hz : K.Tails (c+0.001) z :=
    hg.valid.scalar hg.key hg.link (dw_pays hg mp) (dw_cont hg mc)
      (hu.map fun _ _ _ h => h.rapid_pos.tails)
  refine ⟨?_, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨p, cap⟩ := hg.bare_cap hd (by price) hr.leafOK
    have k : K.Rapid d p (g.dc e n u) := by
      apply Scale.Rapid.pcoeff
      exact fun _ ht => cap (lf_scale he ht) n
    refine Fit.of_split ?_ (by price) k
    simpa only [sub_add_cancel] using
      (hs.mono_cost (show c+0.001 ≤ c+0.005 by price)).add (split_liftPos hz.pays)
  · dominance only [me x hx, mp x]
  have hi := hg.integrand hr (dw_pays hg mp) (dw_cont hg mc)
  refine ⟨_, feathery (hg.valid.ray hg.key hi (g.tx.back y)), ?_, fun t ht => ?_⟩
  · have h := hs.pos y
    simp only [map_sub, Socket.pos_liftPos, Pi.sub_apply] at h
    exact h.mono (by price)
  exact .eq (din_eq hg (me _ (hg.collision.out.rayAt (hg.tx.back hy) ht)))

end Beat

/-! ### Virtual screen -/

open Imprint (τ cis)
local notation "σ" => Imprint.mask
local notation "ν" => Imprint.screen

namespace Beat

variable {g : ℋ Beat} (hg : Good g none false)

abbrev normal (g : Beat) := τ g.collision

include hg

lemma Good.normal : K.Bd 0 g.normal := Imprint.τ_bd hg.collision

lemma Good.normal_zero : K.Mag 0 (dotProduct g.normal (g.collision.leaf 0).ray) :=
  Imprint.τ_zero hg.collision

lemma Good.normal_out : Ev (dotProduct g.normal g.collision.out.ray = 1) :=
  ((Imprint.gap hg.collision (i := none) (by simp)).lo.ne_zero).mono (fun e => Imprint.τ_out e)

/-- Point on virtual screen. -/
def point (g : Beat) (y : X 3) :=
  (g.collision.out.screen g.normal).mv (g.tx.back y)

def slide (g : Beat) (y : X 3) :=
  - dotProduct g.normal (g.line y 0)

lemma Good.line {y : ℋ (X 3)} (hy : K.Bd 0 y) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    K.Bd 0 (g.line y t) :=
  hg.collision.out.rayAt (hg.tx.back hy) ht

lemma Good.slide {y : ℋ (X 3)} (hy : K.Bd 0 y) : K.Bd 0 (g.slide y) := by
  exact (hg.normal.dot (hg.line hy .zero)).neg.mono (by price)

lemma Good.slide_normal (y : ℋ (X 3)) (t : ℋ ℝ) :
    Ev (dotProduct g.normal (g.line y (g.slide y + t)) = t) := by
  evt [hg.normal_out] with e
  simp [Beat.slide, Beat.line, Label.rayAt, dotProduct_add, dotProduct_smul, e]

lemma Good.slide_point (y : ℋ (X 3)) : Ev (g.line y (g.slide y) = g.point y) := by
  evt [hg.normal_out] with e
  rw [point, Label.screen_mv, e]
  simp [Beat.slide, Beat.line, Label.rayAt]

lemma Good.point_zero : Ev (g.point 0 = 0) := by
  evt [hg.center] with e
  simp [point, Tx.back, e]

lemma Good.point_wisp {r : ℝ} {p : ℋ (ℝ → X 3)} (hp : K.Wisp r p) :
    K.Wisp r (fun t => g.point (p t)) :=
  (hp.back hg.tx).mv (hg.collision.out.screen_bd hg.normal (by dominance only [hg.normal_out]))

def layer (g : Beat) (i : Fin 3) (m : X 3 → ℝ) (x : X 4) : ℂ :=
  (m ((g.projection i).mv x) : ℝ)

variable {r a b : ℝ}

lemma Good.layer (i : Fin 3) {m : ℋ (X 3 → ℝ)} (hm : ∀ y : ℋ (X 3), K.Sym a b m y)
    (ha : 0 ≤ a) (hr : a < r) :
    K.Drizzle r (g.layer i m) := by
  intro p hp
  have d : K.Drizzle r m := .of_sym (fun y _ => hm y) ha hr
  exact (d (hp.mv (hg.projection i))).ofReal

section
variable [Cur] (g : Beat)

def taperLayer (x : X 4) :=
  let z i := g.layer i (K.window Imprint.taper) x
  z 0 * z 1 * z 2

def shade (x : X 4) := g.color x * g.taperLayer x

def binder (t : Far.Triple) :=
  g.layer 0 (Imprint.factor g.collision g.tx g.normal t σ)

def stampLayer := g.layer 2 (Imprint.stamp g.collision)

end

lemma Good.shade (hr : Imprint.taper < r) : K.Drizzle r g.shade := by
  intro p hp
  have l i := hg.layer i (K.sym_window Imprint.taper) (by price) hr hp
  exact (hg.drizzle_color (by price) hp).mul (((l 0).mul (l 1)).mul (l 2))

omit hg in
lemma shade_zero [Cur] (g : Beat) : g.shade 0 = g.factor := by
  have e : K.window Imprint.taper (0 : X 3) = 1 := K.window_one (by simp)
  simp [shade, taperLayer, layer, e]
  rfl

lemma Good.stampLayer (hr : ν < r) : K.Drizzle r g.stampLayer :=
  hg.layer 2 (Imprint.sym_stamp hg.collision) (by price) hr

variable {t : ℋ Far.Triple} (ht : Far.Triple.Reg K t)

lemma Good.binder (hr : σ < r) (ht : Far.Triple.Reg K t) :
    K.Drizzle r (g.binder t) :=
  hg.layer 0 (Imprint.sym_factor hg.collision hg.tx ht hg.normal hg.normal_zero.lo (by price))
    (by price) hr

lemma Good.binder_point (y : ℋ (X 3)) :
    Ev (g.binder t (g.point y) = Imprint.pin σ t y) := by
  evt [hg.collision.ok, hg.tx.ok, hg.normal_out, hg.normal_zero.lo.ne_zero] with hc ht e f
  exact congrArg Complex.ofReal (Imprint.factor_screen hc ht (by rw [e]; simp) f _ _ _)

/-- Integrand with both needle layers. -/
def comb [Cur] (g : Beat) (t : Far.Triple) (u : X 4 → ℂ) (x : X 4) :=
  g.stampLayer x * (g.binder t x * u x)

variable {u : ℋ (X 4 → ℂ)} {y : ℋ (X 3)}
include ht

lemma Good.comb (hr : ν < r) (hu : K.Drizzle r u) (hy : K.Bd 0 y) :
    K.Drizzle r (fun v => g.comb t u (g.line y v)) := by
  intro p hp
  have w := (Scale.Wisp.const (hg.tx.back hy)).rayAt hp hg.collision.out
  exact (hg.stampLayer hr w).mul ((hg.binder (by price) ht w).mul (hu w))

lemma Good.trim {z : ℋ ℂ}
    (hu : K.Drizzle ν u) (hy : K.Bd 0 y)
    (h : K.Promise a z (fun v => g.comb t u (g.line y v))) :
    K.Fx a z (Imprint.pin σ t y • u (g.point y)) := by
  let m : ℋ (ℝ → ℂ) := fun v =>
    let x := g.line y (g.slide y + v)
    g.binder t x * u x
  have hm : K.Plot .arc (fun v => m (K.val ^ (-ν) * v)) := by
    have w := (Scale.Wisp.const (hg.tx.back hy)).rayAt
      (.ray (r := ν) (hg.slide hy)) hg.collision.out
    exact (hg.binder (by price) ht w).mul (hu w)
  refine ((h.shift (hg.slide hy)).collapse (by price) m hm ?_).rew ?_
  · intro v _
    apply Scale.Fx.eq
    evt [hg.slide_normal y v] with e
    have hn : ∀ x, g.stampLayer x =
        (K.needle ν (dotProduct g.normal x) : ℂ) := fun x =>
      congrArg _ (Imprint.stamp_proj g.collision x)
    rw [Beat.comb, hn, e, Complex.real_smul]
  · evt [hg.slide_point y, hg.binder_point (t := t) y] with e f
    simp only [m, add_zero, e, f, Complex.real_smul]

end Beat

/-! ### Assembly -/

namespace Reset

def tone [Cur] (r : Reset) (ω : ℝ) (x : X 4) (i : Fin 3) :=
  dotProduct (Imprint.freq r.first.collision (carrier ω) i) ((r.first.projection i).mv x)

lemma cis_sum (a b c : ℝ) :
    cis a * cis b * star (cis c) = cis (a+b-c) := by
  simp [cis, ← Complex.exp_conj, ← Complex.exp_add]
  ring_nf

def chord [Cur] (r : Reset) (x : X 4) :=
  r.first.taperLayer x * r.first.binder (r.triple 1) x * r.first.stampLayer x

lemma chord_sum [Cur] (r : Reset) (ω : ℝ) (x : X 4) :
    let u i := r.first.lit (r.initial ω) i x
    u 0 * u 1 * star (u 2) =
      r.chord x * cis (r.tone ω x 0 + r.tone ω x 1 - r.tone ω x 2) := by
  rw [← cis_sum]
  have e i : r.first.lit (r.initial ω) i x =
      r.first.layer i (K.window Imprint.taper) x *
      r.first.layer i
        (fun y => Imprint.extra r.first.collision r.first.tx (r.triple 1) y i) x *
      cis (r.tone ω x i) := by
    rw [Beat.lit, initial_leaf]
    rfl
  dsimp only
  rw [e, e, e]
  simp [chord, Beat.taperLayer, Beat.binder, Beat.stampLayer, Beat.layer,
    Imprint.extra, Beat.normal]
  ring

variable {r : ℋ Reset} {ω : ℋ ℝ} {x : ℋ (X 4)}

lemma Listening.chord (l : Listening r ω) (x : ℋ (X 4)) :
    Ev (let u i := r.first.lit (r.initial ω) i x
        u 0 * u 1 * star (u 2) = r.chord x * cis (dotProduct (carrier ω) x)) := by
  have h : Ev (r.tone ω x 0 + r.tone ω x 1 - r.tone ω x 2 =
      dotProduct (carrier ω) x) := l.balance x
  evt [h] with h
  rw [← h]
  exact chord_sum ..

namespace Test
variable [Cur] (t : Test)

/-- Resonant part before needle layers. -/
def main (r : Reset) (x : X 4) :=
  r.first.shade x * (legFactor t.ω * star (t.audio r.first x))

def spur (r : Reset) (x : X 4) :=
  r.first.shade x * (-(legFactor t.ω * t.audio r.first x))

def double (x : X 4) := cis (t.hum x + t.hum x)

/-- Full integrand, split. -/
def pair (r : Reset) (x : X 4) :=
  let op := r.first.comb (r.triple 1)
  op (t.main r) x + t.double x * op (t.spur r) x

lemma pair_eq (r : Reset) (x : X 4) :
    t.pair r x =
      r.first.color x * r.chord x *
        (legFactor t.ω * (star (t.audio r.first x) - t.double x * t.audio r.first x)) := by
  simp only [pair, main, spur, chord, Beat.shade, Beat.comb]
  ring

end Test

structure Setup (r : ℋ Reset) (n : ℋ ℤ) (t : ℋ Test) : Prop where
  l : Listening r t.ω
  h : Calibrated t (-1.001)
  e : Here r n t

namespace Setup

local notation "D" => (0.001 + qbar + 0.09*qbar)
variable {n : ℋ ℤ} {t : ℋ Test} (s : Setup r n t)
include s

lemma echo (x : ℋ (X 4)) (i : Fin 3) :
    Echo (r.first.hit (r.fixed n t.ω) i x) (r.first.lit (r.initial t.ω) i x) :=
  ⟨s.l.primed.load.pos s.l.detector n (i := i) (by simp) ((r.first.projection i).mv x),
    (s.l.primed.load.lit (by simp) x).modt⟩

lemma pair (hx : K.Bd 0 x)
    (hm : K.Modt (I * Eikonal.increment r.first.gate r.first.key n t.lf x)) :
    K.Fx (-D) (r.first.din t.lf n (r.fixed n t.ω) x) (t.pair r x) := by
  have a := ((s.echo x 0).mul (s.echo x 1)).mul (s.echo x 2).star
  refine ((Echo.refl ((s.l.detector.color_mag x).bd.modt.mul hm)).mul a).fx.rew ?_
  evt [s.h.matched s.l s.e hx, s.l.chord x] with e f
  rw [Test.pair_eq, Test.double, ← e, f, Test.hum]
  ring

lemma fixed_fit (i : Fin 3) :
    Fit (r.first.input i) 0.95 (2*q) (-20*q) (r.fixed n t.ω (r.first.leaf i)) :=
  s.l.primed.load.input s.l.detector (by price) (by price) .zero n (by simp)

lemma fixed_row : RowCost r.first.row (-60*q)
    (fun i p => Fit (r.first.gate.consumes i) 0.95 (2*q) p (r.fixed n t.ω i)) := by
  have k (i : Fin 3) (a : ℋ Addr) (he : Ev (r.first.leaf i = a)) :
      Fit (r.first.gate.consumes a) 0.95 (2*q) (-20*q) (r.fixed n t.ω a) :=
    ((s.fixed_fit i).congr (by evt [he] with e; rw [e])).congr_socket
      (by evt [he] with e; rw [← e]; rfl)
  rw [show -60*q = -20*q + -20*q + -20*q by ring]
  exact Beat.row_one (k 0) (fun i _ => k i)

lemma promise [InsertionLaw] :
    Tight (r.slot 1) (2*q) (-60*q+0.001) (r.coef n t.ω t.lf) ∧
    ∀ y : ℋ (X 3), K.Bd 0 y →
      K.Promise (-D) (r.pos 1 (r.coef n t.ω t.lf) y)
        (fun v => t.pair r (r.first.line y v)) := by
  have he : Ep.LFGood (2*q+Ep.a) 1.001 t.lf :=
    (s.h.lf.mono le_rfl (by price) le_rfl).restrict View.of_sub_all
  obtain ⟨ht, hm, hp⟩ := s.l.detector.dc_result («D» := D) (n := n)
    (by price) (by price) le_rfl s.fixed_row he (fun x hx =>
      lf_off (fun b => hx (b.congr (s.e.mono (fun h => by rw [h])))))
  refine ⟨ht.congr_socket s.l.step, fun y hy => ?_⟩
  obtain ⟨f, hf, hz, h⟩ := hp y hy
  refine ⟨f, hf, hz.rew_left ?_, fun v hv => ?_⟩
  · evt [s.l.step] with e
    rw [e]; rfl
  have hx := s.l.detector.line hy hv
  exact (h v hv).trans (s.pair hx (hm _ hx))

lemma waves {a : ℝ} (ha : σ ≤ a) :
    K.Drizzle a (t.main r) ∧ K.Drizzle a (t.spur r) := by
  have v : K.Drizzle a (t.audio r.first) := (s.h.audio s.l).drizzle (by price)
  have w := s.l.detector.shade (r := a) (by price)
  have f : K.Plot .arc (fun _ => legFactor t.ω) := .const (legFactor_mag s.l.freq).bd.modt
  exact ⟨fun _ hp => (w hp).mul (f.mul (v hp).star),
    fun _ hp => (w hp).mul (f.mul (v hp)).neg⟩

lemma double (x : ℋ (X 4)) : K.Bd 0 (t.double x) := cis_bd _

lemma flip (y : ℋ (X 3)) :
    ∃ p : ℋ ℝ, K.Bd (-(qbar-Ep.a)) p ∧
      Ev (∀ v, t.double (r.first.line y (p+v)) = - t.double (r.first.line y v)) := by
  let a : ℋ ℝ := dotProduct (carrier t.ω) r.first.collision.out.ray
  have ha : K.Mag (qbar-Ep.a) a := s.l.carrier_ray none
  refine ⟨Real.pi/2/a, by dominance, ?_⟩
  evt [ha.lo.ne_zero] with h
  intro v
  simp only [Test.double, Test.hum, Beat.line, Label.rayAt, dotProduct_add, dotProduct_smul]
  have e (x : ℝ) : cis (x + Real.pi) = -cis x := by
    rw [cis, Complex.ofReal_add, mul_add, mul_comm I (Real.pi : ℂ),
        Complex.exp_add, Complex.exp_pi_mul_I, cis, mul_neg_one]
  unfold a at h ⊢
  simp only [smul_eq_mul, add_mul, div_mul_cancel₀ _ h]
  rw [← e]
  congr 1; ring

variable [InsertionLaw]

/-- Coefficient gives a pinned input to the brush. Indeed we may discard
the doubled phase contribution by half-shift cancellation, then
the virtual screen gives the integrand at its screen point, pinned. -/
lemma pinned : Contour.Pinned (-D) σ (r.triple 1)
    (r.pos 1 (r.coef n t.ω t.lf)) (fun y => t.main r (r.first.point y)) := by
  have g : Beat.Good r.first none false := s.l.detector
  refine ⟨?_, fun y hy => ?_⟩
  · exact fun {_} hp => (s.waves le_rfl).1 (g.point_wisp hp)
  apply g.trim s.l.triple (s.waves (by price)).1 hy
  obtain ⟨p, hp, hf⟩ := s.flip y
  obtain ⟨hu, hv⟩ := s.waves (a := 0.97*qbar) (by price)
  exact Scale.Promise.cancel (by price) (by price) hp
    (g.comb s.l.triple (by price) hu hy)
    (g.comb s.l.triple (by price) hv hy)
    (fun v => s.double (r.first.line y v)) hf (s.promise.2 y hy)

lemma hears : K.Fx (-D) (r.reply n t.ω t.lf) (r.ratio t.ω * t.audio r.first 0) := by
  have g : Beat.Good r.first none false := s.l.detector
  have w := s.l.brush.focus (by price) le_rfl s.promise.1 (by price) (by price) s.pinned
  have ht := s.l.brush.tight (by price) le_rfl s.promise.1
  refine (s.l.reset.read_fx ht (by price) (by price) w.at_zero).rew ?_
  evt [g.point_zero] with e
  rw [e, Test.main, Beat.shade_zero, ← mul_assoc r.first.factor, star_mul', star_star,
      ratio, mul_assoc, mul_assoc]

end Setup

lemma principal [InsertionLaw] : Principal := by
  intro r t n l h e
  exact (Setup.hears ⟨l, h, e⟩).trans
    (((h.audio l).center.mul_left l.primed.ratio.bd).mono (by price))

end Reset

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

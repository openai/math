module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ScatterConsole
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PhysicalSignalFormula
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Stress deliveries back to the hub

Recipe calculus for reading stress payloads with one gate at the
hub or as the second gate of a round trip:

* Even taking a few derivatives of stresses stays affordable.
* `Emits.feed`: read the original input × emitter × chord².
* `Delivers`: scalar payload fields we can read after multiplying
  an arbitrary stress by them.
* `delivers_pot` and `delivers_grad`: from single outbound
  broadcasts for the Newton potential and gradient, we get the
  potential and gradient-times-chord as such payloads.
* `Delivers.reached`: can also use any hub recipe value as such a
  payload (constant over space), by first pricing the whole reading
  as a regular function.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick
set_option autoImplicit false

variable [Scale]
namespace Scatter.Console
variable [param : Params] [Console] {a d : ℕ}

namespace Buy

section
variable {E : Type} {E₀ : ℕ → Type}
variable [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {f g : Panel E}

theorem plus (h : Buy a f) (t : Buy a g) : Buy a (fun i x => f i x + g i x) :=
  (h.add t).mono (max_self _).le

theorem sum {ι : Type} [Fintype ι] {f : ι → Panel E} (h : ∀ j, Buy a (f j)) :
    Buy a (fun i x => ∑ j, f j i x) :=
  have z : Buy a (fun _ _ => (0 : E)) :=
    (unit (norm_zero.trans_le zero_le_one)).up (Nat.zero_le _)
  (bySum (P := Buy a) z plus h).congr op.isOpen fun _ _ _ => (Finset.sum_apply ..).symm

theorem partials (h : Buy a f) (j : Fin 3) :
    Buy (1 + a) (fun i => dirDerivWithin univ (asymptoticUnitVec j) (f i)) := by
  have fee : Fee box 0 (asymptoticUnitVec j) coin :=
    Fee.ball (b := box) (Real.exp_pos _) (fun _ _ _ => .rfl)
  exact ⟨h.store.cd op.isOpen _, fun i => ((h.tab i).charge op.isOpen fee).mono
    (by rw [pow_add, pow_one])⟩

end

theorem inner {p q : Panel AsymptoticVector3} (h : Buy a p) (t : Buy d q) :
    Buy (a + d) (fun i x => p i x ⬝ᵥ q i x) :=
  (h.dot t).mono (pow_add ..).symm.le

private def score : Staff Slot AsymptoticVector3 where
  line := {
    has := fun _ => Buy
    raise := fun h _ => h.up (Nat.le_add_right ..)
    add := fun h t => h.plus t
    neg := fun h => h.neg
  }
  number hc := unit hc
  times h t := scale h t
  split := by
    dsimp only
    exact fun h => ⟨h.fst, h.snd⟩
  triple_iff := by
    dsimp only
    exact ⟨fun h => h.apply, fun h => Bill.pi (h 0).nonneg h⟩

private theorem axis : Buy 1 (fun _ => origin) :=
  have e : fixed hub.station = asymptoticUnitVec 0 := by rw [Lamp.station_eq]; simp [hub]
  (unit (c := fixed hub.station) (e ▸ (norm_asymptoticUnitVec 0).le)).up (by decide)

variable [HarmonicTransfer.FarApart]

theorem paint {c : Family Slot} (h : Buy a c) :
    Buy (a + 8) (fun i => (frame i).paint origin (c i)) :=
  Staff.Has.birth (s := score) (k := .coef) (L := L) (u := fun _ => origin) (f := c)
    (m := a) buy_L axis h

theorem reduce {A : Panel AsymptoticMatrix3} (h : Buy a A) :
    Buy (a + 2) (fun i => (frame i).reduce (A i)) :=
  Staff.Has.lead (s := score) (k := .coef) (L := L) (S := A) (m := a) buy_L h

omit [HarmonicTransfer.FarApart] in
theorem cofactor {A : Panel AsymptoticMatrix3} (h : Buy 1 A) :
    Buy 2 (fun i x => (A i x).adjugate) :=
  h.adjugate.mono (by rw [pow_one])

theorem flux {A : Panel AsymptoticMatrix3} (h : Buy a A) (j) :
    Buy (a + 2) (fun i x => (A i x * (L i x).G).col j) :=
  ((h.matMul (cofactor buy_L.fst.fst).transpose).col j).mono (pow_add ..).symm.le

theorem divT {A : Panel AsymptoticMatrix3} (h : Buy a A) :
    Buy (a + 5) (fun i => (frame i).divT (A i)) :=
  have t j := (buy_density.scale (h.flux j)).partials j
  (buy_inverse.scale ((t 0).plus (t 1))).up (by omega)

theorem watch {A : Panel AsymptoticMatrix3}
    {z : Panel AsymptoticVector3} (h : Buy a A) (g : Buy d z) :
    Buy (a + d + 3) (fun i => (frame i).watch (A i) (z i)) :=
  have t j := (h.flux j).inner (g.partials j)
  ((t 0).plus (t 1)).up (by omega)

private theorem steady (i) : Steady Ω (ball coin) (Y i) :=
  day.move.steady (wide_time i) (ball_subset (by tfast))

theorem tr [Projection] {f : Panel AsymptoticVector3} (h : Buy a f) (hi : ∀ i, Inside Ω v.Q (f i)) :
    Buy a (fun i => (frame i).tr Ω (f i)) where
  store :=
    (day.vie.asScene day.venue.board).store_static (fun s => s.tr Ω)
      (fun g _ h => g.tr_scene.reg h) varies tk law housed h.store hi
  tab i :=
    ((frame_ok i).tr_shot op).tab
      (by rw [union_empty]; exact steady i) ⟨_, law, housed, hi i⟩ (h.tab i)

theorem signal [Projection] {A : Panel AsymptoticMatrix3} (h : Buy a A)
    (hi : ∀ i, Inside Ω v.Q (A i))
    {c : Family Slot} (hc : rate 32 c) :
    Buy (a + 52) (fun i => listen c i (A i)) := by
  have hs i : Inside Ω v.Q ((frame i).reduce (A i)) :=
    .of_zero fun x hx hn => by simp [Shot.reduce, (hi i).zero_at hx hn, Lamp.lead, wedge]
  have t := tr h.reduce.divT.neg (fun i => (((frame_ok i).hose_divT op).inside law.isClosed
    (hs i)).neg)
  have r : Buy 42 (reader c) := (paint hc.bill).reduce
  exact (r.watch t).up (by omega)

end Buy

/-- Smooth affordable labelled stress. -/
structure Stress (a : ℕ) (A : Panel AsymptoticMatrix3) : Prop where
  buy : Buy a A
  inner : ∀ i, Inside Ω field (A i)
  stf : ∀ i, ∀ x ∈ Ω, STF (A i x)

/-- Push to physical coordinates. -/
def carry (A : Panel AsymptoticMatrix3) (p : Probe) := p.s.push Ω (A p.i)

def back (j : Fin 3) : Panel AsymptoticVector3 :=
  fun i x => (frame i x).F⁻¹ *ᵥ asymptoticUnitVec j

/-- Physical derivative of a stress, kept on the labels. -/
def diff (j : Fin 3) (A : Panel AsymptoticMatrix3) : Panel AsymptoticMatrix3 :=
  fun i x => dirDerivWithin univ (back j i x) (A i) x

theorem buy_back [HarmonicTransfer.FarApart] (j) : Buy 3 (back j) := by
  have m : Buy 3 (fun i x => (frame i x).F⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact buy_inverse.scale (Buy.cofactor buy_F)
  exact (m.mulVec (Buy.unit (norm_asymptoticUnitVec j).le)).mono (by rw [pow_zero, mul_one])

namespace Stress
variable {A : Panel AsymptoticMatrix3} {r : Panel 𝓡}

theorem housedIn (h : Stress a A) (i) : Inside Ω v.Q (A i) :=
  (h.inner i).mono inside

theorem src (h : Stress a A) (i) : Source Ω (A i) :=
  source (h.buy.reg i) (h.housedIn i)

theorem reg (h : Stress a A) (p) : RegularOn (carry A p) univ :=
  p.ok.regular_push op (h.src _)

theorem scale (h : Stress a A) (g : Buy d r) :
    Stress (d + a) (fun i x => r i x • A i x) :=
  ⟨g.scale h.buy,
    fun i => (h.inner i).smul _,
    fun i _ hx => (h.stf i _ hx).smul _⟩

theorem dirDerivWithin_carry (h : Stress a A) (p : Probe) (j : Fin 3) :
    dirDerivWithin univ (asymptoticUnitVec j) (carry A p) = carry (diff j A) p := by
  symm
  have g := p.ok.toIsChange op
  refine g.put_unique (fun x hx => ?_) (fun z hz => ?_)
  · have r := (h.reg p).regAt (x := p.s.Y x) Filter.univ_mem
    have b := r.cdr.dirDerivWithin_after (g.regAt hx).cdr (back j p.i x)
    rw [← jacobianWithin_mulVec, p.ok.jac _ hx, back, Matrix.mulVec_mulVec] at b
    change _ = dirDerivWithin univ (((p.s x).F * (p.s x).F⁻¹) *ᵥ _) _ _ at b
    rw [Matrix.mul_nonsing_inv _ (p.ok.density_pos hx).ne'.isUnit, Matrix.one_mulVec] at b
    exact b.symm.trans (dirDerivWithin_congr_near (g.eventually_put (A p.i) hx) _)
  · have t := g.eventually_put_off (K := v.Q) ⟨_, law, .rfl, housed⟩ (h.housedIn p.i) hz
    exact (dirDerivWithin_congr_near t _).trans (by simp [dirDerivWithin])

theorem derivative [HarmonicTransfer.FarApart] (h : Stress a A) (j) :
    Stress (a + 4) (diff j A) where
  buy :=
    have hc i := Buy.scale ((buy_back j).apply i) (h.buy.partials i)
    ((Buy.sum hc).up
      (by omega : 3 + (1 + a) ≤ a + 4)).congr op.isOpen fun _ _ _ => dirDerivWithin_eq_sum_asymptoticUnitVec ..
  inner i := .of_zero fun _ hx hn => ((h.inner i).cd op.isOpen closed _).zero_at hx hn
  stf i x hx := by
    unfold diff
    have hn := op.isOpen.mem_nhds hx
    have r := ((h.buy.reg i).regAt hn).cdr
    constructor
    · rw [← r.dirDerivWithin_transpose]
      exact dirDerivWithin_congr_near (Filter.eventually_of_mem hn (fun _ hy => (h.stf i _ hy).1)) _
    · rw [← r.dirDerivWithin_trace]
      have t : Filter.EventuallyEq (nhds x) (fun y => (A i y).trace) (fun _ => 0) :=
        Filter.eventually_of_mem hn (fun _ hy => (h.stf i _ hy).2)
      exact (dirDerivWithin_congr_near t _).trans (by simp [dirDerivWithin])

end Stress

/-- A coefficient supported on the field. -/
structure Emits (a : ℕ) (c : Family Slot) : Prop where
  buy : Buy a c
  inner : ∀ i, Inside Ω field (c i)

/-- Stress emitted at the hub. -/
def send (c : Family Slot) : Panel AsymptoticMatrix3 :=
  fun i => (frame i).paint origin (c i)

variable {c : Family Slot}

theorem Emits.rate (h : Emits a c) : rate a c :=
  ⟨h.buy, fun i => (h.inner i).mono inside⟩

theorem Emits.stress [HarmonicTransfer.FarApart] (h : Emits a c) :
    Stress (a + 8) (send c) where
  buy := h.buy.paint
  inner i := .of_zero fun _ hx hn => by
    rw [send, Shot.paint, (h.inner i).zero_at hx hn, Lamp.birth_zero]
  stf i _ hx := (lamp_ok i hx).birth_STF ..

/-- Multiplication in physical coordinates, pulled back to labels. -/
def wrap {E : Type} [SMul 𝓡 E] (r : AsymptoticVector3 → 𝓡) (A : Panel E) : Panel E :=
  fun i x => r (Y i x) • A i x

theorem carry_wrap (r) (A) (p : Probe) :
    carry (wrap r A) p = fun z => r z • carry A p z := by
  unfold carry
  refine (p.ok.toIsChange op).put_unique (fun _ hx => ?_) (fun _ hz => ?_)
  · rw [p.ok.push_apply op _ hx]; rfl
  · rw [Shot.OK.push_off _ hz, smul_zero]

theorem send_wrap (r) (c) : send (wrap r c) = wrap r (send c) :=
  funext fun _ => funext fun _ => Lamp.birth_smul ..

theorem Emits.wrapped (h : Emits a c) {r : AsymptoticVector3 → 𝓡}
    (hr : Buy d (fun i x => r (Y i x))) :
    Emits (d + a) (wrap r c) :=
  ⟨hr.scale h.buy, fun i => (h.inner i).smul _⟩

end Scatter.Console

/-! ## Delivered stress payloads -/

namespace Scatter.Console
variable [Params] [Console]

/-- A physical scalar field depending on the probe. -/
abbrev Song := Probe → AsymptoticVector3 → 𝓡

def Probe.line (p : Probe) := chord p.pt
def Probe.input (p : Probe) := p.s.push Ω p.f
def Probe.pot (p : Probe) := NearlyInternal.cNewton p.input

/-- Can read stresses multiplied by this scalar field. -/
def Delivers (d : ℕ) (H : Song) : Prop :=
  ∀ ⦃a⦄ ⦃A⦄, Stress a A → Pays (d + a) (fun p z => H p z • carry A p z)

variable {H : Song} {a d : ℕ} {e : AsymptoticVector3}

namespace Delivers

variable [Projection]

theorem zero : Delivers d (fun _ _ => 0) :=
  fun _ _ _ => Pays.zero.congr fun _ _ => (zero_smul ..).symm

variable [HarmonicTransfer.FarApart]

/-- Any hub recipe can itself serve as payload (constant in the
delivery variable). Reading the carrier alone yields an affordable
regular panel, independent of the probe input. -/
theorem reached {f : Probe → 𝓡} (h : Reach d f) :
    Delivers (d + 52) (fun p _ => f p) := by
  intro a A g
  refine ⟨fun p => f p • A p.i, fun p => (g.src _).smul_left (.const _),
    fun p => MovingDomain.put_smul (f := A p.i) (f p), fun c hc => ?_⟩
  refine ((h.scale (g.buy.signal g.housedIn hc)).up (by omega)).congr fun p => ?_
  exact (mul_comm ..).trans ((listen_act hc p.i).smul (g.src _) _ p.hx).symm

/-- A chord factor costs one unit of price exponent. -/
theorem margin (h : Delivers d H) (he : ‖e‖ ≤ 1) :
    Delivers (d + 1) (fun p z => p.line e z * H p z) := by
  intro a A g
  let r z := e ⬝ᵥ z
  have b : Buy 1 (fun i y => r (Y i y)) := (Buy.unit he).inner buy_Y
  have w : Stress (1 + a) (wrap r A) := g.scale b
  have t := ((h g).scale b).up (by omega : 1 + (d + a) ≤ d + 1 + a)
  refine (t.sub ((h w).up (by omega))).congr fun p z => ?_
  simp only [carry_wrap, Probe.line, chord, dotProduct_sub, sub_mul, sub_smul, smul_smul]
  rw [mul_comm (H p z)]

end Delivers

/-! ## Returning leg

Append one gate to an outgoing path of length at most one (possibly
zero). The packet is a label stress dependent on the probe,
generated with a fixed pre-coefficient and the outgoing signal;
the returning gate lets us read this with a chord power.
-/

variable {w : Path} {q : Terminal} {c : Family Slot} {n : ℕ}

def packet (w : Path) (q : Terminal) (c : Family Slot) (p : Probe) (y : AsymptoticVector3) :=
  run w p.i p.f y • p.s.paint (fun _ => fixed q.station) (c p.i) y

variable [Projection]

private theorem receive (hw : Way.OK (rate d) hub q w) (hl : w.length ≤ 1)
    (hc : rate d c) (he : ‖e‖ ≤ 1) (hd : 32 ≤ d)
    (hq : q.level ∈ Icc 2 6) (hn : n ≤ 4) (hg : 6 ≤ q.level + n) :
    Pays d (fun p z => p.line e z ^ n • p.s.push Ω (packet w q c p) z) := by
  have hr (p : Probe) : RegularOn (run w p.i p.f) Ω :=
    ((hw.pick law housed p.i).act p.ok op).reg p.reg
  refine ⟨fun p => p.s.chord e p.pt n (packet w q c p), fun p => ?_,
    fun p => p.ok.push_chord op .., fun u hu => ?_⟩
  · exact p.ok.chord_source
      ((p.ok.paint_source (.const _) (rate_source hc p.i)).smul_left (hr p)) _ _ _
  · let r : Leg := ⟨q, hub, n, e, c, u⟩
    have b : r.OK (rate d) :=
      ⟨hq, show 4 ∈ Icc 2 6 from ⟨by decide, by decide⟩, hn, hg, he, hc, rate_up hu hd⟩
    have z : Route d 2 hub (w ++ [r]) :=
      ⟨hw.append ⟨rfl, b, rfl⟩, by
        rw [List.length_append]
        exact ⟨Nat.succ_pos _, Nat.succ_le_succ hl⟩⟩
    refine (Reach.route z).congr fun p => ?_
    rw [run_append]
    exact p.ok.gate_signal op (.const (fixed q.station)) (.const (fixed hub.station))
      (rate_source hc p.i) (rate_source hu p.i) e n (hr p) p.hx

/-- Feed the original input directly, with degree-two chord. -/
theorem Emits.feed (h : Emits a c) (he : ‖e‖ ≤ 1) :
    Pays (32 + a) (fun p z => (p.line e z ^ 2 * p.input z) • carry (send c) p z) := by
  have t := receive (q := hub) (w := []) rfl (Nat.zero_le _)
    (rate_up h.rate (Nat.le_add_left a 32)) he (by omega)
    ⟨by decide, by decide⟩ (by decide : 2 ≤ 4) le_rfl
  refine t.congr fun p z => ?_
  rw [mul_smul]
  congr 1
  unfold Probe.input carry
  by_cases hz : z ∈ p.s.Y '' Ω
  · obtain ⟨y, hy, rfl⟩ := hz
    rw [p.ok.push_apply op _ hy, p.ok.push_apply op _ hy, p.ok.push_apply op _ hy]
    rfl
  · rw [Shot.OK.push_off _ hz, Shot.OK.push_off _ hz, zero_smul]

/-! ## Returning a broadcast

Broadcast to unknown stations, then apply one returning gate to each.
Combine by moments; the three serif panels are chosen in terms of the
desired carrier, independently of probe.
-/

private def font (A : Panel AsymptoticMatrix3) (j : Fin 3) : Family Slot :=
  fun i y => (L i y).serif j (A i y)

variable [HarmonicTransfer.FarApart]

omit [Projection] in
private theorem rate_font {A} (h : Stress a A) (j) : rate (6 + a) (font A j) :=
  ⟨(buy_L.serif h.buy (one_le_pow₀ coin_ge) j).mono (by rw [pow_one, pow_add]),
    fun i => .of_zero fun _ hx hn => by
      rw [font, (h.housedIn i).zero_at hx hn, Lamp.serif_zero]⟩

variable [Broadcasts]

private theorem returned (b : Tone)
    (pull : ∀ p y, H p (p.s.Y y) = b.value p.s Ω p.f y)
    (he : ‖e‖ ≤ 1) (hn : n ≤ 4) (hg : 4 ≤ b.order + n) :
    Delivers 32 (fun p z => p.line e z ^ n * H p z) := by
  intro a A h
  have lo : 5 ≤ b.order + 2 := by cases b <;> simp [Tone.order]
  have hi : b.order + 2 ≤ 6 := by cases b <;> simp [Tone.order]
  choose m w dest hw heq using fun j => Broadcasts.fan b j (b.order + 2) lo le_rfl
  let q j i : Terminal := ⟨dest j i, b.order + 2⟩
  have t j i := receive (q := q j i)
    ((hw j i).up (by omega : 2 ≤ 32 + a)).1 (hw j i).2.2
    (rate_up (rate_font h j) (by omega)) he (by omega)
    ⟨show 2 ≤ b.order + 2 by omega, hi⟩ hn (show 6 ≤ b.order + 2 + n by omega)
  refine (Pays.sum fun j => Pays.sum (t j)).congr fun p z => ?_
  simp only [← Finset.smul_sum, mul_smul]
  congr 1
  unfold carry
  by_cases hz : z ∈ p.s.Y '' Ω
  · obtain ⟨y, hy, rfl⟩ := hz
    simp only [p.ok.push_apply op _ hy, pull]
    by_cases hy' : y ∈ field
    · exact ((lamp_ok p.i hy).engrave (h.stf p.i y hy) dest
        (fun j i => run (w j i) p.i p.f y) _ (fun j => heq j p y hy')).symm
    · simp only [packet, Shot.paint, font, (h.inner p.i).zero_at hy hy',
        Lamp.serif_zero, Lamp.birth_zero, smul_zero, Finset.sum_const_zero]
  · simp only [Shot.OK.push_off _ hz, Finset.sum_const_zero, smul_zero]

theorem delivers_pot : Delivers 32 Probe.pot := by
  have t := returned (H := Probe.pot) .potential (fun _ _ => rfl)
    (norm_asymptoticUnitVec 0).le (by decide : 0 ≤ 4) (by decide)
  simpa only [pow_zero, one_mul] using t

theorem delivers_grad (j) (he : ‖e‖ ≤ 1) :
    Delivers 32 (fun p z => p.line e z * NearlyInternal.cPDNewton j p.input z) := by
  have t := returned (H := fun p => NearlyInternal.cPDNewton j p.input) (.gradient j)
    (fun _ _ => rfl) he (by decide : 1 ≤ 4) le_rfl
  simpa only [pow_one] using t

end Scatter.Console
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes

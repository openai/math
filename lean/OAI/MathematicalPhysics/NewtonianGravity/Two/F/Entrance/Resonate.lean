module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance.Spec

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance.Solve
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Leg
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Join
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.UltraTaylor
import OAI.MathematicalPhysics.NewtonianGravity.UltraImplicit

noncomputable section

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance

open Ul Leg Pair
open scoped Gauge Close FastNormed

variable [World]

/-- A physical planar point and two area frames, all limited. -/
structure Post where
  x : Ul Pair
  E : Ul End
  N : Ul End
  dx : un x ≼⟦⊥⟧ 1
  eDet : udet E = 1
  nDet : udet N = 1
  dE : un E ≼⟦⊥⟧ 1
  dN : un N ≼⟦⊥⟧ 1

namespace Post

variable (p : Post)

/-- Base point, with nominal spin and zero bindings. -/
def z := atZero (1 : Ul ℝ) p.x

/-- Distinguished tangent. -/
def v := uclm p.E (std e₁)

def w := uclm p.E (std e₂)

end Post

/-- Carries post to post, modulo flat errors. -/
structure Route (T : Setup) (c : Clock) (p q : Post) (A : Leg ℝ) : Prop where
  valid : A.Valid c.p p.z
  wet {y} : y ≈⟦c.p⟧ p.z → A.Wet T y.fst y
  trans {y} : y ≈⟦c.p⟧ p.z → A.q y ≍⟦c.g⟧ 1
  point : A.center p.z ≈⟦c.p⟧ q.x
  east : A.east p.z * p.E ≈⟦c.p⟧ q.E
  north : A.north p.z * p.N ≈⟦c.p⟧ q.N

/-- Amplification at scale L relative to posts, with leading signatures a, b, G. -/
structure Amp (c : Clock) (p q : Post) (A : Leg ℝ) (L : Ul ℝ)
    (a b : ℝ) (G : End) : Prop where
  pos :
    un (ud A.center p.z spin - (std a * L) • q.w) ≺⟦c.l⟧ L
  slope :
    un (uclm (ud A.east p.z spin) p.v - (std b * L^4) • q.w) ≺⟦c.l⟧ L^4
  curve (v) :
    un v ≼⟦c.l⟧ 1 → un (uclm (ud A.east p.z (atZero 0 v)) p.v) ≼⟦c.l⟧ L
  normal :
    un (ud A.north p.z (atZero 0 p.v) * p.N - L • (q.N * std G)) ≺⟦c.l⟧ L

/-- Twisted repeat delivers all three leading signals. -/
def Resonance (T : Setup) (c : Clock) : Prop :=
  ∃ p q A L a b G,
    Route T c p q A ∧ Amp c p q A L a b G ∧
    un p.x ≤ std T.r ∧ un q.x ≤ std T.r ∧
    L ≍⟦c.l⟧ c.sl (-1/16) ∧ a ≠ 0 ∧ b ≠ 0 ∧
    ∃ F : End, F.det = 1 ∧ (((F * G * adj F) e₁).1 ≠ 0)

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance
end

/-!
# Elliptic repetition as a leg

Collapse the itinerary from the boundary value problem to one leg.
It is a genuine passage; its phase transmission can only have
subexponential cost at scale K.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance.Drum

open Ul Pair
open scoped Gauge Close FastNormed

variable [World]
variable (d : Drum)

local notation "g" => d.c.l
local notation "δ" => d.step
local notation "ν" => (δ^4 : Ul ℝ)
local notation "ρ" => (δ^3 : Ul ℝ)
local notation "ζ" => (δ^9 : Ul ℝ)
local notation "β" => (δ^20 : Ul ℝ)
local notation "here" => d.input base

section
local notation "p" => d.c.p

def trail (A : Leg ℝ) (x : Ul Stage) := (A.f (d.input x)).fst

/-- A leg with prescribed leading behaviour on rescaled arguments,
valid in physical coordinates on the monad at the √K gauge. -/
structure Repeat (A : Leg ℝ) : Prop where
  valid : A.Valid p here
  wet {z} : z ≈⟦p⟧ here → A.Wet d.T z.fst z
  trans {z} : z ≈⟦p⟧ here → A.q z ≍⟦d.c.g⟧ 1
  scaled : Good g ⊤ (d.trail A) base 1
  planar {x} : x ≈⟦g⟧ base → un ((d.trail A x).fst - d.leading x) ≼⟦g⟧ δ^5
  normal {x} : x ≈⟦g⟧ base → un ((d.trail A x).snd - d.spinning x) ≼⟦g⟧ δ^12

/-! ## Properties of constituents and winds -/

@[ultra] def mount (q : Ul Stage) : Ul Dock :=
  pair q.snd.fst (pair q.snd.snd.fst (d.ride q).snd.fst)

@[ultra] def leave (q : Ul Stage) : Ul Dock :=
  pair (d.ride q).fst (pair q.snd.snd.snd (d.ride q).snd.snd)

abbrev Fee := Ul (Stage → Pair)

/-- Passage with fee continuous at z. Used with μ internal. -/
@[ultra] def SailFor (z : Ul Stage) (x y : Ul Dock) (μ : Ul Stage → Ul Pair) :=
  Sails d.T z.fst .past .future x y (μ z) ∧
  std (ContinuousAt (X := Stage) (Y := Pair)) (pack μ) z

lemma constituent :
    (∃ μ : Fee, ∀ q, q ≈⟦g⟧ d.pier → d.SailFor q (d.mount q) (d.leave q) μ) ∧
    ∀ q, q ≈⟦g⟧ d.pier → (ud d.ride q binding).snd.fst ≍⟦p⟧ 1 := by
  obtain ⟨⟨f, fee⟩, h, ef, _⟩ := Leg.fixed d.c.small_bot d.physical rfl
  change f = d.ride at ef
  subst f
  obtain ⟨μ, rfl⟩ : Internal fee := (h.wet .nrefl).cont.internal
  refine ⟨⟨μ, fun q hq => ?_⟩, fun _ hq => (h.cost (hq.mono bot_le)).mono bot_le⟩
  have hw := h.wet (hq.mono bot_le)
  exact ⟨hw.wet, hw.cont.cont⟩

lemma step_unit : δ ≍⟦p⟧ 1 :=
  (d.size.mono d.c.lp).trans (d.c.sl_unit _)

/-- Apply the winding law in its scalar gap argument, at the power gauge where
the mesh is tiny. The differential becomes a unit at the √K gauge. -/
lemma blow {q r} (hq : q ≈⟦g⟧ d.pier) (hr : r ≈⟦g⟧ d.pier) :
    std (Wind.Safe d.T.par) d.η (d.gap q r) ∧
    Good p ⊤ d.wind (d.gap q r) 1 ∧
    ∀ v, ud d.wind (d.gap q r) v ≍⟦p⟧ v := by
  have bd : un (d.gap q r) ≼⟦g⟧ 1 := by
    vgrade [(d.goodRide hq).val, (d.goodRide hr).val] unfolding [gap]
  have tiny : un d.η ≺⟦g⟧ 1 := by weigh d [d.norm]
  have h := Tie.law d.ok.par_pos ((Good.const d.η).mono tiny.le) tiny (Good.id bd)
  refine ⟨h.safe, h.good.gauge d.c.lp, fun v => ?_⟩
  obtain ⟨c, hc, e⟩ := h.tangent
  specialize e v (ud_const ..)
  rw [ud_id] at e
  change ud d.wind _ _ = _ at e
  rw [e]
  have hc : c ≍⟦g⟧ d.c.sl 3.75 := by weigh d [hc, d.fst, d.snd]
  trop [(hc.mono d.c.lp).trans (d.c.sl_unit _)]

/-! ## Smooth itinerary in physical variables -/

abbrev Script := Ul (ℕ → Stage → Stage)

structure Play (P : Script) : Prop where
  good : ∀ i ≤ d.N, Good p ⊤ (P i) here 1
  steps {z} : z ≈⟦p⟧ here → d.Itinerary z (fun i => P i z)

@[ultra] def zoom (z : Ul Stage) : Ul Stage :=
  pair (ν⁻¹ * (z.fst - 1)) (pair (pair
    (ρ⁻¹ • (uadj d.C ⋆ (z.snd.fst.fst - d.star)))
    (ζ⁻¹ • (uadj d.D ⋆ z.snd.fst.snd))) (β⁻¹ • z.snd.snd))

lemma here_bound : un here ≼⟦p⟧ 1 :=
  (show un here ≼⟦g⟧ 1 from by weigh d [d.base_bound] [input, u, start]).mono d.c.lp

lemma zoom_left (x) : d.zoom (d.input x) = x := by
  refine upair_ext ?_ (upair_ext (upair_ext ?_ ?_) ?_) <;>
    weigh d [uadj_mul_cancel d.detC, uadj_mul_cancel d.detD] [zoom, input, u, start]

lemma zoom_right (z) : d.input (d.zoom z) = z := by
  refine upair_ext ?_ (upair_ext (upair_ext ?_ ?_) ?_) <;>
    weigh d [umul_adj_cancel d.detC, umul_adj_cancel d.detD] [zoom, input, u, start]

lemma good_zoom : Good p ⊤ d.zoom here 1 := by
  unfold zoom
  ujet! <;> vgrade [d.here_bound, d.step_unit] unfolding [star, uadj, C, D]

lemma playback {S} (h : d.Score S) :
    ∃ P, d.Play P ∧ ∀ i x, P i (d.input x) = S i x := by
  obtain ⟨P, e⟩ : ∃ P : Script, ∀ i z, P i z = S i (d.zoom z) := by
    transfer; exact ⟨_, fun i z => rfl⟩
  refine ⟨P, ⟨fun i hi => ?_, ?_⟩, fun _ _ => by rw [e, d.zoom_left]⟩
  · rw [funext (e i)]
    exact d.good_zoom.post (by rw [d.zoom_left]; exact (h.good i hi).gauge d.c.lp) le_top
  · intro z hz
    have hn := hz.nmap d.good_zoom
    rw [d.zoom_left] at hn
    simpa only [e, d.zoom_right] using h.itinerary _ (hn.mono d.c.lp)

/-- Index of the last constituent. -/
def tail := std Nat.pred d.N

lemma last : d.tail + 1 = d.N := by
  unfold tail
  transfer [d.posN]
  exact Nat.succ_pred_eq_of_pos

lemma last_lt : d.tail < d.N := by transfer [d.last]; omega

def land (P : Script) (i : Ul ℕ) (z : Ul Stage) :=
  d.ride (P i z)

def whole (P : Script) (z : Ul Stage) : Ul Dock :=
  pair (P d.N z).snd.fst (pair (d.land P 0 z).snd.fst (d.land P d.tail z).snd.snd)

namespace Play

variable {d} {P : Script} (h : d.Play P)
include h

lemma smooth {i} (hi : i ≤ d.N) :
    Good p ⊤ (d.land P i) here 1 :=
  (h.good i hi).post ((d.goodRide.shift ((h.steps .nrefl).near i hi)).gauge d.c.lp) le_top

lemma good_whole : Good p ⊤ (d.whole P) here 1 :=
  (h.good _ le_rfl).snd.fst.pair
    ((h.smooth d.posN.le).snd.fst.pair (h.smooth d.last_lt.le).snd.snd)

/-! ## Accumulating the passage fees -/

variable {μ : Fee} {z : Ul Stage} (hz : z ≈⟦d.c.p⟧ d.input base)

include hz in
lemma sail_one
    (hμ : ∀ q, q ≈⟦g⟧ d.pier → d.SailFor q (d.mount q) (d.leave q) μ)
    {i} (hi : i ≤ d.N) :
    d.SailFor z (d.mount (P i z)) (d.leave (P i z)) (fun w => μ (P i w)) := by
  obtain ⟨a, b⟩ := hμ _ ((h.steps hz).near i hi)
  rw [(h.steps hz).spin i hi] at a
  exact ⟨a, (Cts.comp ⟨internal_app μ, b⟩ ((h.good _ hi).shift hz).cts).cont⟩

@[ultra] def toll (d : Drum) (P : Script) (i : Ul ℕ) (z : Ul Stage) :=
  std (windFee d.T) (pair z.fst (d.leave (P i z)))

include hz in
lemma sail_step
    (hμ : ∀ q, q ≈⟦g⟧ d.pier → d.SailFor q (d.mount q) (d.leave q) μ)
    {i} (hi : i+1 < d.N) {b : Fee} {x}
    (a : d.SailFor z x (d.leave (P i z)) b) :
    d.SailFor z x (d.leave (P (i+1) z)) (fun w => b w + toll d P i w + μ (P (i+1) w)) := by
  have hi' : i < d.N := by transfer [hi]; omega
  have t := h.steps hz
  have k := h.sail_one hz hμ hi.le
  have hs := (d.blow (t.near _ hi'.le) (t.near _ hi.le)).1
  obtain ⟨hw, hc⟩ := a.1.link k.1 d.ok d.mesh
    (by simp only [mount, leave, snd_pair]; exact hs)
    (by simp only [mount, leave, fst_pair]; exact t.place _ hi')
    (by simp only [mount, leave, fst_pair, snd_pair]; exact t.bind _ hi')
    (by simp only [mount, leave, fst_pair, snd_pair]; exact (t.bind _ hi').trans (t.link _ hi))

  have hd : Good p ⊤ (fun w => pair w.fst (d.leave (P i w))) z 1 := by
    have hr := (h.smooth hi'.le).shift hz
    exact (Good.id (hz.nbound d.here_bound)).fst.pair
      (hr.fst.pair (((h.good _ hi'.le).shift hz).snd.snd.snd.pair hr.snd.snd))
  refine ⟨hw, ?_⟩
  transfer [a.2, k.2, hc.cont, hd.cts.cont]
  exact fun a k hc hd => (a.add (hc.comp_of_eq hd rfl)).add k

omit h [World] in
private lemma tally (b : Stage → Pair) (f g' : ℕ → Stage → Pair) :
    ∃ a : ℕ → Stage → Pair, (∀ z, a 0 z = b z) ∧
      ∀ i z, a (i+1) z = a i z + g' i z + f i z :=
  ⟨Nat.rec (motive := fun _ => Stage → Pair) b (fun i b z => b z + g' i z + f i z),
    fun _ => rfl, fun _ _ => rfl⟩

omit h [World] in
private lemma shortInd {n k : ℕ} {M : ℕ → Prop}
    (s : ∀ i, i+1 < n → M i → M (i+1)) (h : M 0) (hk : k < n) : M k := by
  induction k with
  | zero => exact h
  | succ i ih => exact s i hk (ih (by omega))

lemma sail :
    ∃ bill : Fee, ∀ z, z ≈⟦p⟧ here →
      d.SailFor z (d.mount (P 0 z)) (d.leave (P d.tail z)) bill := by
  obtain ⟨μ, hμ⟩ := d.constituent.1
  obtain ⟨a, a0, aStep⟩ : ∃ a : Ul (ℕ → Stage → Pair),
      (∀ w, a 0 w = μ (P 0 w)) ∧
      ∀ i w, a (i+1) w = a i w + toll d P i w + μ (P (i+1) w) := by
    transfer
    exact tally _ _ _
  refine ⟨a d.tail, fun z hz => ?_⟩
  let M (i) := d.SailFor z (d.mount (P 0 z)) (d.leave (P i z)) (a i)
  have m0 : M 0 := by unfold M; rw [funext a0]; exact h.sail_one hz hμ d.posN.le
  have ms : ∀ i, i+1 < d.N → M i → M (i+1) := by
    intro i hi mi
    unfold M
    rw [funext (aStep i)]
    exact h.sail_step hz hμ hi mi
  unfold M at m0 ms
  transfer [ms, m0, d.last_lt]
  intro ms m0 hk
  exact shortInd ms m0 hk

lemma cargo :
    ∃ A : Leg ℝ, A.f = d.whole P ∧ A.Valid p here ∧
      ∀ z, z ≈⟦p⟧ here → A.Wet d.T z.fst z := by
  obtain ⟨μ, hμ⟩ := h.sail
  let A : Leg ℝ := ⟨d.whole P, μ⟩
  have wet z (hz : z ≈⟦p⟧ here) : A.Wet d.T z.fst z := by
    have t := h.steps hz
    have place := t.place _ d.last_lt
    have bind := t.bind _ d.last_lt
    rw [d.last] at place bind
    refine ⟨?_, internal_app μ, (hμ z hz).2⟩
    have s := (hμ z hz).1
    rw [mount, t.start, t.first, leave, place, bind, t.last] at s
    simpa only [A, Leg.src, Leg.dst, whole, land, fst_pair, snd_pair]
  exact ⟨A, rfl, Leg.valid_of_wet id d.c.small_p d.here_bound
    h.good_whole wet, wet⟩

end Play

/-!
## Phase transmission

Differentiate in the final binding. The size of the variation just before
a constituent is read on the arguments (including the final binding of
that constituent). It controls that constituent's two shores. Conversely
control of the initial shore gives control of all arguments, because the
constituent has unit transmission.

Use gauge p at height √K. Then even wind costs are unit at each step. Over
the whole itinerary the variation can thus amplify only subexponentially
at scale K. Since it starts controlled by phase transmission and the last
binding variation is 1, we're done.
-/

lemma roll {a : Ul ℕ → Ul ℝ} (ha : Internal a) (hn : ∀ i, 0 ≤ a i)
    (h : ∀ i < d.tail, a (i+1) ≼⟦p⟧ a i) :
    a d.tail ≼⟦d.c.g⟧ a 0 := by
  have e : exp (sqrt d.c.K) = d.c.sp (-1) := by
    rw [Clock.sp, Gauge.Scale.ofHeight_apply]
    transfer
    rw [Rat.cast_neg, Rat.cast_one, neg_mul_neg, mul_one]
  obtain ⟨a, rfl⟩ := ha
  have hs : ∀ i < d.tail, a (i+1) ≤ exp (sqrt d.c.K) * a i := by
    intro i hi
    rw [e]
    trop [d.c.tiny_p, hn i, h i hi]
  have hh : a d.tail ≤ exp (num d.tail * sqrt d.c.K) * a 0 := by
    transfer [hs]
    rw [Real.exp_nat_mul]
    exact le_geom (Real.exp_pos _).le _
  have tiny : num d.tail * sqrt d.c.K ≺⟦⊥⟧ d.c.K := by
    trop [d.c.pos, d.c.sl_neg_one, d.c.tiny_l, d.size, d.num_bound d.last_lt.le]
  have he : exp (num d.tail * sqrt d.c.K) ≍⟦d.c.g⟧ 1 :=
    Gauge.Scale.exp_tiny d.c.pos d.c.inf tiny
  trop [he, hn d.tail, hh]

lemma control {q v : Ul Stage} (hq : q ≈⟦g⟧ d.pier) {a}
    (hs : v.fst = 0)
    (hc : un v.snd.fst ≼⟦p⟧ a)
    (hb : v.snd.snd.fst ≼⟦p⟧ a)
    (hf : (ud d.ride q v).snd.fst ≼⟦p⟧ a) :
    un v ≼⟦p⟧ a := by
  let t := v.snd.snd.snd
  let w := pair v.fst (pair v.snd.fst (pair v.snd.snd.fst (0 : Ul ℝ)))
  have e : v = w + t • binding := by
    refine upair_ext ?_ (upair_ext ?_ (upair_ext ?_ ?_)) <;>
      vgrade [] unfolding [w, t, binding]
  have hw : un w ≼⟦p⟧ a := by
    unfold w; trop [hs, hc, hb]
  have hr := ((d.goodRide.shift hq).gauge d.c.lp).ud_le le_top w
  rw [one_mul] at hr
  have dw := (hr.trans hw).vsnd.vfst.nreal
  rw [e, ud_add_input, ud_smul_input, usnd_add, ufst_add, usnd_smul, ufst_smul, smul_eq_mul] at hf
  have ht : t ≼⟦p⟧ a := by trop [d.constituent.2 _ hq, dw, hf]
  rw [e]
  trop [hw, ht, show un binding ≼⟦p⟧ 1 from by vgrade [] unfolding [binding]]

namespace Play

variable {d} {P : Script} (h : d.Play P) {z : Ul Stage}
  (hz : z ≈⟦d.c.p⟧ d.input base)

include h hz

lemma d_spin {i} (hi : i ≤ d.N) : (ud (P i) z binding).fst = 0 := by
  have e := ud_match d.c.small_p (fun w hw => (h.steps (z := w) hw).spin _ hi) hz binding
    (by udpair [(h.good _ hi).shift hz])
  exact e.trans (fst_pair ..)

/-- Initial variation controlled by phase transmission. -/
lemma initial :
    un (ud (P 0) z binding) ≼⟦p⟧ (ud (d.whole P) z binding).snd.fst := by
  have hs := d.posN.le
  have hp := (h.good _ hs).shift hz
  have hn := (h.steps hz).near _ hs
  apply d.control hn (h.d_spin hz hs)
  · have e := ud_match d.c.small_p (fun w hw => (h.steps (z := w) hw).start) hz binding
      (by udpair [hp])
    rw [e, binding, snd_pair, fst_pair]
    trop
  · have e := ud_match d.c.small_p (fun w hw => (h.steps (z := w) hw).first) hz binding
      (by udpair [hp])
    rw [e, binding, snd_pair, snd_pair, fst_pair]
    trop
  · have he : ∀ w, w ≈⟦p⟧ here →
        (d.ride (P 0 w)).snd.fst = (d.whole P w).snd.fst := by
      intro w _
      rw [whole, snd_pair, fst_pair, land]
    have e := ud_match d.c.small_p he hz binding
      (by udpair [hp, d.goodRide.shift hn, h.good_whole.shift hz])
    rw [e]

/-- Control of the argument variation propagates across one step.
Indeed, the i-th ride controls the (i+1)st center variation, their shared
binding is already controlled, and the phase difference is controlled in
variation as well by that binding, via the winding relation. -/
lemma propagate {i} (hj : i+1 < d.N) :
    un (ud (P (i+1)) z binding) ≼⟦p⟧ un (ud (P i) z binding) := by
  have t w := h.steps (z := w)
  have hi : i < d.N := by transfer [hj]; omega
  have ai := (h.good _ hi.le).shift hz
  have aj := (h.good _ hj.le).shift hz
  have ni := (t _ hz).near _ hi.le
  have nj := (t _ hz).near _ hj.le
  have ri := (d.goodRide.shift ni).gauge d.c.lp
  have rj := d.goodRide.shift nj
  have a : un (ud (P i) z binding) ≼⟦p⟧ un (ud (P i) z binding) := .refl ..
  have b : un (ud d.ride (P i z) (ud (P i) z binding)) ≼⟦p⟧ un (ud (P i) z binding) := by
    simpa only [one_mul] using ri.ud_le le_top (ud (P i) z binding)

  have eb := ud_match d.c.small_p (fun w hw => (t w hw).bind _ hi) hz binding (by udpair [ai, aj])
  have hb := eb ▸ a.vsnd.vsnd.vsnd.nreal
  refine d.control nj (h.d_spin hz hj.le) ?_ hb ?_
  · have e := ud_match d.c.small_p (fun w hw => (t w hw).place _ hi) hz binding
      (by udpair [ai, aj, ri])
    exact e ▸ b.vfst
  · obtain ⟨_, hw, cost⟩ := d.blow ni nj
    unfold gap at hw cost
    have e := ud_match d.c.small_p (fun w hx => (t w hx).link _ hj) hz binding
      (by unfold gap; udpair [ai, aj, ri, rj, hw])
    rw [e] at hb
    exact (((cost _).2.trans hb).vnorm.nbound b.vsnd.vsnd).nreal

lemma transmit :
    (ud (d.whole P) z binding).snd.fst ≍⟦d.c.g⟧ 1 := by
  constructor
  · exact ((h.good_whole.shift hz).vbound (by vgrade [] unfolding [binding])).vsnd.vfst.nreal.mono d.c.pg

  have he : ∀ w, w ≈⟦p⟧ here → (P d.tail w).snd.snd.snd = w.snd.snd.snd := by
    intro w hw
    have t := h.steps hw
    rw [t.bind _ d.last_lt, d.last, t.last]
  have e := ud_match d.c.small_p he hz binding (by udpair [(h.good _ d.last_lt.le).shift hz])
  rw [show binding.snd.snd.snd = 1 from by vgrade [] unfolding [binding]] at e

  have step (i) (hi : i < d.tail) := h.propagate hz (i := i) (by transfer [d.last, hi]; omega)
  have hi : Internal (fun i => un (ud (P i) z binding)) := by transfer; trivial
  have ha := (d.roll hi (fun i => un_nonneg _) step).trans
    ((h.initial hz).mono d.c.pg)
  exact e ▸ ha.vsnd.vsnd.vsnd.nreal

end Play

theorem collapse : ∃ A, d.Repeat A := by
  obtain ⟨S, hs⟩ := d.score
  obtain ⟨P, hp, ep⟩ := d.playback hs
  obtain ⟨A, ea, av, aw⟩ := hp.cargo
  have e : d.trail A = fun x => (S d.N x).snd.fst := by
    funext x
    rw [trail, ea, whole, fst_pair, ep]
  refine ⟨A, av, fun hz => aw _ hz, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [Leg.q, ea]
    exact hp.transmit hz
  · rw [e]; exact (hs.good _ le_rfl).snd.fst
  · rw [e]; exact fun hx => hs.planar _ hx
  · rw [e]; exact fun hx => hs.normal _ hx

end

/-!
# Amplification estimates at the elliptic repetition

Use interpolation to differentiate the scaled estimates on centers; read
off the linear and quadratic effects, in particular mixed derivatives
controlling the change in slope and the normal amplitude.
-/

open Leg

local notation "α" => std (deriv d.e.θ 1)

/-! ## Differentiation preliminaries -/

def horizontal (v : Ul Pair) : Ul Stage := atZero 0 v

def vertical (v : Ul Pair) : Ul Stage := pair 0 (pair (pair 0 v) 0)

lemma base_t : base.fst = 0 := by rw [base, atZero, fst_pair]

lemma base_x : base.snd.fst.fst = std e₁ := by
  vgrade [] unfolding [base, atZero]

lemma good_input : Good g ⊤ d.input base 1 := by
  unfold input
  have hid : Good g ⊤ (fun x => x) base 1 := Good.id d.base_bound
  ujet! [d.goodU, d.good_start hid.snd.fst] <;> weigh d [d.base_bound, base_t]

lemma map_input {x} (hx : x ≈⟦d.c.p⟧ base) :
    d.input x ≈⟦d.c.p⟧ here :=
  hx.nmap (d.good_input.gauge d.c.lp)

lemma east_in (x v) :
    ud d.input x (horizontal v) = ρ • horizontal (d.C ⋆ v) := by
  unfold input start u
  udiff
  vgrade [] unfolding [horizontal, atZero]

lemma north_in (x v) :
    ud d.input x (vertical v) = ζ • vertical (d.D ⋆ v) := by
  unfold input start u
  udiff
  vgrade [] unfolding [vertical]

lemma spin_in :
    ud d.input base spin = ν • spin := by
  unfold input start u
  udiff
  vgrade [] unfolding [spin]

lemma good_leading : Good g ⊤ d.leading base 1 := by
  have hr : Good g ⊤ (d.R d.N) base.fst 1 := base_t.symm ▸ d.goodR le_rfl
  unfold leading shift
  ujet! [hr] <;> weigh d [d.base_bound]

lemma good_spinning : Good g ⊤ d.spinning base 1 := by
  have hs : Good g ⊤ (d.S d.N) base.fst 1 := base_t.symm ▸ d.goodS le_rfl
  unfold spinning twist rad uarea
  ujet! [hs] <;> weigh d [d.base_bound]

lemma leading_d {x} (hx : x ≈⟦d.c.p⟧ base) (v) :
    ud d.leading x (horizontal v) = ρ • (d.C ⋆ d.R d.N x.fst ⋆ v) := by
  have ht := (hx.mono d.c.lp).nfst
  rw [base_t] at ht
  unfold leading shift
  udiff [(d.goodR le_rfl).shift ht]
  vgrade [] unfolding [horizontal, atZero, ud]

lemma spinning_d {x} (hx : x ≈⟦d.c.p⟧ base) (v) :
    ud d.spinning x (vertical v) =
      ζ • (d.D ⋆ d.S d.N x.fst ⋆ (v + (δ^2 * rad x.snd.fst.fst) • (d.G ⋆ v))) := by
  have ht := (hx.mono d.c.lp).nfst
  rw [base_t] at ht
  unfold spinning twist rad uarea
  udiff [(d.goodS le_rfl).shift ht]
  vgrade [] unfolding [vertical, ud]

omit [World] in
lemma mul_basis : J e₁ = e₂ := by simp only [J_apply, e₁, e₂, neg_zero]

lemma J_basis : std J ⋆ std e₁ = std e₂ := by transfer; exact mul_basis

lemma leading_spin :
    un (ud d.leading base spin - ρ • (α • (d.C ⋆ d.R d.N 0 ⋆ std e₂))) ≼⟦g⟧ ν := by
  unfold leading shift
  udiff [d.goodR le_rfl]
  · simp only [spin, fst_pair, base_t]
    weigh d [d.dR, d.bdR d.N 0, base_x, J_basis]
  · rw [base_t]; exact .nrefl

/-! ## The estimates on centers hold on full jets -/

def Perror (A : Leg ℝ) (x : Ul Stage) :=
  ρ⁻¹ • (A.center (d.input x) - d.leading x)

def Nerror (A : Leg ℝ) (x : Ul Stage) :=
  ζ⁻¹ • ((A.f (d.input x)).fst.snd - d.spinning x)

namespace Repeat

variable {d} {A : Leg ℝ} (h : d.Repeat A)
include h

lemma goodP : Good g ⊤ (d.Perror A) base (δ^2) := by
  have rough := h.scaled.fst.sub d.good_leading
  have sharp := rough.improve d.c.sl_small (-1) (by weigh d []) (fun _ hx => h.planar hx)
  exact ((Good.const _).smul sharp).mono (by weigh d [])

lemma goodN : Good g ⊤ (d.Nerror A) base ρ := by
  have rough := h.scaled.snd.sub d.good_spinning
  have sharp := rough.improve d.c.sl_small (-1) (by weigh d []) (fun _ hx => h.normal hx)
  exact ((Good.const _).smul sharp).mono (by weigh d [])

lemma move :
    ud A.center here spin =
      ν⁻¹ • (ud d.leading base spin + ρ • ud (d.Perror A) base spin) := by
  unfold Perror
  udiff [d.good_input, h.valid.center_good, d.good_leading]
  rw [d.spin_in, ud_smul_input]
  weigh d []

end Repeat

/-! ## Read off the two transported frames -/

/-- Error in east transport, tested on v in the initial frame coordinates. -/
def drift (A : Leg ℝ) (v : Ul Pair) (x : Ul Stage) :=
  ud (d.Perror A) x (horizontal v)

/-- Error in north transport, tested on v in the initial frame coordinates. -/
def tilt (A : Leg ℝ) (v : Ul Pair) (x : Ul Stage) :=
  ud (d.Nerror A) x (vertical v)

namespace Repeat

variable {d} {A : Leg ℝ} (h : d.Repeat A)
include h

lemma drift {v} (hv : un v ≼⟦g⟧ 1) : Good g ⊤ (d.drift A v) base (δ^2) :=
  (h.goodP.ud le_top _).mono (by weigh d [hv] [horizontal, atZero])

lemma tilt {v} (hv : un v ≼⟦g⟧ 1) : Good g ⊤ (d.tilt A v) base ρ :=
  (h.goodN.ud le_top _).mono (by weigh d [hv] [vertical])

-- Use c.p here: the scaled estimates hold on a larger monad,
-- but we have the physical jets at c.p.
lemma east (v) (x) (hx : x ≈⟦d.c.p⟧ base) :
    A.east (d.input x) ⋆ d.C ⋆ v =
      d.C ⋆ d.R d.N x.fst ⋆ v + d.drift A v x := by
  have hx' := hx.mono d.c.lp
  have ha := h.valid.shift (d.map_input hx)
  unfold Drum.drift Perror
  udiff [d.good_input.shift hx', d.good_leading.shift hx', ha.center_good]
  rw [d.leading_d hx, d.east_in, ud_smul_input, horizontal, ha.east_apply]
  weigh d []

lemma north (v) (x) (hx : x ≈⟦d.c.p⟧ base) :
    A.north (d.input x) ⋆ d.D ⋆ v =
      (d.D ⋆ d.S d.N x.fst ⋆ (v + (δ^2 * rad x.snd.fst.fst) • (d.G ⋆ v))) +
        d.tilt A v x := by
  have hx' := hx.mono d.c.lp
  have ha := h.valid.shift (d.map_input hx)
  unfold Drum.tilt Nerror
  udiff [d.good_input.shift hx', d.good_spinning.shift hx', ha.good]
  rw [d.spinning_d hx, d.north_in, ud_smul_input, ufst_smul, usnd_smul, vertical, A.north_apply]
  weigh d []

/-- Differential of the transported east frame on its distinguished tangent. -/
lemma east_d (w) :
    ud A.east here (ud d.input base w) ⋆ d.C ⋆ std e₁ =
      (w.fst * α) • (d.C ⋆ d.R d.N 0 ⋆ std e₂) + ud (d.drift A (std e₁)) base w := by
  have he : un (std e₁) ≼⟦g⟧ 1 := by vgrade []
  have hr : Good g ⊤ (d.R d.N) base.fst 1 := base_t.symm ▸ d.goodR le_rfl
  have e := ud_match d.c.small_p (h.east (std e₁)) .nrefl w
    (by udpair [d.good_input, h.valid.east_good, hr, h.drift he])
  have der :
      ud (d.R d.N) base.fst w.fst = (w.fst * α) • (d.R d.N 0 * std J) := by
    have r := ud_smul_input (d.R d.N) 0 1 w.fst
    rw [smul_eq_mul, mul_one, d.dR, smul_smul] at r
    rwa [base_t]
  -- linear simplifications
  refine Eq.trans ?_ (e.trans ?_) <;> vgrade [der, J_basis]

/-- Mixed derivative detecting the radial action. -/
lemma north_d {v} (hv : un v ≼⟦g⟧ 1) :
    ud A.north here (ud d.input base (horizontal (std e₁))) ⋆ d.D ⋆ v =
      (2*δ^2) • (d.D ⋆ d.S d.N 0 ⋆ d.G ⋆ v) +
        ud (d.tilt A v) base (horizontal (std e₁)) := by
  have hs : Good g ⊤ (d.S d.N) base.fst 1 := base_t.symm ▸ d.goodS le_rfl
  have e := ud_match d.c.small_p (h.north v) .nrefl (horizontal (std e₁))
    (by unfold rad uarea; udpair [d.good_input, h.valid.north_good, hs, h.tilt hv])
  have zero : ud (d.S d.N) base.fst (horizontal (std e₁)).fst = 0 := by
    vgrade [] unfolding [ud, horizontal, atZero]
  have area := uarea_basis
  unfold uarea at area
  refine Eq.trans ?_ (e.trans ?_)
  · vgrade []
  · rw [zero, base_t]
    vgrade [base_x, J_basis, area] unfolding [horizontal, atZero]

end Repeat

/-! ## The posts and the amplification estimates -/

def targetE (A : Leg ℝ) := A.east here * d.C
def targetN (A : Leg ℝ) := A.north here * d.D

namespace Repeat

variable {d} {A : Leg ℝ} (h : d.Repeat A)
include h

lemma closeE :
    un (d.targetE A - d.C * d.R d.N 0) ≺⟦g⟧ 1 := by
  apply uop_small
  intro v hv
  have e := h.east v _ .nrefl
  rw [base_t] at e
  weigh d [e, (h.drift hv).val] [targetE]

lemma closeN :
    un (d.targetN A - d.D * d.S d.N 0) ≺⟦g⟧ 1 := by
  apply uop_small
  intro v hv
  have e := h.north v _ .nrefl
  rw [base_t] at e
  weigh d [e, (h.tilt hv).val, d.bdS d.N 0, hv, d.base_bound] [targetN, rad, uarea]

omit h in
private lemma read_scale {f : Ul Stage → Ul End} {w x : Ul Stage} {k : Ul ℝ}
    {v b : Ul Pair}
    (e : ud f here (ud d.input base w) ⋆ v = b)
    (s : ud d.input base w = k • x) (hk : k ≠ 0) :
    ud f here x ⋆ v = k⁻¹ • b := by
  rw [s, ud_smul_input] at e
  rw [← e]
  -- hyper linearity
  generalize ud f _ _ = M
  transfer [hk]
  intro hk
  rw [smul_apply, inv_smul_smul₀ hk]

lemma pos :
    un (ud A.center here spin - (α * δ⁻¹) • (d.targetE A ⋆ std e₂)) ≺⟦g⟧ δ⁻¹ := by
  have hs : un spin ≼⟦g⟧ 1 := by vgrade [] unfolding [spin]
  weigh d [h.move, d.leading_spin, h.goodP.ud_le le_top spin, hs, h.closeE]

lemma slope :
    un (ud A.east here spin ⋆ d.C ⋆ std e₁ -
      (α * δ⁻¹^4) • (d.targetE A ⋆ std e₂)) ≺⟦g⟧ δ⁻¹^4 := by
  have hb := (h.drift (v := std e₁) (by vgrade [])).ud_le le_top spin
  weigh d [read_scale (h.east_d spin) d.spin_in (by weigh d []), h.closeE, hb] [spin]

lemma curve (v) (hv : un v ≼⟦g⟧ 1) :
    un (ud A.east here (horizontal v) ⋆ d.C ⋆ std e₁) ≼⟦g⟧ δ⁻¹ := by
  let w := horizontal (uadj d.C ⋆ v)
  have hw : un w ≼⟦g⟧ 1 ∧ w.fst = 0 := by weigh d [hv] [w, horizontal, atZero]
  have s : ud d.input base w = ρ • horizontal v := by
    unfold w; rw [d.east_in, uapply_adj_apply d.detC]
  have hb := (h.drift (v := std e₁) (by vgrade [])).ud_le le_top w
  weigh d [read_scale (h.east_d w) s (by weigh d []), hw, hb]

lemma twist :
    un (ud A.north here (horizontal (d.C ⋆ std e₁)) * d.D -
      δ⁻¹ • (d.targetN A * ((2 : Ul ℝ) • d.G))) ≺⟦g⟧ δ⁻¹ := by
  apply uop_small
  intro v hv
  have e := read_scale (h.north_d hv) (d.east_in _ _) (by weigh d [])
  have hb := (h.tilt hv).ud_le le_top (horizontal (std e₁))
  weigh d [e, hb, h.closeN, hv] [horizontal, atZero]

lemma center_close : A.center here ≈⟦g⟧ d.star := by
  have hp := h.planar .nrefl
  change un (A.center here - d.leading base) ≼⟦g⟧ _ at hp
  weigh d [hp, d.base_bound, d.bdR d.N base.fst] [leading, shift]

end Repeat

/-- A frame exposing the normal effect on-diagonal. -/
lemma shear :
    ∃ F : End, F.det = 1 ∧ (((F * ((2 : ℝ) • d.e.gen 1) * adj F) e₁).1 ≠ 0) := by
  let t := (1 - d.e.a 1) / d.e.b 1
  have ht : d.e.b 1 * t = 1 - d.e.a 1 := mul_div_cancel₀ _ d.fine.twist
  let F := cols (e₁, (t, 1))
  have hF : F.det = 1 := by
    simp only [F, det_cols, area_apply, e₁, mul_zero, sub_zero, mul_one]
  have h₁ : F e₁ = e₁ := cols_e₁ _
  have h₂ : F e₂ = (t, 1) := cols_e₂ _
  refine ⟨F, hF, ?_⟩
  rw [← h₁, ← mul_apply_pair, mul_assoc, adj_mul_cancel hF, mul_one, mul_apply_pair]
  simp only [Ellipse.gen, add_apply, smul_apply, one_apply_eq_self, mul_basis, map_add, map_smul, h₁, h₂]
  change 2 * (d.e.a 1 * 1 + d.e.b 1 * t) ≠ 0
  rw [ht, mul_one, add_sub_cancel, mul_one]
  exact two_ne_zero

lemma ball {x} (hx : x ≈⟦g⟧ d.star) :
    un x ≼⟦⊥⟧ 1 ∧ un x ≤ std d.T.r := by
  have h := lift_near hx ((isOpen_lt continuous_norm continuous_const).mem_nhds d.inside)
  refine ⟨(hx.mono bot_le).nbound (by vgrade [] unfolding [star]), ?_⟩
  transfer [h]; exact le_of_lt

lemma resonance : Resonance d.T d.c := by
  obtain ⟨A, h⟩ := d.collapse
  let x := d.star + ρ • (d.C ⋆ std e₁)
  have hx : x ≈⟦g⟧ d.star := by weigh d [] [x]
  have plan : (d.input base).snd.fst.snd = 0 := by
    vgrade [] unfolding [input, start, base, atZero]

  -- Posts use actual values; the frames are unimodular and bounded
  -- even at the big-O gauge.
  let p : Post := ⟨x, d.C, d.D, (d.ball hx).1, d.detC, d.detD,
    by vgrade [] unfolding [C], by vgrade [] unfolding [D]⟩
  let q : Post := ⟨A.center here, d.targetE A, d.targetN A, (d.ball h.center_close).1,
    by rw [targetE, udet_mul, h.valid.det_east d.c.small_p plan, d.detC, one_mul],
    by rw [targetN, udet_mul, h.valid.det_north d.c.small_p plan, d.detD, one_mul],
    by vgrade [h.closeE.mono bot_le, d.sc_bounds d.N 0] unfolding [C],
    by vgrade [h.closeN.mono bot_le, d.sc_bounds d.N 0] unfolding [D]⟩
  have ez : p.z = here := by
    change atZero 1 x = _
    vgrade [] unfolding [input, start, base, atZero, u, x]

  refine ⟨p, q, A, δ⁻¹, _, _, _, ?_, ?_, (d.ball hx).2, (d.ball h.center_close).2,
    by weigh d [], d.fine.spin, d.fine.spin, d.shear⟩
  · constructor <;> rw [ez]
    · exact h.valid
    · exact h.wet
    · exact h.trans
    all_goals exact .nrefl
  · constructor <;> rw [ez]
    · exact h.pos
    · exact h.slope
    · exact h.curve
    · rw [show std ((2 : ℝ) • d.e.gen 1) = (2 : Ul ℝ) • d.G from by transfer; rfl]
      exact h.twist

public theorem resonate {T : Setup} (hT : T.Good) (h : Twisted T) (c : Clock) :
    Resonance T c := by
  obtain ⟨d, rfl, rfl⟩ := Drum.setup hT h c
  exact d.resonance

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance.Drum

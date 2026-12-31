module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Selection.Dynasty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rattle.Rattle

/-!
# Emission frequency selector

ADS demit, F.F2, F.F5. Use the station rational grids for all the
time-mesh and high-oscillator extensions of our words. In structural
cases, use the word moments from the hierarchical pitch construction.

We also work on the narrow band with the bias probe, away from the
full arithmetic conditions. We construct a regular tuning law.

Then, curve sampling to match the coarse time congruence
while preserving the exact axial charge. This concludes the arithmetic
part of Glider, providing Glider.Choice.

Pairs move in opposite axial directions, and receive independent integer
increments in the winding. Arrange these increments so the first member
moves transversely, the second to leading order not at all. Then at all
Taylor degrees ≥ 2 (insensitive to the possibly very expensive affine
parts) one sees to leading order the curvature term from the first member
alone. All these coefficients are units of price zero, as needed for
arithmetic tuning by Weyl differencing (Rattle).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Selection

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped DPrice XPay ZoomCalc.ZMove

/-! ## Broad resonance gaps and tuning law -/

section
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open scoped ZoomCalc.ZMove.Side
open J

variable {k : Kiosk}
local notation "ω" => k.c.ω
local notation "bill" => k.c.y.pos

private def Sign (x : K) : Prop := x = 1 ∨ x = -1

section
omit [Request] [Design] [Forecast]

private lemma Sign.cost {x} (h : Sign x) : ExactPrice 0 x := by
  rcases h with rfl | rfl <;> dprice []

private lemma Sign.int {x} (h : Sign x) : IntK x := by
  rcases h with rfl | rfl
  · exact .one
  · exact .neg .one

private lemma sign_pin (l) : Sign (pinSpin l) := by
  rw [pinSpin]
  split
  · exact .inl rfl
  · exact .inr rfl

private lemma abs_pin {l : Label} (nz : l.q ≠ 0) : |l.q| / l.q = pinSpin l := by
  rcases nz.lt_or_gt with n | p
  · simp [pinSpin, not_lt_of_ge n.le, abs_of_neg n, nz]
  · simp [pinSpin, p, abs_of_pos p, nz]

end

variable {s : k.Stop} {l : Label} {S m : K}

local notation "D" => k.c.y.time.inherited

variable (k) in
def excess (s : k.Stop) (l : Label) (S m : K) : K :=
  l.ell + S * chime k s + (k.base s).c * l.b ^ 2 / l.q - (k.slope s).τ * (D * m)

private lemma split {v : Voice} (hq : l.q ≠ 0) :
    (k.base s).Λ (l.note v) - excess k s l S m =
      (k.slope s).τ * (D * m) + (k.base s).Ω * (v.spin - S) +
      ((v.key - l.ell) + (pinSpin l * (2 * v.level + 1) - S) * (k.base s).Φ / 2) := by
  change v.key - (-((k.base s).c * l.b ^ 2 / l.q + v.spin * (k.base s).Ω +
    |l.q| / l.q * (k.base s).Φ * (v.level + 1 / 2))) - _ = _
  rw [abs_pin hq, excess, chime]; ring

variable (k) in
private structure Bound (n x : K) : Prop where
  short : Price 0 n → Low (0.002 * ω) x
  full : Low (0.276 * ω) x
  high : ¬ Price (-(0.11 * ω)) n → Low (0.17 * ω) x

private lemma cheap {n x : K} (h : Low (0.002 * ω) x) : Bound k n x :=
  ⟨fun _ => h, h.mono (by xpay bill []), fun _ => h.mono (by xpay bill [])⟩

lemma excess_pin (hq : l.q ≠ 0) :
    excess k s l (pinSpin l) 0 = (k.base s).Λ (firstNote l) := by
  have e := split (s := s) (m := 0) (v := firstVoice l) (S := pinSpin l) hq
  symm
  simpa [firstNote, firstVoice, Voice.key, Voice.level, Voice.spin, sub_eq_zero] using e

private lemma gaps (h : Court k) (hq : l.q ≠ 0)
    (Si : IntK S) (Sp : Price 0 S) (mi : IntK m) (mp : Price (-(ω * 1e-9)) m)
    {v : Voice} (hv : v.Valid l) (wide : Price (-(0.201 * ω)) v.level)
    (ne : ¬ (m = 0 ∧ S = pinSpin l ∧ v = firstVoice l)) :
    Bound k v.level ((k.base s).Λ (l.note v) - excess k s l S m) := by
  let r := pinSpin l * (2 * v.level + 1) - S
  have σ : Sign v.spin := hv.spin
  have p := sign_pin l
  have two : IntK 2 := by simpa using IntK.natCast 2
  have ri : IntK r := .sub (.mul p.int (.add (.mul two hv.int) .one)) Si
  have ji : IntK (v.key - l.ell) := hv.twist
  have wide_r : Price (-(0.201 * ω)) r := by unfold r; dprice bill [wide, p.cost, Sp]
  obtain ⟨g, gg, dp, dl⟩ := (h.seat s).grid
  obtain ⟨_, t⟩ := h.time
  rw [split hq]
  have nz := t.inherited_pos.ne'
  change Price _ (g.dx (k.base s).Φ) at dp
  change Low _ (g.dx (k.base s).Φ) at dl
  have small : High (2.001 * (ω * 0.0005)) (r * g.dx (k.base s).Φ) := by
    dprice bill [wide_r, dp]
  by_cases fast : D * m ≠ 0 ∨ v.spin - S ≠ 0
  · refine cheap ((gg.fast_harmonic (inv_ne_zero nz) t.inherited_int ?_ ?_
      (t.inherited_int.mul (σ.int.sub Si)) ji ri fast ?_ ?_ small).mono (by xpay bill []))
    · dprice bill [t.inherited_low]
    · rwa [inv_mul_cancel_left₀ nz]
    · dprice bill [mp, t.inherited_price]
    · dprice bill [Sp, σ.cost]
  push Not at fast
  rw [fast.1, fast.2, mul_zero, mul_zero, zero_add, zero_add]
  have sd := small.mono (by xpay bill [] : ω * 0.0005 ≤ _)
  rcases gg.homogeneous ji ri sd with low | ⟨eq, _⟩
  · exact cheap (low.mono (by xpay bill []))
  have vv : S = v.spin := (sub_eq_zero.mp fast.2).symm
  have rn : r ≠ 0 := by
    intro rz
    rw [rz] at eq
    have key : v.key = l.ell := by simpa [sub_eq_zero] using eq
    unfold r at rz
    rw [sub_eq_zero, vv] at rz
    have level : v.level = 0 := by
      rcases p with P | P <;> rcases σ with T | T <;>
        rw [P, T] at rz <;> linarith only [rz, hv.nonneg]
    rw [level, mul_zero, zero_add, mul_one] at rz
    exact ne ⟨(mul_eq_zero.mp fast.1).resolve_left nz, vv.trans rz.symm,
      Prod.ext rz.symm (Prod.ext level key)⟩
  by_cases near : Price 0 r
  · exact cheap ((gg.small_homogeneous ji ri rn (near.high (by xpay bill [])) sd).mono
      (by xpay bill []))
  have lo : Low 0 r := fun v => near v.price
  change Bound _ _ (_ + r * _ / _)
  rw [eq]
  refine ⟨fun z => (near ?_).elim, ?_, fun z => ?_⟩
  · unfold r; dprice bill [z, p.cost, Sp]
  · dprice bill [lo, dl]
  · have l0 : Low (-(0.11 * ω)) v.level := fun t => z t.price
    have l1 : Low (-(0.11 * ω)) r := by unfold r; dprice bill [Sp, p.cost, l0]
    dprice bill [dl, l1]

lemma ground (h : Court k) (q : ExactPrice 0 l.q) (bp : Price 0 l.b)
    (p : Price (0.01 * ω) ((k.base s).Λ (firstNote l))) :
    Emission.Ground ω (k.base s) (firstNote l) := by
  have σ := sign_pin l
  refine ⟨⟨σ, .zero, le_rfl⟩, rfl, q, bp, p, fun v hv ne z => ?_⟩
  have low := (gaps (s := s) h q.ne_zero σ.int σ.cost.price .zero .zero hv
    (z.mono (by xpay bill [])) (fun e => ne e.2.2)).short z
  rw [excess_pin q.ne_zero] at low
  change Low _ ((k.base s).Λ (l.note v))
  simpa using low.add (p.high (by xpay bill []))

lemma pos_pin (q : 0 < l.q) :
    (k.base s).Λ (firstNote l) = returnFee k s l := by
  rw [← excess_pin q.ne', excess, pinSpin, ite_eq_left q, returnFee]; ring

lemma trial (h : Court k) (q : Lum l.q) (bp : Price 0 l.b)
    (ep : Price 0 l.ell) (p : Price (0.01 * ω) (returnFee k s l)) :
    Trial k s l :=
  ⟨q.pos, q.bright, ep, ground h q.exact bp (by rwa [pos_pin q.pos])⟩

private lemma clear (h : Court k) (hq : l.q ≠ 0)
    (Si : IntK S) (Sp : Price 0 S) (mi : IntK m) (mp : Price (-(ω * 1e-9)) m)
    (p : Price (ω * 0.76) (excess k s l S m))
    {v : Voice} (hv : v.Valid l) (wide : Price (-(0.201 * ω)) v.level)
    (ne : ¬ (m = 0 ∧ S = pinSpin l ∧ v = firstVoice l)) :
    Emission.Clear ω (k.base s) (l.note v) := by
  have g := gaps (s := s) h hq Si Sp mi mp hv wide ne
  exact ⟨by simpa using g.full.add (p.high (by xpay bill [])), fun z =>
    by simpa using (g.high z).add (p.high (by xpay bill []))⟩

lemma touched (h : Court k) (q : ExactPrice 0 l.q) (bp : Price 0 l.b)
    (p : Price (ω * 0.76) ((k.base s).Λ (firstNote l))) :
    Touched k s l := by
  have σ := sign_pin l
  refine ⟨ground h q bp (p.mono (by xpay bill [])), ?_⟩
  rw [← excess_pin q.ne_zero] at p
  exact fun hv ne wide => clear h q.ne_zero σ.int σ.cost.price .zero .zero p
    hv wide (fun e => ne e.2.2)

/-! ## Word gaps -/

variable {C : k.Stop → K} {f : Folio k}

namespace Aligned

abbrev bend (f : Folio k) (s : k.Stop) (w : Word (Seat k)) (m d : K) :=
  shift (k.slope s) (chord f s w) (D * m + d)

variable {w : Word (Seat k)} {d : K}

lemma bend_q : (bend f s w m d).q = (chord f s w).q := by
  simp [bend, shift, J.Frame.lab, Label.q]

lemma bend_ell :
    (bend f s w m d).ell = (chord f s w).ell + (k.slope s).τ * (D * m + d) := by
  simp [bend, shift, J.Frame.lab, Label.ell]

variable (h : Aligned C f)
include h

lemma bend_b (s w) (mp : Price (-(ω * 1e-9)) m) (dp : Price ω d) :
    Price (ω * 0.49) ((bend f s w m d).b - (chord f s w).b) := by
  obtain ⟨_, t⟩ := h.time
  simp [bend, shift, J.Frame.lab, Label.b]
  change Price _ (k.c.penScale * _)
  dprice bill [t.inherited_price, mp, dp, (h.seat s).drift.ct_price]

lemma bend_pitch (s w) (mp : Price (-(ω * 1e-9)) m) (dp : Price ω d) :
    Price (ω * 0.38) (bend f s w m d).b := by
  dprice bill [h.chord_pitch s w, h.bend_b s w mp dp]

lemma flat_cost (s) (b : Spoken w) :
    Price (ω * 0.76)
      (modal f s w + (k.base s).c * (chord f s w).b ^ 2 / (chord f s w).q) := by
  dprice bill [bright_exact (h.chord_bright s b), h.chord_pitch s w, h.c_exact s, h.clean s w]

lemma excess_err (s) (b : Spoken w) (mp : Price (-(ω * 1e-9)) m) (dp : Price ω d) :
    Price (ω * 0.8)
      (excess k s (bend f s w m d) (spin w) m -
        (modal f s w + (k.base s).c * (chord f s w).b ^ 2 / (chord f s w).q)) := by
  have a : Price (ω * 0.8) ((k.slope s).τ * d) := by
    dprice bill [(h.seat s).drift.τ_price, dp]
  have p : Price (ω * 0.8) ((k.base s).c *
      ((bend f s w m d).b ^ 2 - (chord f s w).b ^ 2) / (chord f s w).q) := by
    dprice bill [bright_exact (h.chord_bright s b), h.c_exact s,
      h.chord_pitch s w, h.bend_b s w mp dp]
  rw [excess, bend_ell, bend_q, modal]
  convert a.add p using 1
  ring

lemma pin_spin (r : OnePin k (w.push (s, ·))) :
    (spin w : K) = pinSpin (chord f s w) := by
  obtain ⟨⟨t, i⟩, r⟩ := r
  have e : (w.push (s, ·)).push Prod.snd = w := by
    rw [← Word.push_comp]; exact Word.push_id _
  have p := (h.above (s, i)).pos
  rw [pinSpin, chord_q, spin]
  rcases r with r | r <;> rw [r, Word.push_single] at e <;> rw [← e]
  · simp [p]
  · simp [not_lt_of_ge p.le]

lemma ringable (s) (b : Spoken w) :
    Ringable k s (w.push (s, ·)) (chord f s w) := by
  refine ⟨h.chord_bright s b, h.chord_key s w, h.chord_pitch s w, fun {m d} mi mp dp =>
    ⟨h.bend_pitch s w mp dp, ?_⟩⟩
  let x := bend f s w m d
  have q : ExactPrice 0 x.q :=
    bend_q.symm ▸ bright_exact (h.chord_bright s b)
  have e := h.excess_err s b mp dp
  have p : Price (ω * 0.76) (excess k s x (spin w) m) := by
    dsimp only [x]; dprice bill [e, h.flat_cost s b]
  by_cases same : m = 0 ∧ (spin w : K) = pinSpin x
  · have g : excess k s x (spin w) m = (k.base s).Λ (firstNote x) := by
      rw [same.2, same.1, excess_pin q.ne_zero]
    have t : Touched k s x := touched h.toCourt q
      ((h.bend_pitch s w mp dp).mono (by xpay bill [])) (g ▸ p)
    refine ⟨fun _ => t, fun n => .inr ⟨t, fun hi => n ⟨?_, same.1⟩⟩⟩
    change High _ ((k.base s).Λ (firstNote x)) at hi
    rw [← g] at hi
    dsimp only [x] at hi
    obtain ⟨i, l⟩ := h.line (s := s) b (by dprice bill [e, hi])
    have a : (spin w : K) = 1 ∨ (spin w : K) = -1 := same.2.symm ▸ sign_pin x
    refine ⟨(s, i), ?_⟩
    obtain a | a := (show spin w = 1 ∨ spin w = -1 by exact_mod_cast a)
    · left; rw [l, Word.push_single, a]
    · right; rw [l, Word.push_single, a]
  · constructor
    · rintro ⟨pin, r⟩
      refine (same ⟨r, (h.pin_spin pin).trans ?_⟩).elim
      simp only [pinSpin, x, bend_q]
    · exact fun _ => .inl fun _ v wide => clear h.toCourt q.ne_zero
        (.intCast _) (.intCast _) mi mp p v wide (fun g => same ⟨g.1, g.2.1⟩)

lemma words {v} (i : LocalWord k s v) (z : v.len ≤ cap k.c) (n : v ≠ 0) :
    Ringable k s v (v.dot f.lab) := by
  obtain ⟨w, rfl, e⟩ := localize i
  rw [Word.push_dot]
  exact h.ringable s ⟨e ▸ z, by rintro rfl; exact n (Word.push_zero _)⟩

lemma primary (i) : Trial k i.1 (f.lab i) :=
  trial h.toCourt (h.above _) ((h.pitch i).mono (by xpay bill [])) (h.key i)
    ((h.tuned i).mono (by xpay bill []))

end Aligned

/-! ## Tuning law -/

variable (k)
abbrev GaugeFunc := k.Stop → Label → K

def hook (s : k.Stop) := k.c.penScale * (k.slope s).ct / (k.slope s).τ

/-- At key x with pitch intercept b. -/
def draw (s : k.Stop) (q b x : K) : Label :=
  ((b + hook k s * x, q), x)

def firstGuess (s : k.Stop) (q b : K) :=
  -(chime k s + (k.base s).c * b ^ 2 / q)

def zone (s : k.Stop) (q b : K) : Set K :=
  disc (0.01 * ω) (firstGuess k s q b)

variable {k}

def resetKey (P : GaugeFunc k) (s : k.Stop) (q b x : K) :=
  x - P s (draw k s q b x) / (2 * q)

def tune (P : GaugeFunc k) (s : k.Stop) (q b : K) :=
  fixedZ (resetKey P s q b) (zone k s q b)

structure Desk (P : GaugeFunc k) : Prop extends Court k, Guard k P

namespace Desk
variable {P : GaugeFunc k} (h : Desk P)
include h

lemma hook_price (s) : Price (ω * 0.4999) (hook k s) := by
  have z := (h.seat s).drift
  rw [hook, div_eq_mul_inv]
  dprice bill [z.ct_price, z.τ_inv_price]

lemma c_exact (s) : ExactPrice 0 (k.base s).c := bright_exact (h.seat s).c

lemma chime_price (s) : Price 0 (chime k s) := by
  unfold chime
  dprice [(h.seat s).Ω.price, (h.seat s).Φ.price]

section
variable {q b x : K} (Q : Lum q) (B : Price 0 b)
include Q B

lemma guess (s) : Price 0 (firstGuess k s q b) := by
  unfold firstGuess
  dprice [h.chime_price s, h.c_exact s, Q.exact, B]

lemma price (z : x ∈ zone k s q b) : Price 0 x := by
  change High (0.01 * ω) (x - firstGuess k s q b) at z
  dprice bill [h.guess Q B s, z]

lemma difference (z : x ∈ zone k s q b) :
    Price (ω * 0.4999) (returnFee k s (draw k s q b x) - (x - firstGuess k s q b)) := by
  have r : Price (ω * 0.4999)
      ((k.base s).c * ((b + hook k s * x) ^ 2 - b ^ 2) / q) := by
    dprice bill [h.price Q B z, h.c_exact s, h.hook_price s, Q.exact, B,
      add_sub_cancel_left b (hook k s * x)]
  rw [returnFee, firstGuess]
  convert r using 1
  simp only [draw, Label.ell, Label.q, Label.b]
  ring

lemma tests (z : x ∈ zone k s q b) : Trial k s (draw k s q b x) := by
  refine trial h.toCourt Q ?_ (h.price Q B z) ?_
  · change Price _ (b + _)
    dprice bill [B, h.hook_price s, h.price Q B z]
  · dprice bill [h.difference Q B z, mem_disc.mp z]

lemma narrow (z : x ∈ zone k s q b) :
    Price (ω * 0.47) (resetKey P s q b x - firstGuess k s q b) := by
  let l := draw k s q b x
  have t := h.tests Q B z
  have p := (h.estimate t).1
  rw [pos_pin t.positive] at p
  change Price _ (P s l - 2 * q * returnFee k s l) at p
  have p' : Price (ω * 0.47) (P s l / (2 * q) - returnFee k s l) := by
    have e : P s l / (2 * q) - returnFee k s l =
        (P s l - 2 * q * returnFee k s l) / (2 * q) := by
      rw [sub_div, mul_div_cancel_left₀ _ (show 2 * q ≠ 0 by dprice [Q.exact])]
    rw [e]
    dprice bill [p, Q.exact]
  change Price _ (x - P s l / (2 * q) - _)
  rw [sub_right_comm]
  rw [← neg_sub, ← sub_add_sub_cancel (P s l / _) (returnFee k s l)]
  exact (p'.add ((h.difference Q B z).mono (by xpay bill []))).neg

end

variable [ArcTheory]

lemma arc_reset (s) {q b x : K → K} (Q : ∀ t ∈ delta, Lum (q t))
    (B : ∀ t ∈ delta, Price 0 (b t)) (z : ∀ t ∈ delta, x t ∈ zone k s (q t) (b t))
    (qa : Arc q) (ba : Arc b) (xa : Arc x) :
    Arc fun t => resetKey P s (q t) (b t) (x t) := by
  have ep (t) (ht : t ∈ delta) : ExactPrice 0 (2 * q t) := by dprice [(Q t ht).exact]
  refine xa.sub ((h.arc (fun t ht => h.tests (Q t ht) (B t ht) (z t ht)) ?_).div
    ((Arc.const 2).mul qa) (fun t ht => (ep t ht).price) (ep _ zero_mem_delta).low)
  unfold draw
  zmove [qa, ba, xa]

section
variable {q b x : K} (Q : Lum q) (B : Price 0 b)
include Q B

lemma basin (s) : BasinZ (resetKey P s q b) (zone k s q b) :=
  .of_hol (fun _ xa z => h.arc_reset s (fun _ _ => Q) (fun _ _ => B) (fun _ t => z t)
    (.const _) (.const _) xa) (fun _ z => h.narrow Q B z) (by xpay bill [])

lemma tune_gap (s) : Price (ω * 0.47) (tune P s q b - firstGuess k s q b) :=
  ((h.basin Q B s).price_fixed_iff mem_disc_self).mpr (h.narrow Q B mem_disc_self)

lemma tune_price (s) : Price 0 (tune P s q b) :=
  h.price Q B (h.basin Q B s).mem

/-- Tolerance of tuning in key. -/
lemma tolerance {p : ℝ} (hp : 0.01 * ω < p)
    (t : Price p (x - tune P s q b)) :
    x ∈ zone k s q b ∧ Price p (P s (draw k s q b x)) := by
  have z : x ∈ zone k s q b := by
    apply mem_disc.mpr
    rw [← sub_add_sub_cancel x (tune P s q b)]
    exact (t.high hp).add (mem_disc.mp (h.basin Q B s).mem)
  have d := ((h.basin Q B s).price_fixed_iff z).mp
    (show Price p (tune P s q b - x) by rw [← neg_sub]; exact t.neg)
  rw [resetKey, sub_right_comm, sub_self, zero_sub, price_neg_iff] at d
  have e : ExactPrice 0 (2 * q) := by dprice [Q.exact]
  exact ⟨z, by simpa [div_mul_cancel₀ _ e.ne_zero] using d.mul e.price⟩

end

lemma tune_arc (s) {q b : K → K} (Q : ∀ t ∈ delta, Lum (q t))
    (B : ∀ t ∈ delta, Price 0 (b t)) (qa : Arc q) (ba : Arc b) :
    Arc fun t => tune P s (q t) (b t) := by
  apply arc_fixedZ (fun t ht => h.basin (Q t ht) (B t ht) s)
  · refine ⟨_, ?_, fun _ _ => mem_disc_self⟩
    unfold firstGuess
    exact ((Arc.const _).add (((Arc.const _).mul (ba.pow 2)).div qa
      (fun t ht => (Q t ht).exact.price) (Q _ zero_mem_delta).exact.low)).neg
  · exact fun _ xa z => h.arc_reset s Q B z qa ba xa

lemma tune_lifts [GenericTheory] :
    LiftsOn (fun y : k.Stop × K × K => tune P y.1 y.2.1 y.2.2)
      {y | Lum y.2.1 ∧ Price 0 y.2.2} := by
  refine BasinZ.lifts_fixedZ (fun y hy => h.basin hy.1 hy.2 y.1) ?_ ?_
  · unfold firstGuess chime
    zmove [h.c, h.Φ, h.Ω] <;> try zside
    exact fun _ hy => hy.1.ne
  · unfold Function.uncurry resetKey draw hook
    zmove [h.lifts, h.ct, h.τ] <;> try zside
    · exact fun _ _ => (h.seat _).drift.τ_pos.ne'
    · exact fun _ hp => h.tests hp.1.1 hp.1.2 hp.2
    · exact fun _ hp => mul_ne_zero (by norm_num) hp.1.1.ne

end Desk

/-! ## Sampling and uniformization

Blocks can be handled independently at each station. We give the
pointwise sampling target, then uniformize over stations by compact
choice. This will leave the sampling theorem itself as an ordinary
existence problem, without lifting requirements.
-/

/-- Axial frequency and return integer. -/
abbrev Paddle := K × K

/-- One sample; final entry is tone. -/
abbrev Sample := Paddle × K

variable (k)

def unitQ (s : k.Stop) := k.c.penScale ^ 2 * (k.slope s).cu

def axis (s : k.Stop) (p : Paddle) := unitQ k s * p.1

def leanBy (s : k.Stop) (p : Paddle) := (k.slope s).dz * p.1 + p.2

def slant (s : k.Stop) (p : Paddle) :=
  k.c.penScale * (k.slope s).cz * p.1 - hook k s * leanBy k s p

def audibleKey (s : k.Stop) (y : Sample) :=
  (k.slope s).τ * y.2 + leanBy k s y.1

def label (s : k.Stop) (y : Sample) :=
  draw k s (axis k s y.1) (slant k s y.1) (audibleKey k s y)

abbrev bandB := (k.c.m.v 232.2 : ℝ)
abbrev accuracy := k.c.f * (2.1 * bandB k)

def OnMesh (p : Paddle) := IntK (p.1 / k.c.mz) ∧ IntK p.2

def Close (C : k.Stop → K) (i : k.Glider) (p : Paddle) :=
  Price (ω * 0.488) (axis k i.1 p - target k i) ∧
  Price (ω * 0.488) (slant k i.1 p - mon (ω * 0.38) * skew k C i)

variable {k}

def rootKey (P : GaugeFunc k) (s : k.Stop) (p : Paddle) :=
  tune P s (axis k s p) (slant k s p)

def Wins (P : GaugeFunc k) (C : k.Stop → K) (i : k.Glider) (y : Sample) :=
  Close k C i y.1 ∧ OnMesh k y.1 ∧ IntK (y.2 / k.c.y.time.fine) ∧
  Price (accuracy k) (audibleKey k i.1 y - rootKey P i.1 y.1)

def Hit (P : GaugeFunc k) (C : k.Stop → K) (s : k.Stop) (b : Fin 2)
    (y : Fin k.c.singers → Sample) :=
  (∀ i, Wins P C (s, b, i) (y i)) ∧
  ∑ i, (y i).1.1 = k.c.mz * k.circuit.qty (s, b) ∧
  IntK ((∑ i, (y i).2) / k.c.y.time.coarse)

/-- Joint kiosk inputs, including sign. -/
structure Counter (P : GaugeFunc k) (C : k.Stop → K) : Prop extends Plan k C, Desk P

variable {P : GaugeFunc k} {i : k.Glider} {p : Paddle} {y : Sample}

namespace Counter
variable (h : Counter P C)
include h

lemma hook_price (s) : Price (ω * 0.4999) (hook k s) := h.toDesk.hook_price s

lemma hook_low (s) : Low (ω * 0.5001) (hook k s) := by
  unfold hook
  have z := (h.seat s).drift
  dprice bill [z.ct_inv_price, z.ct_ne, z.τ_price, z.τ_pos.ne']

lemma unit_low (s) : Low (ω * 1.0001) (unitQ k s) := by
  unfold unitQ
  have z := (h.seat s).drift
  dprice bill [z.cu_inv_price, z.cu_ne]

lemma axial (z : Close k C i p) : Lum (axis k i.1 p) :=
  (h.toPlan.target_lum _).near (z.1.high (by xpay bill []))

lemma tilt (z : Close k C i p) : Price (ω * 0.38) (slant k i.1 p) := by
  dprice bill [z.2, h.toPlan.skew_price i]

lemma flat (z : Close k C i p) : Price 0 (slant k i.1 p) :=
  (h.tilt z).mono (by xpay bill [])

lemma cheap_freq (q : Price 0 (axis k s p)) : Price (ω * -1.01) p.1 := by
  unfold axis at q
  rw [← mul_div_cancel_left₀ p.1 (h.unit_low s).ne_zero]
  dprice bill [h.unit_low s, q]

lemma cheap_lean (q : Price 0 (axis k s p)) (b : Price 0 (slant k s p)) :
    Price (ω * -1.02) (leanBy k s p) := by
  unfold slant at b
  rw [← mul_div_cancel_left₀ (leanBy k s p) (h.hook_low s).ne_zero]
  dprice bill [h.cheap_freq q, h.hook_low s, (h.seat s).drift.cz_price, b]

lemma linked (s y) (m : OnMesh k y.1) :
    let l := (k.slope s).lab (y.2, y.1.1)
    (label k s y).1 = l.1 ∧ IntK ((label k s y).ell - l.ell) := by
  dsimp only [label, draw, axis, unitQ, audibleKey, J.Frame.lab, Label.ell]
  constructor
  · refine Prod.ext ?_ rfl
    change slant k s y.1 + hook k s * _ =
      k.c.penScale * ((k.slope s).ct * y.2 + (k.slope s).cz * y.1.1)
    unfold slant hook
    field_simp [(h.seat s).drift.τ_pos.ne']; ring
  · unfold leanBy
    convert m.2 using 1; ring

lemma label_lift : Lifts (Function.uncurry (label k)) := by
  unfold label draw axis unitQ slant hook audibleKey leanBy
  zmove [h.ct, h.cu, h.τ, h.dz, h.cz] <;> try zside
  exact fun _ _ => (h.seat _).drift.τ_pos.ne'

variable [ArcTheory]

section
variable (v : Wins P C i y)
include v

lemma tol :
    audibleKey k i.1 y ∈ zone k i.1 (axis k i.1 y.1) (slant k i.1 y.1) ∧
    Price (accuracy k) (P i.1 (label k i.1 y)) :=
  h.toDesk.tolerance (h.axial v.1) (h.flat v.1) (by xpay bill []) v.2.2.2

lemma key : Price 0 (audibleKey k i.1 y) :=
  h.toDesk.price (h.axial v.1) (h.flat v.1) (h.tol v).1

lemma pitch : Price (ω * 0.38) (label k i.1 y).b := by
  dsimp only [label, draw, Label.b]
  dprice bill [h.key v, h.tilt v.1, h.hook_price i.1]

lemma tip : Price (ω * 0.488)
    ((label k i.1 y).b - mon (ω * 0.38) * skew k C i) := by
  dsimp only [label, draw, Label.b]
  rw [add_sub_right_comm]
  dprice bill [v.1.2, h.hook_price i.1, h.key v]

lemma tuned : Price (ω * 0.85) (returnFee k i.1 (label k i.1 y)) := by
  have q : Lum (label k i.1 y).q := h.axial v.1
  have t : Trial k i.1 (label k i.1 y) :=
    h.toDesk.tests (h.axial v.1) (h.flat v.1) (h.tol v).1
  have e := (h.estimate t).2 (h.pitch v)
  rw [pos_pin q.pos] at e
  have nz := mul_ne_zero (show (2 : K) ≠ 0 by norm_num) q.ne
  rw [← mul_div_cancel_left₀ (returnFee ..) nz]
  dprice bill [e, (h.tol v).2, q.exact]

lemma cost : Price (-2 * ω) y := by
  have ax := (h.axial v.1).exact.price
  have f := h.cheap_freq ax
  have b := h.cheap_lean ax (h.flat v.1)
  have z := (h.seat i.1).drift
  refine .pair (.pair (f.mono (by xpay bill [])) ?_) ?_
  · unfold leanBy at b
    rw [← add_sub_cancel_left ((k.slope i.1).dz * y.1.1) y.1.2]
    dprice bill [b, f, z.dz_price]
  · have e := h.key v
    unfold audibleKey at e
    rw [← mul_div_cancel_left₀ y.2 z.τ_pos.ne']
    dprice bill [e, b, z.τ_inv_price, z.τ_pos.ne']

end
end Counter

/-! ### Those targets are closed -/

section
omit [Request] [Design] [Forecast]
variable {A R : Type} [Reps A R] {U : Set A}

omit [Zoom] in
private lemma detect_pair {a b : A → Prop} (ha : DetectOn U fun x => ¬a x)
    (hb : DetectOn U fun x => ¬b x) : DetectOn U fun x => ¬ (a x ∧ b x) :=
  (ha.or hb).congr fun _ _ => not_and_or.symm

private lemma detect_int {f : A → K} (hf : LiftsOn f U) :
    DetectOn U fun x => ¬ IntK (f x) := by
  simp only [← KC.wave_eq_one_iff]
  exact DetectOn.ne hf.wave (.const _)

end

namespace Counter
variable (h : Counter P C)
include h

lemma lift_axis : Lifts (Function.uncurry (axis k)) := by
  unfold axis unitQ
  zmove [h.cu]; zside

lemma lift_slant : Lifts (Function.uncurry (slant k)) := by
  unfold slant hook leanBy
  zmove [h.ct, h.cz, h.τ, h.dz] <;> try zside
  exact fun _ _ => (h.seat _).drift.τ_pos.ne'

lemma lift_key : Lifts (Function.uncurry (audibleKey k)) := by
  unfold audibleKey leanBy
  zmove [h.τ, h.dz]; zside

variable [ArcTheory] [GenericTheory]

private lemma detect_sample :
    DetectOn Set.univ (fun x : k.Glider × Sample => ¬ Wins P C x.1 x.2) := by
  unfold Wins
  refine (DetectOn.imp ?_ ?_).congr fun _ _ => not_and.symm
  · unfold Close
    apply detect_pair <;> apply DetectOn.not_price <;>
      zmove [h.lift_axis, h.lift_slant, h.toPlan.target_lift, h.toPlan.skew_lift] <;> zside
  · refine detect_pair (detect_pair (detect_int ?_) (detect_int ?_))
      (detect_pair (detect_int ?_) (DetectOn.not_price ?_ _))
    · zmove
    · zmove
    · zmove
    · unfold rootKey
      zmove [h.lift_key, h.toDesk.tune_lifts, h.lift_axis, h.lift_slant] <;> try zside
      exact fun _ z => ⟨h.axial z.2, h.flat z.2⟩

private lemma detect_block (U) :
    DetectOn U (fun x : (k.Stop × Fin 2) × _ => ¬ Hit P C x.1.1 x.1.2 x.2) := by
  unfold Hit
  apply detect_pair
  · simp only [not_forall]
    apply DetectOn.exists_countable
    intro i
    exact h.detect_sample.comp (U := U) (f := fun x => ((x.1.1, x.1.2, i), x.2 i)) (by zmove) (by zside)
  · exact detect_pair (DetectOn.ne (by zmove)
      (by zmove [h.ok.lift_qty]; zside)) (detect_int (by zmove))

lemma lift_hits (sample : ∀ s b, ∃ y, Hit P C s b y) :
    ∃ y : k.Glider → Sample, Lifts y ∧
      ∀ s b, Hit P C s b (fun i => y (s, b, i)) := by
  let r := mon (-3 * ω)
  let side := Set.Icc (-r) r
  have price {t} (z : Price (-2 * ω) t) : t ∈ side :=
    abs_le.mp ((z.high (by xpay bill [])).abs_lt_mon.le)
  have side_ok : CompactZ side := by
    obtain ⟨_, sd, cp⟩ := rep_Icc (-r) r
    refine ⟨_, sd _, fun z => ?_⟩
    obtain ⟨_, rx, m⟩ := cp _ z
    exact ⟨_, m, rx⟩
  let box : Set (Fin k.c.singers → Sample) :=
    {y | ∀ i, y i ∈ (side ×ˢ side) ×ˢ side}
  have cp : CompactZ box := CompactZ.pi (fun _ => (side_ok.prod side_ok).prod side_ok)
  have ok (p : k.Stop × Fin 2) : ∃ y ∈ box, Hit P C p.1 p.2 y := by
    obtain ⟨y, g⟩ := sample p.1 p.2
    refine ⟨y, fun i => ?_, g⟩
    have b := h.cost (g.1 i)
    exact ⟨⟨price b.fst.fst, price b.fst.snd⟩, price b.snd⟩
  obtain ⟨y, l, b⟩ := pick cp (h.detect_block _) ok
  refine ⟨fun i => y (i.1, i.2.1) i.2.2, ?_, fun s v => (b (s, v)).2⟩
  zmove [l]; zside

lemma folio (sample : ∀ s b, ∃ y, Hit P C s b y)
    {a : k.Stop → K × K} (test : ∀ s, k.emission.signTest s (a s) (C s)) :
    ∃ f : Folio k, f.Vivid ∧ f.Tuned P ∧ ∀ s, Captures k f.freq f.tone s (a s) := by
  obtain ⟨y, l, b⟩ := h.lift_hits sample
  let f : Folio k := {
    lab := fun i => label k i.1 (y i)
    freq := fun i => (y i).1.1
    tone := fun i => (y i).2 }
  have w (i) : Wins P C i (y i) := (b i.1 i.2.1).1 i.2.2
  have g : Aligned C f := ⟨h.toPlan, fun i => (w i).1.1, fun i => h.tip (w i),
    fun i => h.tuned (w i), fun i => h.linked _ _ (w i).2.1⟩
  refine ⟨f, ?_, fun i => (h.tol (w i)).2, fun s => g.captures s (test s)⟩
  refine ⟨?_, l.fst.fst, l.snd, fun i => (w i).2.1.1, fun i => (w i).2.2.1,
    fun s u => (b s u).2.1, fun s u => (b s u).2.2,
    fun i => (h.cost (w i)).snd, g.linked, g.primary, g.pitch, g.words⟩
  dsimp only [f]
  zmove [l, h.label_lift]
  zside

end Counter

/-! ## First and last rounding -/

section
omit [Request] [Design] [Forecast]
open Finset

variable {r : ℝ} {a : K}

lemma mesh_round (ha : a ≠ 0) (p : Price r a) (x : K) :
    ∃ m, IntK m ∧ Price r (a * m - x) := by
  obtain ⟨m, i, b, c⟩ := IntK.exists_floor (x / a)
  refine ⟨m, i, p.of_abs_le ?_⟩
  have : a * m - x = a * (m - x / a) := by rw [mul_sub, mul_div_cancel₀ _ ha]
  rw [this, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith only [b, c]))

lemma mesh_balance {I : Type} [Fintype I] [Nonempty I] (ha : a ≠ 0) (p : Price r a)
    (x : I → K) {b} (bi : IntK b) (err : Price r ((∑ i, x i) - a * b)) :
    ∃ m : I → K, ∑ i, m i = b ∧
      ∀ i, IntK (m i) ∧ Price r (a * m i - x i) := by
  classical
  choose m mi e using fun i => mesh_round ha p (x i)
  let i : I := Classical.ofNonempty
  let d := (∑ i, m i) - b
  have di : IntK d := (isum (fun _ _ => mi _)).sub bi
  have de : Price r (a * d) := by
    rw [show a * d = (∑ i, (a * m i - x i)) + ((∑ i, x i) - a * b) by
      rw [sum_sub_distrib, ← mul_sum]; unfold d; ring]
    exact (Price.sum (fun _ _ => e _)).add err
  refine ⟨fun j => m j - if i = j then d else 0, ?_, ?_⟩
  · simp [sum_sub_distrib, d]
  · intro j
    dsimp only
    split
    · rw [mul_sub, sub_right_comm]
      exact ⟨(mi j).sub di, (e j).sub de⟩
    · rw [sub_zero]; exact ⟨mi j, e j⟩

end

variable (k)

/-- Rattle displacement unit. -/
abbrev stepSize : K := mon (ω * 0.491)

/-- Time period multiplied by τ. -/
def period (s : k.Stop) := (k.slope s).τ * k.c.y.time.coarse

def sumFreq (s : k.Stop) (b : Fin 2) := k.c.mz * k.circuit.qty (s, b)

variable {k}

/-- Ideal tone multiplied by τ. -/
def ideal (P : GaugeFunc k) (s : k.Stop) (p : Paddle) :=
  rootKey P s p - leanBy k s p

def BaseBlock (C : k.Stop → K) (s : k.Stop) (b : Fin 2)
    (p : Fin k.c.singers → Paddle) : Prop :=
  ∑ i, (p i).1 = sumFreq k s b ∧
    ∀ i, OnMesh k (p i) ∧ Close k C (s, b, i) (p i)

lemma axis_mesh (s : k.Stop) (m j : K) :
    axis k s (k.c.mz * m, j) = notch k s * m := by
  rw [axis, unitQ, notch, mul_assoc (_ * (k.slope s).cu)]

namespace Counter
variable (h : Counter P C)
include h

lemma reset_slant (s : k.Stop) (x t : K) :
    ∃ j, IntK j ∧ Price (ω * 0.4999) (slant k s (x, j) - t) := by
  obtain ⟨j, i, e⟩ := mesh_round (h.hook_low s).ne_zero (h.hook_price s) (slant k s (x, 0) - t)
  refine ⟨j, i, ?_⟩
  convert e.neg using 1
  dsimp only [slant, leanBy]; ring

lemma start (s b) : ∃ p, BaseBlock C s b p := by
  obtain ⟨m, ms, g⟩ := mesh_balance (h.toPlan.notch_pos s).ne' (h.toPlan.notch_price s)
    (fun i => target k (s, b, i)) (h.ok.charges (s, b))
    (by rw [block_sum, block, sub_self]; exact .zero)
  choose j ji err using fun i =>
    h.reset_slant s (k.c.mz * m i) (mon (ω * 0.38) * skew k C (s, b, i))
  refine ⟨fun i => (k.c.mz * m i, j i), ?_, ?_⟩
  · simp only [← Finset.mul_sum, ms, sumFreq]
  · intro i
    refine ⟨⟨?_, ji i⟩, ?_, (err i).mono (by xpay bill [])⟩
    · simpa [mul_div_cancel_left₀ _ h.mz.ne'] using (g i).1
    · dsimp only
      rw [axis_mesh]; exact (g i).2.mono (by xpay bill [])

lemma finish {b p} (v : BaseBlock C s b p) {l : K} (li : IntK l)
    (e : Price (accuracy k) ((∑ i, ideal P s (p i)) - period k s * l)) :
    ∃ y, Hit P C s b y := by
  obtain ⟨_, t⟩ := h.time
  have d := (h.seat s).drift
  let m := k.c.y.time.coarse / k.c.y.time.fine
  have eq : k.c.y.time.fine * m = k.c.y.time.coarse :=
    mul_div_cancel₀ _ t.fine_pos.ne'
  have err : Price (accuracy k)
      ((∑ i, ideal P s (p i)) - ((k.slope s).τ * k.c.y.time.fine) * (m * l)) := by
    rw [← mul_assoc, mul_assoc _ _ m, eq]
    exact e
  have cost : Price (accuracy k) ((k.slope s).τ * k.c.y.time.fine) := by
    dprice bill [d.τ_price, t.fine_exact]
  obtain ⟨n, ns, g⟩ := mesh_balance (mul_ne_zero d.τ_pos.ne' t.fine_pos.ne') cost _
    (t.fine_div.mul li) err
  refine ⟨fun i => (p i, k.c.y.time.fine * n i), ?_, v.1, ?_⟩
  · intro i
    refine ⟨(v.2 i).2, (v.2 i).1, ?_, ?_⟩
    · simpa [mul_div_cancel_left₀ _ t.fine_pos.ne'] using (g i).1
    · convert (g i).2 using 1
      dsimp only [audibleKey, ideal]
      ring
  · dsimp only
    rwa [← Finset.mul_sum, ns, ← mul_assoc, eq, mul_div_cancel_left₀ _ t.coarse_pos.ne']

end Counter

end
/-! ## Curve sampling -/

section
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J

variable {k : Kiosk}
local notation "ω" => k.c.ω
local notation "bill" => k.c.y.pos

/-! ## Model curve -/

section
omit [Request] [Design] [Forecast]
variable [ArcTheory] {f : K → K} {q a b c : K} {w : ℝ}

private lemma push (hf : Arc f) (n) :
    coeffZ (fun t => t * f t) (n + 1) = coeffZ f n := by
  rw [← (Arc.id.mul hf).coeffZ_shift]
  congr 2
  funext t
  unfold shiftZ
  by_cases ht : t = 0
  · rw [ht, slopeZ_zero, (Arc.id.atZ zero_mem_delta).difZ_mul (hf.atZ zero_mem_delta)]
    simp [difZ_id]
  · rw [slopeZ_of_ne _ _ _ ht]
    simp [ht]

def bend (c q t : K) := t * (t * (c / (q + t)))

lemma curvature (hf : Arc f) (hq : ExactPrice 0 q) (hc : ExactPrice 0 c)
    (hw : 0 < w)
    (hp : ∀ t ∈ delta, Price w (f t + (a + t * b) + bend c q t))
    {n} (hn : 2 ≤ n) : ExactPrice 0 (coeffZ f n) := by
  let g (t : K) := c / (q + t)
  have ex {t} (ht : t ∈ delta) := hq.add ht
  have ga : Arc g := (Arc.const c).div ((Arc.const q).add Arc.id)
    (fun _ ht => (ex ht).price) (ex zero_mem_delta).low
  have err (i) : Price w (q * coeffZ g (i + 1) + coeffZ g i) := by
    let qa := (Arc.const q).mul ga
    let ta := Arc.id.mul ga
    have h := ((qa.add ta).sub (.const c)).price_coeffZ (p := w) ?_ (i + 1)
    · have qc : coeffZ (fun t => q * g t) (i + 1) = q * coeffZ g (i + 1) :=
        ga.coeffZ_const_smul _ _
      rwa [(qa.add ta).coeffZ_sub (.const c), qa.coeffZ_add ta, push ga, qc,
        coeffZ_const_succ, sub_zero] at h
    · intro t ht
      rw [← add_mul]
      unfold g
      rw [mul_div_cancel₀ _ (ex ht).ne_zero, sub_self]
      exact .zero
  have unit (i) : ExactPrice 0 (coeffZ g i) := by
    induction i with
    | zero =>
      rw [coeffZ_zero]
      unfold g; dprice [hc, ex zero_mem_delta]
    | succ i ih =>
      have e := ih.neg.add ((err i).high hw)
      rw [add_comm _ (_ + _), add_neg_cancel_right] at e
      rw [← mul_div_cancel_left₀ (coeffZ g (i + 1)) hq.ne_zero]
      dprice [e, hq]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let tb := Arc.id.mul (.const b)
  let aff := (Arc.const a).add tb
  let bent := Arc.id.mul (Arc.id.mul ga)
  have p := ((hf.add aff).add bent).price_coeffZ hp (n + 1 + 1)
  rw [(hf.add aff).coeffZ_add bent, hf.coeffZ_add aff, (Arc.const a).coeffZ_add tb,
    push (Arc.id.mul ga), push ga, push (.const b), coeffZ_const_succ, coeffZ_const_succ,
    add_zero, add_zero] at p
  have e := (unit n).neg.add (p.high hw)
  rwa [add_comm _ (_ + _), add_neg_cancel_right] at e

end

/-! ## Rattle conversion -/

variable (k)
abbrev pairs := k.c.singers / 2
abbrev depth := k.c.m.v 232.45

lemma deep : 10000 ≤ depth k := by
  have : (10000 : ℝ) ≤ (depth k : ℝ) := by xpay bill []
  exact_mod_cast this

lemma many : 2 ^ (1000 * depth k) ≤ pairs k := by
  let m := k.c.m.v 232.46
  have r : (1000 : ℝ) * (depth k : ℝ) + 1 ≤ (k.c.m.v 232.46 : ℝ) := by xpay bill []
  have n : 1000 * depth k + 1 ≤ m := by exact_mod_cast r
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [← pow_succ]
  calc
    _ ≤ 2 ^ m := by gcongr
    _ ≤ Slot.step m := ((Slot.step_spec m).tower 1 (by decide)).le
    _ ≤ _ := k.c.m.step (p := 232.46) (q := 232.5) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

def StepOK (t : K) := Price (ω * 0.489) t ∧ ∃ m, IntK m ∧ t = m * stepSize k

structure PathOK (f : K → K) : Prop where
  arc : Arc f
  bound (t) : t ∈ delta → Price (ω * -2) (f t)
  unit (n) : 2 ≤ n → ExactPrice 0 (coeffZ f n)

variable {k} {f : K → K} {t : K}

lemma PathOK.window (h : PathOK k f) :
    Rattle.Window (depth k) 2 ω (coeffZ f) := by
  have hw : 0 < ω := by xpay bill []
  constructor <;> intro r lo _
  · exact (h.unit r lo).price.mono (by rw [neg_mul, neg_div, neg_nonpos]; positivity)
  · exact (h.unit r lo).low.mono (by positivity)
  · dprice bill [h.unit r lo, h.unit (r + 1) (Nat.le.step lo)]

open Finset in
lemma PathOK.error [ArcTheory] (h : PathOK k f) (g : StepOK k t) :
    Price (accuracy k) (f t - f 0 - Rattle.value (depth k) (coeffZ f) t) := by
  let d := Rattle.degree (depth k)
  have e := h.arc.price_sub_sum_range h.bound (by xpay bill []) g.1 (d + 1)
  have split : range (d + 1) = insert 0 (Icc 1 d) := by ext; simp; omega
  rw [split, sum_insert (by simp), coeffZ_zero, pow_zero, one_smul] at e
  rw [sub_sub]
  unfold Rattle.value
  simp_rw [mul_comm (coeffZ f _)]
  exact e.mono (by unfold d Rattle.degree; push_cast; xpay bill [])

lemma stepOK {m} (h : Rattle.Admissible ω 0.491 0.489 m) :
    StepOK k (stepSize k * m) := by
  have e : Price (ω * (0.489 - 0.491)) m :=
    (Price.mon _).of_abs_le (h.2.trans (le_abs_self _))
  exact ⟨by dprice bill [e], m, h.1, mul_comm ..⟩

open Finset in
lemma pick_steps [ArcTheory] [Rattle.Law] (h : Court k) (s)
    {g : Fin (pairs k) → K → K} (ok : ∀ i, PathOK k (g i)) (r : K) :
    ∃ (t : Fin (pairs k) → K) (l : K), (∀ i, StepOK k (t i)) ∧ IntK l ∧
      Price (accuracy k) ((∑ i, g i (t i)) + r - period k s * l) := by
  obtain ⟨_, z⟩ := h.time
  have d := (h.seat s).drift
  have p : Price (ω * 1900) (period k s) := by
    unfold period; dprice bill [d.τ_price, z.coarse_exact]
  have b : Low (ω * 2100) (period k s) := by
    unfold period; dprice bill [d.τ_pos.ne', d.τ_inv_price, z.coarse_exact]
  obtain ⟨m, l, a, i, e⟩ := Rattle.Law.tune_mod (by xpay bill []) (deep k) (many k)
    _ (fun i => (ok i).window) (-((∑ i, g i 0) + r)) _ p b
  refine ⟨_, l, fun i => stepOK (a i), i, ?_⟩
  have sum := Price.sum (s := univ) (fun j _ => (ok j).error (stepOK (a j)))
  rw [sum_sub_distrib, sum_sub_distrib] at sum
  convert sum.add (e.mono (by xpay bill [])) using 1
  unfold stepSize
  ring

/-! ## Motion of one paddle -/

variable {s : k.Stop} {b : Fin 2} {i : Fin k.c.singers}
variable {P : GaugeFunc k} {C : k.Stop → K} {p u v : Paddle}

def jog (p v : Paddle) (t : K) := p + t • v

lemma axis_jog (s : k.Stop) (p v t) :
    axis k s (jog p v t) = axis k s p + t * axis k s v := by
  simp only [axis, jog, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  ring

lemma lean_jog (s : k.Stop) (p v t) :
    leanBy k s (jog p v t) = leanBy k s p + t * leanBy k s v := by
  simp [leanBy, jog]
  ring

lemma slant_jog (s : k.Stop) (p v t) :
    slant k s (jog p v t) = slant k s p + t * slant k s v := by
  rw [slant, lean_jog]
  simp [slant, jog]
  ring

structure Ready (s : k.Stop) (p : Paddle) : Prop where
  q : Lum (axis k s p)
  slant_price : Price (ω * 0.38) (slant k s p)

structure Move (s : k.Stop) (v : Paddle) : Prop where
  q : Price 0 (axis k s v)
  b : Price 0 (slant k s v)
  mesh : OnMesh k (stepSize k • v)

lemma Move.jog_step (d : Move s v) (g : StepOK k t)
    (z : OnMesh k p ∧ Close k C (s, b, i) p) :
    OnMesh k (jog p v t) ∧ Close k C (s, b, i) (jog p v t) := by
  constructor
  · obtain ⟨m, a, rfl⟩ := g.2
    rw [jog, mul_smul]
    refine ⟨?_, z.1.2.add (a.mul d.mesh.2)⟩
    rw [Prod.fst_add, add_div, Prod.smul_fst, smul_eq_mul, mul_div_assoc]
    exact z.1.1.add (a.mul d.mesh.1)
  · unfold Close
    dsimp only
    rw [axis_jog, slant_jog]
    constructor <;> rw [add_sub_right_comm]
    · exact z.2.1.add (by dprice bill [g.1, d.q])
    · exact z.2.2.add (by dprice bill [g.1, d.b])

def curve (P : GaugeFunc k) (s : k.Stop) (p v : Paddle) (t : K) :=
  ideal P s (jog p v t)

def affine (s : k.Stop) (p v : Paddle) (t : K) :=
  (leanBy k s p + chime k s) + t * leanBy k s v

namespace Ready
variable (z : Ready s p) (d : Move s v)
include z d

lemma axial (ht : t ∈ delta) : Lum (axis k s (jog p v t)) := by
  change High 0 t at ht
  apply z.q.near
  rw [axis_jog, add_sub_cancel_left]
  simpa using ht.mul_price d.q

lemma tilt (ht : t ∈ delta) : Price 0 (slant k s (jog p v t)) := by
  rw [slant_jog]
  change High 0 t at ht
  dprice bill [z.slant_price, d.b, ht]

variable [ArcTheory] (h : Counter P C)
include h

lemma arc : Arc (curve P s p v) := by
  refine (h.toDesk.tune_arc s (fun _ ht => z.axial d ht)
    (fun _ ht => z.tilt d ht) ?_ ?_).sub ?_ <;>
    simp only [axis_jog, slant_jog, lean_jog] <;> zmove

lemma bound (ht : t ∈ delta) : Price (ω * -2) (curve P s p v t) := by
  have a := z.axial d ht
  have b := z.tilt d ht
  unfold curve ideal rootKey
  dprice bill [h.toDesk.tune_price a b s, h.cheap_lean a.exact.price b]

lemma close_bend (ht : t ∈ delta) {q x : K} (Q : ExactPrice 0 q)
    (q' : Price (ω * 0.008) (axis k s (jog p v t) - q))
    (x' : Price (ω * 0.008) (slant k s (jog p v t) - x)) :
    Price (ω * 0.008)
      (curve P s p v t + affine s p v t + (k.base s).c * x ^ 2 / q) := by
  let a := axis k s (jog p v t)
  let b := slant k s (jog p v t)
  have A : Lum a := z.axial d ht
  have B : Price 0 b := z.tilt d ht
  have r : Price (ω * 0.008) (firstGuess k s a b - firstGuess k s q x) := by
    change Price _ (a - q) at q'
    change Price _ (b - x) at x'
    unfold firstGuess
    dprice bill [q', x', Q, A.exact, B, h.toDesk.c_exact s]
  have e : Price (ω * 0.008) (tune P s a b - firstGuess k s q x) := by
    rw [← sub_add_sub_cancel _ (firstGuess k s a b)]
    exact ((h.toDesk.tune_gap A B s).mono (by xpay bill [])).add r
  unfold curve affine ideal rootKey
  rw [lean_jog]
  convert e using 1
  unfold firstGuess a b
  ring

lemma plus (ht : t ∈ delta)
    (a : Price (ω * 0.008) (axis k s v - 1))
    (b : Price (ω * 0.008) (slant k s v - 1)) :
    Price (ω * 0.008)
      (curve P s p v t + affine s p v t + bend (k.base s).c (axis k s p) t) := by
  change High 0 t at ht
  unfold bend
  rw [show t * (t * ((k.base s).c / (axis k s p + t))) =
    (k.base s).c * t ^ 2 / (axis k s p + t) by ring]
  refine z.close_bend d h ht (z.q.exact.add ht) ?_ ?_
  · rw [axis_jog, add_sub_add_left_eq_sub, ← mul_sub_one]
    dprice bill [ht, a]
  · rw [slant_jog, add_sub_assoc, ← mul_sub_one]
    dprice bill [ht, b, z.slant_price]

lemma minus (ht : t ∈ delta) (b : Price (ω * 0.008) (slant k s v)) :
    Price (ω * 0.008) (curve P s p v t + affine s p v t) := by
  have e := z.close_bend d h ht (z.axial d ht).exact
    (by rw [sub_self]; exact .zero) (x := 0) (by
      rw [slant_jog, sub_zero]
      change High 0 t at ht
      dprice bill [z.slant_price, ht, b])
  simpa using e

end Ready

structure Rock (s : k.Stop) (u v : Paddle) : Prop where
  cancel : u.1 + v.1 = 0
  plus : Move s u
  minus : Move s v
  lead : Price (ω * 0.008) (axis k s u - 1)
  swing : Price (ω * 0.008) (slant k s u - 1)
  flat : Price (ω * 0.008) (slant k s v)

lemma Rock.path [ArcTheory] (d : Rock s u v) (h : Counter P C)
    {p'} (z : Ready s p) (z' : Ready s p') :
    PathOK k (fun t => curve P s p u t + curve P s p' v t) := by
  have a := (z.arc d.plus h).add (z'.arc d.minus h)
  refine ⟨a, fun _ ht => (z.bound d.plus h ht).add (z'.bound d.minus h ht), ?_⟩
  intro n hn
  refine curvature (a := leanBy k s p + leanBy k s p' + 2 * chime k s)
    (b := leanBy k s u + leanBy k s v) (w := ω * 0.008)
    a z.q.exact (h.toDesk.c_exact s) (by xpay bill []) ?_ hn
  intro t ht
  convert (z.plus d.plus h ht d.lead d.swing).add (z'.minus d.minus h ht d.flat) using 1
  unfold affine; ring

namespace Counter
variable (h : Counter P C)
include h

lemma ready (z : Close k C (s, b, i) p) : Ready s p := ⟨h.axial (i := (s, b, i)) z, h.tilt (i := (s, b, i)) z⟩

lemma speed (s) {m : K} (mi : IntK m) (t : K) :
    ∃ v : Paddle, v.1 = (k.c.mz * m / stepSize k) ∧
      Price (ω * 0.008) (slant k s v - t) ∧ OnMesh k (stepSize k • v) := by
  let δ := stepSize k
  let x := k.c.mz * m
  obtain ⟨j, i, e⟩ := h.reset_slant s x (δ * t)
  have nz : δ ≠ 0 := (mon_pos _).ne'
  refine ⟨δ⁻¹ • (x, j), ?_, ?_, ?_⟩
  · exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  · have eq : slant k s (δ⁻¹ • (x, j)) = δ⁻¹ * slant k s (x, j) := by
      simp [slant, leanBy]; ring
    rw [eq, show δ⁻¹ * slant k s (x, j) - t = δ⁻¹ * (slant k s (x, j) - δ * t) by
      rw [mul_sub, inv_mul_cancel_left₀ nz]]
    have p : ExactPrice (ω * 0.491) δ := ExactPrice.mon _
    dprice bill [p, e]
  · change OnMesh k (δ • _)
    rw [smul_inv_smul₀ nz]
    exact ⟨by simpa [x, mul_div_cancel_left₀ _ h.mz.ne'] using mi, i⟩

lemma rock (s : k.Stop) : ∃ u v, Rock s u v := by
  obtain ⟨m, i, e⟩ := mesh_round (h.toPlan.notch_pos s).ne' (h.toPlan.notch_price s) (stepSize k)
  obtain ⟨u, x, swing, m1⟩ := h.speed s i 1
  obtain ⟨v, y, flat, m2⟩ := h.speed s i.neg 0
  rw [sub_zero] at flat
  rw [mul_neg, neg_div, ← x] at y
  have a : Price (ω * 0.008) (axis k s u - 1) := by
    have nz : stepSize k ≠ 0 := (mon_pos _).ne'
    rw [axis, x, ← mul_div_assoc, div_sub_one nz, ← mul_assoc]
    change Price _ ((notch k s * m - stepSize k) / stepSize k)
    dprice bill [e]
  have q : Price 0 (axis k s u) := by dprice bill [a]
  refine ⟨u, v, by rw [y, add_neg_cancel], ⟨q, by dprice bill [swing], m1⟩,
    ⟨?_, by dprice bill [flat], m2⟩, a, swing, flat⟩
  rw [axis, y, mul_neg]
  exact q.neg

/-! ## Pairing and sampling -/

variable (k)
abbrev Tail := Fin (k.c.singers % 2)
abbrev Rows := (Fin (pairs k) × Bool) ⊕ Tail k

def index : Rows k ≃ Fin k.c.singers :=
  Fintype.equivOfCardEq (by simp [Rows, Tail, pairs]; omega)

variable {k}

omit h in
lemma sum_pairs (g : Fin k.c.singers → K) :
    ∑ i, g i = ∑ i, (g (index k (.inl (i, true))) + g (index k (.inl (i, false)))) +
      ∑ i, g (index k (.inr i)) := by
  rw [← (index k).sum_comp g, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

lemma sample [ArcTheory] [Rattle.Law] (s b) : ∃ y, Hit P C s b y := by
  obtain ⟨p, g⟩ := h.start s b
  obtain ⟨u, v, d⟩ := h.rock s
  have ready (i) := h.ready (g.2 i).2
  obtain ⟨t, l, odds, li, price⟩ := pick_steps h.toCourt s
    (fun i => d.path h (ready (index k (.inl (i, true)))) (ready (index k (.inl (i, false)))))
    (∑ i, ideal P s (p (index k (.inr i))))
  let u' (i) := Sum.elim
    (fun j : Fin (pairs k) × Bool => jog (p i) (if j.2 then u else v) (t j.1))
    (fun _ => p i) ((index k).symm i)
  refine h.finish (p := u') ⟨?_, ?_⟩ li ?_
  · rw [← g.1, sum_pairs, sum_pairs (k := k) (fun i => (p i).1)]
    simp [u', jog]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_add_add_comm, ← mul_add, d.cancel, mul_zero, add_zero]
  · intro i
    unfold u'
    rcases (index k).symm i with ⟨⟨j, _ | _⟩⟩ | _
    · exact d.minus.jog_step (odds j) (g.2 i)
    · exact d.plus.jog_step (odds j) (g.2 i)
    · exact g.2 i
  · rw [sum_pairs]
    simpa [u', curve] using price

end Counter

omit [Zoom] in
theorem provide [ArcTheory] [GenericTheory] [Rattle.Law] : Choice := by
  constructor
  intro _ c
  refine ⟨_, threshold_ge c, ?_⟩
  rintro k rfl g h _ p D guard
  obtain ⟨C, t, w⟩ := plan h g p
  have ct : Counter D C := ⟨t, guard⟩
  exact ct.folio ct.sample w

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Glider.Selection.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Selection

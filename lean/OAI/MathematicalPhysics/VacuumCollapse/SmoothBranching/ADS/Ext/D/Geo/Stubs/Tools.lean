module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Coil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket

/-!
# Through the widths

Stubs of chord geometry for the chirp. (ADS dann.) Auxiliary tools:
`Visit` says an analytic arc stays in a disc; we transport this through
rates, linear operations, rounded cutoffs. Then construct widths-preserving
windows and fill operations for use in stitching together a coil.

Names here and below are local to the proof of `Stubs` and its rotation
auxiliary (`Return`). Use the contracted `Coil` interface elsewhere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZRead

section
open Ultra ZoomCalc T.Glide DSL
open scoped Matrix

variable [Zoom]

/-- Arc through a disc. -/
structure Visit {A : Type} [Arcs A] [Prices A] [Sub A] (p : ℝ) (f : K → A) :
    Prop where
  arc : Arc f
  high {t} : t ∈ delta → High p (f t - f 0)

namespace Visit
variable {A B : Type} [Arcs A] [Prices A] [Arcs B] [Prices B]
variable {p q : ℝ} {f : K → A} {g : K → B}

section
variable [Sub A] [Sub B]

lemma mono (h : Visit p f) (hq : q ≤ p) : Visit q f :=
  ⟨h.arc, fun ht => (h.high ht).mono hq⟩

lemma pair (h : Visit p f) (k : Visit p g) : Visit p (fun t => (f t, g t)) :=
  ⟨h.arc.pair k.arc, fun ht => (h.high ht).pair (k.high ht)⟩

lemma fst {u : K → A × B} (h : Visit p u) : Visit p (fun t => (u t).1) :=
  ⟨h.arc.fst, fun ht => (h.high ht).fst⟩

lemma snd {u : K → A × B} (h : Visit p u) : Visit p (fun t => (u t).2) :=
  ⟨h.arc.snd, fun ht => (h.high ht).snd⟩

variable {ι : Type} {u : K → ι → A}

lemma pi [Finite ι] (h : ∀ i, Visit p (fun t => u t i)) : Visit p u :=
  ⟨fun i => (h i).arc, fun ht => high_pi_iff.mpr fun i => (h i).high ht⟩

lemma at_ (h : Visit p u) (i : ι) : Visit p (fun t => u t i) :=
  ⟨h.arc.apply i, fun ht => (h.high ht).apply i⟩

lemma congr {u : K → A} (h : Visit p f) (e : Set.EqOn f u delta) : Visit p u :=
  ⟨h.arc.congr e, fun ht => by rw [← e ht, ← e zero_mem_delta]; exact h.high ht⟩

end

variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup B] [Module K B] [Cart B]

lemma of_disc {x : A} (h : Arc f) (d : Set.MapsTo f delta (disc p x)) : Visit p f :=
  ⟨h, fun ht => mem_disc.mp ((disc_eq (d zero_mem_delta)) ▸ d ht)⟩

lemma const (x : A) : Visit p (fun _ => x) :=
  ⟨.const _, fun _ => by rw [sub_self]; exact .zero⟩

variable {u : K → A}

lemma add (h : Visit p f) (k : Visit p u) : Visit p (fun t => f t + u t) :=
  ⟨h.arc.add k.arc, fun ht => by
    rw [add_sub_add_comm]; exact (h.high ht).add (k.high ht)⟩

lemma sub (h : Visit p f) (k : Visit p u) : Visit p (fun t => f t - u t) :=
  ⟨h.arc.sub k.arc, fun ht => by
    rw [sub_sub_sub_comm]; exact (h.high ht).sub (k.high ht)⟩

lemma c_smul (h : Visit p f) {c : K} (hc : Price q c) :
    Visit (q + p) (fun t => c • f t) :=
  ⟨(.smul (.const _) h.arc), fun ht => by
    rw [← smul_sub]; exact hc.smul_high (h.high ht)⟩

lemma mul_c {f : K → K} (h : Visit p f) {c : K} (hc : Price q c) :
    Visit (p + q) (fun t => f t * c) :=
  ⟨h.arc.mul (.const _), fun ht => by
    rw [← sub_mul]; exact (h.high ht).mul_price hc⟩

lemma div {f : K → K} (h : Visit p f) {c : K} (hc : Low q c) :
    Visit (p - q) (fun t => f t / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul_c hc.inv

section
variable [ArcTheory] {e r : ℝ} {F : A → B}

lemma comp (h : Visit p f) (hr : r ≤ p)
    (hf : Hol F (disc r (f 0))) (hp : ∀ x ∈ disc r (f 0), Price e (F x)) :
    Visit (e + p - r) (fun t => F (f t)) :=
  ⟨hf h.arc (fun _ ht => (h.high ht).mono hr),
    fun ht => hf.high_sub_disc hp ((h.high ht).mono hr) mem_disc_self (h.high ht)⟩

lemma same (h : Visit p f) (hr : 0 ≤ p)
    (hf : Hol F (disc 0 (f 0))) (hp : ∀ x ∈ disc 0 (f 0), Price 0 (F x)) :
    Visit p (fun t => F (f t)) :=
  (h.comp hr hf hp).mono (by rw [zero_add, sub_zero])

lemma mean (h : Visit p f) (hr : r ≤ p)
    (hf : Hol F (disc r (f 0)))
    (hd : ∀ x ∈ disc r (f 0), ∀ v, Price 0 v → Price e (difZ F x v)) :
    Visit (e + p) (fun t => F (f t)) :=
  ⟨hf h.arc (fun _ ht => (h.high ht).mono hr),
    fun ht => hf.high_sub_of_difZ hd ((h.high ht).mono hr) mem_disc_self (h.high ht)⟩

lemma smooth [ElemTheory] {x : K → K} (h : Visit p x) (hp : 0 ≤ p) :
    Visit p (fun t => (x t).smoothTransition) :=
  h.same hp (hol_smoothTransition _) (fun _ _ => .smoothTransition _)

end

end Visit

/-! ## Rolled clocks -/

class Pulse (R : Type) where
  σ : R → R

instance : Pulse ℝ := ⟨Real.smoothTransition⟩

instance : Pulse K := ⟨K.smoothTransition⟩

section
variable {R : Type} [Field R] [Pulse R]

def gate (x : R) : R := Pulse.σ (2 - x) * Pulse.σ (2 + x)

def roll (B x : R) : R := gate (x / B) * x

end

namespace gate

open ZoomCalc.K.smoothTransition
variable {x : K}

lemma box (x : K) : gate x ∈ Set.Icc 0 1 :=
  ⟨mul_nonneg (nonneg _) (nonneg _),
    (mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _)⟩

lemma price (x : K) : Price 0 (gate x) :=
  Price.one.of_le (box x).1 (box x).2

lemma one (h : |x| ≤ 1) : gate x = 1 := by
  change (2 - x).smoothTransition * (2 + x).smoothTransition = 1
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rw [one_of_one_le (by linarith only [h₂]), one_mul, one_of_one_le (by linarith only [h₁])]

lemma zero (h : 2 ≤ |x|) : gate x = 0 := by
  change (2 - x).smoothTransition * (2 + x).smoothTransition = 0
  rcases le_abs.mp h with h|h
  · rw [zero_of_nonpos (by linarith only [h]), zero_mul]
  · rw [zero_of_nonpos (a := 2 + x) (by linarith only [h]), mul_zero]

variable {p : ℝ} {B : K}

lemma high (h : High 0 x) : gate x = 1 :=
  one (by zprice +sign [h])

lemma short (h : gate x ≠ 0) : |x| < 2 :=
  lt_of_not_ge fun g => h (zero g)

lemma small (h : gate x ≠ 0) : Price 0 x := by
  zprice +sign [short h]

lemma scaled (h : gate (x / B) ≠ 0) (hb : 0 < B) : |x| < 2 * B := by
  simpa only [abs_div, abs_of_pos hb, div_lt_iff₀ hb] using short h

lemma hol [ElemTheory] (x : K) : Hol gate (disc 0 x) := by
  intro f a d
  have v := Visit.of_disc a d
  have l := (Visit.const 2).sub v
  have r := (Visit.const 2).add v
  exact ((hol_smoothTransition _) l.arc (fun _ => l.high)).mul
    ((hol_smoothTransition _) r.arc (fun _ => r.high))

lemma reads {y : Hy ℝ} (h : Reads x y) : Reads (gate x) (gate y) :=
  ((Reads.ofNat 2).sub h).smoothTransition.mul ((Reads.ofNat 2).add h).smoothTransition

end gate

variable {p q : ℝ} {B x : K}

lemma roll_eq (h : High p x) (hb : Low p B) : roll B x = x := by
  rw [roll, gate.high (by zprice [h, hb]), one_mul]

lemma roll_price (hb : ExactPrice p B) (x : K) : Price p (roll B x) := by
  unfold roll
  by_cases h : gate (x / B) = 0
  · rw [h, zero_mul]; exact .zero
  zprice [hb, gate.small h, gate.price (x / B)]

lemma roll_hol [ElemTheory] (hb : Low p B) (x : K) :
    Hol (roll B) (disc p x) := by
  intro f a d
  have v : Visit 0 (fun t => f t / B) :=
    ((Visit.of_disc a d).div hb).mono (by rw [sub_self])
  exact ((gate.hol _) v.arc (fun _ => v.high)).mul a

lemma roll_reads {s y : Hy ℝ} (b : Reads B s) (h : Reads x y) (hb : B ≠ 0) :
    Reads (roll B x) (roll s y) :=
  (gate.reads (h.div b hb)).mul h

section
variable [ArcTheory] [ElemTheory] {f : K → K}

lemma Visit.gate (h : Visit p f) (hp : 0 ≤ p) :
    Visit p (fun t => gate (f t)) :=
  h.same hp (gate.hol _) (fun _ _ => gate.price _)

lemma Visit.roll (h : Visit p f) (hb : ExactPrice q B) (hq : q ≤ p) :
    Visit p (fun t => roll B (f t)) :=
  (h.comp hq (roll_hol hb.low _) (fun _ _ => roll_price hb _)).mono
    (by rw [add_sub_cancel_left])

end

/-! ## Snap and fill

One-dimensional search, already factoring out the lattice. The fill
uses gate width B at each center. Snap may already return the center
a bit earlier (within 4 B), but must once inside 3 B.

A cam also renders if the raw snap makes similarly valid decisions.
It must return *particular* representatives of each center (e.g. computed
from discrete integer indices), allowing rounding in center-dependent
formulae. No raw pasting across a seam is needed for analyticity.
-/

structure Cam (R : Type) where
  B : R
  snap : R → Option R

namespace Cam

def fill {R : Type} [Field R] [Pulse R] (c : Cam R)
    {A : Type} [Zero A] [SMul R A] (x : R) (f : R → A) : A :=
  match c.snap x with
  | none => 0
  | some y => gate ((x - y) / c.B) • f y

def Near (c : Cam K) (y x : K) : Prop :=
  |x - y| ≤ 4 * c.B

structure Right (c : Cam K) (C : K → Prop) (p : ℝ) : Prop where
  pos : 0 < c.B
  price : ExactPrice p c.B
  unique {x y z} : C y → C z → c.Near y x → c.Near z x → y = z
  yes {x y} : c.snap x = some y → C y ∧ c.Near y x
  no {x : K} : c.snap x = none → ∀ y, C y → 3 * c.B ≤ |x - y|

structure Render (c : Cam K) (C : K → Prop) (r : Hy (Cam ℝ)) (ρ : K → Hy ℝ) : Prop where
  B : Reads c.B r.B
  read {y} : C y → Reads y (ρ y)
  split {x : K} {v : Hy ℝ} : Reads x v →
    (∃ y, C y ∧ c.Near y x ∧ Ev (r.snap v = some (ρ y))) ∨
      ((∀ y, C y → 3 * c.B ≤ |x - y|) ∧ Ev (r.snap v = none))

open Classical in
def find (B : K) (C : K → Prop) : Cam K :=
  ⟨B, fun x => if h : ∃ y, C y ∧ |x - y| ≤ 4 * B then some h.choose else none⟩

variable {c : Cam K} {C : K → Prop} {y : K}

lemma right_find (pos : 0 < B) (price : ExactPrice p B)
    (sep : ∀ {y z}, C y → C z → |y - z| ≤ 8 * B → y = z) :
    Right (find B C) C p where
  pos := pos
  price := price
  unique {x y z} a b h k := sep a b (calc
      |y - z| ≤ |y - x| + |x - z| := abs_sub_le ..
      _ ≤ 4 * B + 4 * B := add_le_add (abs_sub_comm y x ▸ h) k
      _ = _ := by ring)
  yes := by
    intro x y
    simp only [find, Near]
    split
    · rename_i h
      rintro ⟨⟩
      exact h.choose_spec
    · rintro ⟨⟩
  no := by
    intro x
    simp only [find]
    split
    · rintro ⟨⟩
    · rename_i h
      exact fun _ y a => le_of_not_gt fun k => h ⟨y, a, by linarith only [pos, k]⟩

namespace Right
variable (h : c.Right C p)
include h

lemma near_price (d : c.Near y x) : Price p (x - y) := by
  unfold Near at d
  zprice +sign [d, h.price, h.pos]

lemma high_near (d : High p (x - y)) : c.Near y x := by
  unfold Near
  zprice +sign [d, h.price, h.pos]

lemma small (d : High p (x - y)) : gate ((x - y) / c.B) = 1 :=
  gate.high (by zprice [d, h.price])

lemma far (d : 2 * c.B ≤ |x - y|) : gate ((x - y) / c.B) = 0 :=
  by_contradiction fun e => (gate.scaled e h.pos).not_ge d

variable {A : Type} [AddCommGroup A] [Module K A] {f : K → A}

lemma eq (hy : C y) (d : c.Near y x) (f : K → A) :
    c.fill x f = gate ((x - y) / c.B) • f y := by
  unfold fill
  cases e : c.snap x with
  | none =>
    rw [h.far ((by linarith only [h.pos] : 2 * c.B ≤ 3 * c.B).trans (h.no e y hy)), zero_smul]
  | some z =>
    obtain ⟨hz, dz⟩ := h.yes e
    rw [h.unique hy hz d dz]

lemma high (hy : C y) (d : High p (x - y)) (f : K → A) :
    c.fill x f = f y := by
  rw [h.eq hy (h.high_near d), h.small d, one_smul]

lemma zero (g : ∀ y, C y → 2 * c.B ≤ |x - y|) (f : K → A) :
    c.fill x f = 0 := by
  unfold fill
  split
  · rfl
  · rename_i y e
    rw [h.far (g y (h.yes e).1), zero_smul]

lemma witness (nz : c.fill x f ≠ 0) : ∃ y, C y ∧ c.Near y x ∧ f y ≠ 0 := by
  unfold fill at nz
  split at nz
  · exact (nz rfl).elim
  · rename_i y e
    obtain ⟨hy, d⟩ := h.yes e
    exact ⟨y, hy, d, fun e => nz (by rw [e, smul_zero])⟩

lemma reads {D : Type} [Reps A D] [AddCommGroup D] [SMul ℝ D]
    [RepsGroup A D] [RepsSMul K ℝ A D] {r : Hy (Cam ℝ)} {ρ : K → Hy ℝ}
    {v : Hy ℝ} {g : Hy (ℝ → D)} (k : c.Render C r ρ) (hx : Reads x v)
    (hf : ∀ y, C y → c.Near y x → Reads (f y) (g (ρ y))) :
    Reads (c.fill x f) (r.fill v g) := by
  rcases k.split hx with ⟨y, hy, d, e⟩ | ⟨far, e⟩
  · rw [h.eq hy d]
    refine ((gate.reads ((hx.sub (k.read hy)).div k.B h.pos.ne')).smul (hf y hy d)).congr ?_
    filter_upwards [e] with _ he
    rw [fill, he]
  · rw [h.zero (fun y hy => by linarith only [h.pos, far y hy])]
    refine Reads.zero.congr ?_
    filter_upwards [e] with _ he
    rw [fill, he]

variable [Arcs A] [Prices A] [Cart A]

lemma bound (hf : ∀ y, C y → c.Near y x → Price q (f y)) :
    Price q (c.fill x f) := by
  unfold fill
  split
  · exact .zero
  · rename_i y e
    exact ((gate.price _).smul (hf y (h.yes e).1 (h.yes e).2)).mono (by rw [zero_add])

lemma arc [ElemTheory] {x : K → K} {u : K → K → A} (v : Visit p x)
    (a : ∀ y, C y → c.Near y (x 0) → Arc (fun t => u t y)) :
    Arc (fun t => c.fill (x t) (u t)) := by
  have d t (ht : t ∈ delta) : |x t - x 0| ≤ c.B := by
    zprice +sign [v.high ht, h.price, h.pos]
  by_cases ex : ∃ y, C y ∧ |x 0 - y| ≤ 3 * c.B
  · obtain ⟨y, hy, dy⟩ := ex
    have dn t (ht : t ∈ delta) : c.Near y (x t) := by
      unfold Near
      linarith only [abs_sub_le (x t) (x 0) y, dy, d t ht]
    have w := (v.sub (.const y)).div h.price.low
    rw [sub_self] at w
    exact (((gate.hol _) w.arc (fun _ => w.high)).smul (a y hy (dn _ zero_mem_delta))).congr
      (fun _ ht => (h.eq hy (dn _ ht) _).symm)
  · refine (Arc.const 0).congr fun t ht => (h.zero (fun y hy => ?_) _).symm
    have dy : 3 * c.B < |x 0 - y| := lt_of_not_ge fun g => ex ⟨y, hy, g⟩
    linarith only [abs_sub_le (x 0) (x t) y, dy, d t ht, abs_sub_comm (x t) (x 0)]

end Right
end Cam

/-! ## Windows

Widths and reading for `Signals`. Define edges and pulses in both
fields together. Matching definitions in K judgmentally.
-/

abbrev Rim (R : Type) := R × R
abbrev Cuts (R : Type) := Rim R × Rim R

section
variable {R : Type} [Field R] [Pulse R]

def up (e : Rim R) (x : R) := Pulse.σ ((x - e.1) / (e.2 - e.1))

def dn (e : Rim R) (x : R) := 1 - up e x

def lull (w : Cuts R) (x : R) := up w.1 x * dn w.2 x

end

abbrev Gap (p : ℝ) (e : Rim K) := Low p (e.2 - e.1)
abbrev Gaps (w : Cuts K) := Gap 0 w.1 ∧ Gap 0 w.2

variable {e : Rim K} {w : Cuts K}

lemma Visit.up [ElemTheory] {f : K → K} (v : Visit p f) (he : Gap p e) :
    Arc (fun t => up e (f t)) := by
  have h := (v.sub (.const e.1)).div he
  rw [sub_self] at h
  exact hol_smoothTransition _ h.arc (fun _ => h.high)

lemma Visit.dn [ElemTheory] {f : K → K} (v : Visit p f) (he : Gap p e) :
    Arc (fun t => dn e (f t)) :=
  (Arc.const 1).sub (v.up he)

lemma Visit.lull [ElemTheory] {f : K → K} (v : Visit 0 f) (hw : Gaps w) :
    Arc (fun t => lull w (f t)) :=
  (v.up hw.1).mul (v.dn hw.2)

section
variable {e' : Hy (Rim ℝ)} {w' : Hy (Cuts ℝ)} {x' : Hy ℝ}

lemma up_reads (g : Gap p e) (he : Reads e e') (hx : Reads x x') :
    Reads (up e x) (up e' x') :=
  ((hx.sub he.fst).div (he.snd.sub he.fst) g.ne_zero).smoothTransition

lemma dn_reads (g : Gap p e) (he : Reads e e') (hx : Reads x x') :
    Reads (dn e x) (dn e' x') :=
  Reads.one.sub (up_reads g he hx)

lemma lull_reads (g : Gaps w) (hw : Reads w w') (hx : Reads x x') :
    Reads (lull w x) (lull w' x') :=
  (up_reads g.1 hw.fst hx).mul (dn_reads g.2 hw.snd hx)

end

section
variable {R : Type} [Field R] (b : Bool)

def fuzz : R := (2 ^ (10240 : ℕ) : R)⁻¹

def C : R := if b then 1e-4 else 1e-6

def M : R := if b then 2 else 1

def beam : Cuts R :=
  ((0.9 * C b, C b), (M b, M b + 0.5 * fuzz))

def shell : Cuts R :=
  ((0.8 * C b, 0.9 * C b), (M b + 0.5 * fuzz, M b + fuzz))

def seat : Cuts R :=
  ((0.5 * C b, 0.8 * C b), (M b + fuzz, M b + 2 * fuzz))

def lower (t : Taper R) : Rim R := (t.lo, t.mid)

def upper (t : Taper R) : Rim R := (t.mid, t.hi)

def push : Rim R := (0.990, 0.995)

end

private lemma fuzz_price : ExactPrice 0 (fuzz : K) := by
  have h := ((by zprice [] : ExactPrice 0 (2 : K)).pow 10240).inv
  rwa [mul_zero, neg_zero] at h

private lemma c_price (b : Bool) : ExactPrice 0 (C b : K) := by
  unfold C
  split <;> zprice []

lemma beam_gap (b : Bool) : Gaps (beam b) := by
  simp only [Gaps, Gap, beam, add_sub_cancel_left]
  rw [show (C b : K) - 0.9 * C b = 0.1 * C b by ring]
  exact ⟨by zprice [c_price b], by zprice [fuzz_price]⟩

lemma shell_gap (b : Bool) : Gaps (shell b) := by
  simp only [Gaps, Gap, shell, add_sub_add_left_eq_sub]
  rw [show 0.9 * (C b : K) - 0.8 * C b = 0.1 * C b by ring,
    show (fuzz : K) - 0.5 * fuzz = 0.5 * fuzz by ring]
  exact ⟨by zprice [c_price b], by zprice [fuzz_price]⟩

lemma seat_gap (b : Bool) : Gaps (seat b) := by
  simp only [Gaps, Gap, seat, add_sub_add_left_eq_sub, two_mul, add_sub_cancel_right]
  rw [show 0.8 * (C b : K) - 0.5 * C b = 0.3 * C b by ring]
  exact ⟨by zprice [c_price b], fuzz_price.low⟩

variable {t : Taper K}

lemma lower_gap (h : Low p (t.hi - t.lo)) : Gap p (lower t) := by
  change Low p ((t.lo + t.hi) / 2 - t.lo)
  rw [show (t.lo + t.hi) / 2 - t.lo = (t.hi - t.lo) / 2 by ring]
  zprice [h]

lemma upper_gap (h : Low p (t.hi - t.lo)) : Gap p (upper t) := by
  change Low p (t.hi - (t.lo + t.hi) / 2)
  rw [show t.hi - (t.lo + t.hi) / 2 = (t.hi - t.lo) / 2 by ring]
  zprice [h]

lemma push_gap : Gap 0 push := by
  change Low 0 ((0.995 : K) - 0.990)
  rw [show (0.995 : K) - 0.990 = 0.005 by ring]
  zprice []

section
variable {b : Bool} {d : Hy Bool}

private lemma fuzz_reads : Reads (fuzz : K) fuzz :=
  ((Reads.ofNat 2).pow 10240).inv (pow_ne_zero _ (by norm_num))

open OfScientific in
@[local zread]
lemma scientific_reads (n : ℕ) (s : Bool) (e : ℕ) :
    Reads (ofScientific n s e : K) (ofScientific n s e) := by
  have h := Reads.real (↑(ofScientific n s e : ℚ))
  rwa [map_ratCast, Rat.cast_ofScientific, Rat.cast_ofScientific] at h

omit [Zoom] in
@[local zread]
lemma choose_reads {A D : Type} [Reps A D] {u v : A} {x y : Hy D}
    (h : Reads b d) (a : Reads u x) (k : Reads v y) :
    Reads (if b then u else v) (if d then x else y) := by
  have r : Reads (if b then u else v) (if b then x else y) := by
    cases b
    · exact k
    · exact a
  exact r.congr ((show Ev (d = b) from h).mono fun e => by rw [e])

private lemma c_reads (h : Reads b d) : Reads (C b : K) (C d) := by
  unfold C
  zread [h]

private lemma m_reads (h : Reads b d) : Reads (M b : K) (M d) := by
  unfold M
  zread [h]

lemma beam_reads (h : Reads b d) : Reads (beam b : Cuts K) (beam d) := by
  unfold beam
  zread [c_reads h, m_reads h, fuzz_reads]

lemma shell_reads (h : Reads b d) : Reads (shell b : Cuts K) (shell d) := by
  unfold shell
  zread [c_reads h, m_reads h, fuzz_reads]

lemma seat_reads (h : Reads b d) : Reads (seat b : Cuts K) (seat d) := by
  unfold seat
  zread [c_reads h, m_reads h, fuzz_reads]

lemma push_reads : Reads (push : Rim K) push := by
  unfold push
  zread []

end

lemma lower_reads {d : Hy (Taper ℝ)} (h : t.Renders d) :
    Reads (lower t) (lower d) :=
  h.lo.pair ((h.lo.add h.hi).div (.ofNat 2) (by norm_num))

lemma upper_reads {d : Hy (Taper ℝ)} (h : t.Renders d) :
    Reads (upper t) (upper d) :=
  ((lower_reads h).snd).pair h.hi

/-! ## Coordinate estimates -/

def jac4 (f : Coord K → K4) (a : Coord K) : Mat K :=
  Matrix.of fun i j => difZ f a (Wing.unit j) i

def zcoord (u : K4) : Coord K := (fun i => u i.castSucc, u 3)

lemma zcoord_vec (a : Coord K) : zcoord (Chord.vec a) = a :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl

lemma vec_zcoord (u : K4) : Chord.vec (zcoord u) = u :=
  funext fun i => by fin_cases i <;> rfl

lemma vec_price {v : Coord K} (hv : Price p v) : Price p (Chord.vec v) := by
  unfold Chord.vec
  zprice [hv]

lemma zcoord_price {v : K4} (hv : Price p v) : Price p (zcoord v) :=
  ⟨fun _ => hv _, hv _⟩

lemma sum_unit (u : K4) : ∑ i, u i • Wing.unit i = zcoord u := by
  ext
  · simp [Prod.fst_sum, Wing.unit, zcoord]
  · simp [Prod.snd_sum, Wing.unit, zcoord]

section
variable [ArcTheory]

lemma dif_zcoord {f : Coord K → K4} {a : Coord K}
    (h : HolAt f a) (u : K4) :
    difZ f a (zcoord u) = jac4 f a *ᵥ u := by
  rw [← sum_unit, h.difZ_dir_sum]
  simp_rw [h.difZ_dir_smul]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => mul_comm ..)

lemma dif_vec {f : Coord K → K4} {a : Coord K}
    (h : HolAt f a) (v : Coord K) :
    difZ f a v = jac4 f a *ᵥ Chord.vec v := by
  rw [← dif_zcoord h, zcoord_vec]

lemma dif_mat {f : K4 → K4} {a : K4} (h : HolAt f a) (u : K4) :
    difZ f a u = T.Glide.jac f a *ᵥ u := by
  have e : ∑ i, u i • (Pi.single i 1 : K4) = u := by
    funext i
    simp [Pi.single_apply]
  conv_lhs => rw [← e, h.difZ_dir_sum]
  simp_rw [h.difZ_dir_smul]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    T.Glide.jac, Matrix.of_apply, h.difZ_apply]
  exact Finset.sum_congr rfl (fun j _ => mul_comm ..)

lemma jac4_comp {f : Coord K → K4} {g : K4 → K4} {a : Coord K}
    (h : HolAt f a) (k : HolAt g (f a)) :
    jac4 (fun t => g (f t)) a = T.Glide.jac g (f a) * jac4 f a := by
  ext i j
  change difZ (fun t => g (f t)) a (Wing.unit j) i = _
  rw [k.difZ_comp h, dif_mat k]
  rfl

end

variable {P : Pattern} {y : K} {a : Coord K} {l : Launch K}

lemma window_disc (ha : a ∈ P.window y) :
    disc P.broad a ⊆ P.window y := by
  intro z hz
  have d := mem_disc.mp hz
  refine ⟨?_, ?_⟩
  · exact (show High _ (z.1 2 - a.1 2) from d.fst.apply 2).sub_trans ha.1
  · simpa only [Prod.snd_sub, sub_add_cancel] using d.snd.add ha.2

lemma pure_disc (hl : P.pure y l) {u} (d : u ∈ disc (2 * P.fee) l) :
    P.pure y u :=
  (show Price _ (u 2 - l 2) from (mem_disc.mp d).price.apply 2).sub_trans hl

lemma wavy_disc (h : P.Valid) (ha : P.wavy y a) {z} (hz : z ∈ disc (2 * P.fee) a) :
    P.wavy y z := by
  have d := mem_disc.mp hz
  have g := d.snd.price.mono (show P.fee ≤ _ by linarith only [h.fee_pos])
  refine ⟨pure_disc ha.1 d.fst, ?_⟩
  simpa only [Prod.snd_sub, sub_add_cancel] using g.add ha.2

variable {c : Chord K} {k : K}

section
variable [ArcTheory] (h : c.Safe P y k)
include h

lemma dif_pos (ha : a ∈ P.window y) (v : Coord K) (hv : Price 0 v) :
    Price 0 (difZ c.pos a v) := by
  rw [dif_vec ⟨_, h.pos_rate.hol _ ha⟩]
  change Price _ (c.jac a *ᵥ Chord.vec v)
  zprice [h.jac ha, vec_price hv]

lemma pos_diff (ha : a ∈ P.window y) {z : Coord K} (d : High p (z - a))
    (hp : P.broad ≤ p) :
    High p (c.pos z - c.pos a) := by
  have e := (h.pos_rate.hol _ ha).high_sub_of_difZ
    (fun _ hz => dif_pos h (window_disc ha hz)) (d.mono hp) mem_disc_self d
  rwa [zero_add] at e

lemma Visit.pos {u : K → Coord K} (v : Visit p u)
    (hu : u 0 ∈ P.window y) (hp : P.broad ≤ p) :
    Visit p (fun t => c.pos (u t)) :=
  ⟨h.pos_rate.hol _ hu v.arc (fun _ ht => (v.high ht).mono hp),
    fun ht => pos_diff h hu (v.high ht) hp⟩

end

lemma pivot_diff {x y : K} (h : Price p (x - y)) :
    Price p (pivot x - pivot y) := by
  intro i
  fin_cases i
  · exact Price.sub .zero .zero
  · exact Price.sub .zero .zero
  · exact h

lemma Visit.cons {n : ℕ} {f : K → K} {g : K → Fin n → K}
    (h : Visit p f) (k : Visit p g) :
    Visit p (fun t => Matrix.vecCons (f t) (g t)) := by
  apply Visit.pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h
  · exact k.at_ j

lemma Visit.pivot {f : K → K} (h : Visit p f) :
    Visit p (fun t => pivot (f t)) :=
  .cons (.const _) (.cons (.const _) (h.cons (.const _)))

lemma pivot_reads {r : Hy ℝ} (hx : Reads x r) :
    Reads (pivot x) (pivot r) := by
  unfold pivot
  zread [hx]

lemma pivot_τ [ArcTheory] (h : c.Safe P y k) (d : Price p (x - y)) (hp : P.broad < p) :
    Price (p - P.broad) (c.τ (pivot x, 0)) := by
  have o : (pivot y, 0) ∈ P.window y :=
    ⟨show High _ (y - y) by rw [sub_self]; exact .zero, .zero⟩
  have dd : Price p ((pivot x, (0 : K)) - (pivot y, 0)) :=
    (pivot_diff d).pair (Price.sub .zero .zero)
  have e := (h.τ_rate.hol _ o).price_sub_disc
    (fun _ hu => h.τ_price (window_disc o hu)) (dd.high hp) mem_disc_self dd
  rwa [zero_add, h.center_τ, sub_zero] at e

section
variable (h : c.Safe P y k)
include h

lemma bx_pos : 0 < c.bx :=
  lt_of_lt_of_le (by norm_num) h.bx.1

lemma bx_price : ExactPrice 0 c.bx := by
  zprice +sign [h.bx.1, h.bx.2]

lemma bz_pos : 0 < c.bz :=
  lt_of_lt_of_le (by norm_num) h.bz.1

lemma bz_price : ExactPrice 0 c.bz := by
  zprice +sign [h.bz.1, h.bz.2]

lemma Visit.crest {l : K → Launch K} (v : Visit p l) :
    Visit p (fun t => c.crest y (l t)) :=
  (((v.at_ 2).sub (.const y)).div (bx_price h).low).mono (by rw [sub_zero])

lemma pure_of_price_crest (hp : P.Valid) (d : Price 0 (c.crest y l / P.diam)) :
    P.pure y l := by
  unfold Chord.crest at d
  unfold Pattern.pure
  zprice [d, hp.diam, bx_price h]

lemma pivot_slide (l : Launch K) :
    ∃ t z, ∀ s, c.slide t z (l, s) = (pivot (l 2), s) := by
  let z := -(l 1) / c.bz
  refine ⟨-(l 0) - c.q * z, z, fun _ => Prod.ext ?_ rfl⟩
  ext i
  fin_cases i
  · change l 0 + (-(l 0) - c.q * z + c.q * z) = 0
    rw [sub_add_cancel, add_neg_cancel]
  · change l 1 + c.bz * (-(l 1) / c.bz) = 0
    rw [mul_div_cancel₀ _ (bz_pos h).ne', add_neg_cancel]
  · exact add_zero _

end

lemma slide_two (c : Chord K) (a : Coord K) (t z) :
    (c.slide t z a).1 2 = a.1 2 :=
  add_zero _

lemma shift_two (c : Chord K) (l : Launch K) (t z) :
    (l + c.shift t z) 2 = l 2 :=
  add_zero _

lemma crest_shift (c : Chord K) (y : K) (l : Launch K) (t z) :
    c.crest y (l + c.shift t z) = c.crest y l := by
  rw [Chord.crest, Chord.crest, shift_two]

lemma pure_shift (hl : P.pure y l) (c : Chord K) (t z) :
    P.pure y (l + c.shift t z) := by
  rw [Pattern.pure, shift_two]
  exact hl

lemma wavy_slide (ha : P.wavy y a) (c : Chord K) (t z) :
    P.wavy y (c.slide t z a) :=
  ⟨pure_shift ha.1 _ _ _, ha.2⟩

lemma slide_neg (c : Chord K) (a : Coord K) (t z) :
    c.slide (-t) (-z) (c.slide t z a) = a := by
  have e : c.shift (-t) (-z) = -c.shift t z := by
    ext i
    fin_cases i
    · change -t + c.q * -z = -(t + c.q * z)
      rw [mul_neg, neg_add]
    · exact mul_neg _ _
    · exact neg_zero.symm
  simp only [Chord.slide, e, add_neg_cancel_right, Prod.mk.eta]

end

open Ultra ZoomCalc T.Glide DSL
open scoped Matrix

/-! ## Landing

Mirrored pocket chart, and its metric.
-/

section
variable {R : Type} [Field R]

def mirror (e : Bool) (u : Vec R) : Vec R :=
  if e then ![-u 0, -u 1, u 2, -u 3] else u

def land (b : Ann R) (e : Bool) (u : Vec R) : Vec R :=
  b.chart (b.pocket (mirror e u))

end

variable [Zoom]
variable {w p : ℝ} {e : Bool} {b : Ann K} {u : K4}

def mirrorMat (e : Bool) : Mat K :=
  if e then reversal else 1

lemma mirror_vec (e : Bool) (u : K4) : mirror e u = mirrorMat e *ᵥ u := by
  unfold mirror mirrorMat
  split
  · ext i
    rw [reversal, Matrix.mulVec_diagonal]
    fin_cases i
    · exact (neg_one_mul _).symm
    · exact (neg_one_mul _).symm
    · exact (one_mul _).symm
    · exact (neg_one_mul _).symm
  · rw [Matrix.one_mulVec]

lemma mirrorMat_transpose (e : Bool) : (mirrorMat e)ᵀ = mirrorMat e := by
  unfold mirrorMat reversal
  split
  · exact Matrix.diagonal_transpose _
  · exact Matrix.transpose_one

lemma mirrorMat_sq (e : Bool) : mirrorMat e * mirrorMat e = 1 := by
  unfold mirrorMat reversal
  split
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> norm_num
  · exact one_mul _

lemma mirrorMat_price (e : Bool) : Price 0 (mirrorMat e) := by
  unfold mirrorMat reversal
  split
  · have d : Price 0 (![-1, -1, 1, -1] : K4) := by zprice []
    intro i j
    rw [Matrix.diagonal_apply]
    split
    · exact d _
    · exact .zero
  · exact .one

lemma mirror_depth (e : Bool) (u : K4) : mirror e u 2 = u 2 := by
  cases e <;> rfl

lemma mirror_band (hu : u ∈ b.pocketBand) (e : Bool) :
    mirror e u ∈ b.pocketBand := by
  change b.Wide (b.atDepth (mirror e u 2))
  rw [mirror_depth]
  exact hu

lemma Visit.mirror {f : K → K4} (h : Visit p f) (e : Bool) :
    Visit p (fun t => mirror e (f t)) := by
  simp only [mirror_vec]
  refine ⟨h.arc.linear (mirrorMat e).mulVecLin, fun ht => ?_⟩
  rw [← Matrix.mulVec_sub]
  zprice [h.high ht, mirrorMat_price e]

lemma holAt_mirror (e : Bool) (u : K4) : HolAt (mirror e) u :=
  ⟨0, fun _ a d => ((Visit.of_disc a d).mirror e).arc⟩

lemma dif_mirror [ArcTheory] (e : Bool) (u v : K4) :
    difZ (mirror e) u v = mirrorMat e *ᵥ v := by
  have h := (HolAt.id (x := u)).difZ_linear (mirrorMat e).mulVecLin v
  rw [difZ_id] at h
  rw [show mirror e = _ from funext (mirror_vec e)]
  exact h

lemma pos_low {x : K} (h : Pos p x) : Low p x := by
  zprice [h.pos, h.inv]

section
variable (h : b.Regular w)
include h

lemma unit_pos : Pos (2 * w) b.pocketUnit where
  pos := h.pocketUnit_pos
  val := by
    rw [Spine.pocketUnit]
    zprice [h.len.val, pos_low h.a]
  inv := by
    rw [Spine.pocketUnit]
    zprice [pos_low h.len, h.a.val]

lemma red_price : ExactPrice 0 b.red := by
  rw [h.red]
  zprice +sign []

lemma Visit.pocket {f : K → K4} (v : Visit p f) :
    Visit (p - 2 * w) (fun t => b.pocket (f t)) := by
  have m (i) := (v.at_ i).mul_c (unit_pos h).val
  have n (i) := ((v.at_ i).div (pos_low h.a)).mono
      (show p - 2 * w ≤ _ by linarith only [h.width])
  refine .cons ?_ (.cons ?_ (.cons ((Visit.const _).add (n 2)) (.cons (n 3) (.const _))))
  · exact ((m 0).mul_c (red_price h).price).mono (by rw [add_zero, sub_eq_add_neg])
  · exact ((m 1).div (by zprice [] : Low 0 (3 : K))).mono (by rw [sub_zero, sub_eq_add_neg])

lemma arc_land {f : K → K4} (v : Visit p f) (hp : 3 * w ≤ p)
    (hu : f 0 ∈ b.pocketBand) (e : Bool) :
    Arc (fun t => land b e (f t)) :=
  let vf := ((v.mirror e).pocket h).mono (show w ≤ _ by linarith only [hp])
  h.chart_reg.hol _ (show b.pocket (mirror e (f 0)) ∈ b.band from mirror_band hu e)
    vf.arc (fun _ => vf.high)

lemma unit_reads {r : Hy (Ann ℝ)} (l : b.Link r) :
    Reads b.pocketUnit r.pocketUnit :=
  l.len.div l.a h.a.pos.ne'

attribute [local zread] choose_reads

lemma land_reads {r : Hy (Ann ℝ)} (l : b.Link r) {v : Hy (Vec ℝ)} {d : Hy Bool}
    (hu : u ∈ b.pocketBand) (he : Reads e d) (hv : Reads u v) :
    Reads (land b e u) (land r d v) := by
  have hm : Reads (mirror e u) (mirror d v) := by
    unfold mirror
    zread [he, hv]
  exact l.chart (show b.pocket (mirror e u) ∈ b.band from mirror_band hu e)
    (show Reads _ (r.pocket (mirror d v)) from by
      unfold Ann.pocket Ann.atDepth
      zread [hm, unit_reads h l, l.red, l.pdag, l.a]
      · norm_num
      all_goals exact h.a.pos.ne')

variable [ArcTheory]

lemma holAt_pocketChart (hu : u ∈ b.pocketBand) : HolAt b.pocketChart u := by
  have a : HolAt b.pocket u :=
    ⟨0, fun _ g d => ((Visit.of_disc g d).pocket h).arc⟩
  have d : HolAt b.chart (b.pocket u) := ⟨_, h.chart_reg.hol (b.pocket u) hu⟩
  exact d.comp a

lemma holAt_land (hu : u ∈ b.pocketBand) (e : Bool) :
    HolAt (land b e) u :=
  (holAt_pocketChart h (mirror_band hu e)).comp (holAt_mirror e u)

lemma jac_land (hu : u ∈ b.pocketBand) (e : Bool) :
    T.Glide.jac (land b e) u =
      T.Glide.jac b.pocketChart (mirror e u) * mirrorMat e := by
  ext i j
  have a := holAt_pocketChart h (mirror_band hu e)
  have g := holAt_land h hu e
  change difZ (fun x => land b e x i) u (Pi.single j 1) = _
  rw [g.difZ_apply]
  change difZ (fun x => b.pocketChart (mirror e x)) _ _ _ = _
  rw [a.difZ_comp (holAt_mirror e u), dif_mat a, dif_mirror, Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_single_one]
  rfl

lemma jac_land_price (hu : u ∈ b.pocketBand) (e : Bool) :
    Price (-(2 * w)) (T.Glide.jac (land b e) u) := by
  have v : Price (-(2 * w)) (T.Glide.jac b.pocketChart (mirror e u)) := by
    intro i j
    zprice +sign [(unit_pos h).val, h.pocket_jac (mirror_band hu e) i j]
  rw [jac_land h hu]
  zprice [v, mirrorMat_price e]

variable [PocketTheory]

omit [ArcTheory] in
lemma mirror_metric (hu : u ∈ b.pocketBand) (e : Bool) :
    b.gPocket (mirror e u) = mirrorMat e * b.gPocket u * mirrorMat e := by
  cases e
  · simp [mirror, mirrorMat]
  · exact h.pocket_flip_metric hu

lemma land_pull (hu : u ∈ b.pocketBand) (e : Bool) :
    b.gPocket u = (b.pocketUnit ^ 2)⁻¹ • T.Glide.pull b.gCart (land b e) u := by
  have E : b.gPocket u = mirrorMat e * b.gPocket (mirror e u) * mirrorMat e := by
    rw [mirror_metric h hu, ← mul_assoc, ← mul_assoc, mirrorMat_sq, one_mul,
      mul_assoc, mirrorMat_sq, mul_one]
  rw [E, h.pocket_pull (mirror_band hu e), Matrix.mul_smul, Matrix.smul_mul]
  rw [T.Glide.pull, T.Glide.pull, jac_land h hu, Matrix.transpose_mul,
    mirrorMat_transpose]
  simp only [mul_assoc]
  rfl

lemma jac_land_inverse (hu : u ∈ b.pocketBand) (hd : (b.gPocket u).det ≠ 0) (e : Bool) :
    ∃ L, L * T.Glide.jac (land b e) u = 1 ∧ Price (-(8 * w)) L := by
  let J := T.Glide.jac (land b e) u
  let G := b.gCart (land b e u)
  let T := (b.pocketUnit ^ 2)⁻¹
  refine ⟨(b.gPocket u)⁻¹ * (T • (Jᵀ * G)), ?_, ?_⟩
  · rw [mul_assoc, Matrix.smul_mul]
    have eq : b.gPocket u = T • (Jᵀ * G * J) :=
      land_pull h hu e
    rw [← eq]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  · have jt : Price (-(2 * w)) Jᵀ := fun i j => jac_land_price h hu e j i
    have g : Price (-w) G := h.cart_reg.val _
      (h.toCharted.into (show b.pocket (mirror e u) ∈ b.band from mirror_band hu e))
      _ mem_disc_self
    have i := h.pocket_inv_reg.val _ hu _ mem_disc_self
    have t : Price (-(4 * w)) T := by unfold T; zprice [pos_low (unit_pos h)]
    zprice [i, jt, g, t]

end

def sign (e : Bool) : K := if e then -1 else 1

lemma mirror_time (e : Bool) (u : K4) : mirror e u 0 = sign e * u 0 := by
  cases e
  · exact (one_mul _).symm
  · exact (neg_one_mul _).symm

lemma mirror_slide (e : Bool) (u : K4) (t z) :
    mirror e (slide t z u) = slide (sign e * t) (sign e * z) (mirror e u) := by
  cases e
  · simp only [mirror, sign, Bool.false_eq_true, ↓reduceIte, one_mul]
  · simp only [sign, ↓reduceIte, neg_one_mul]
    ext i
    fin_cases i
    · exact neg_add _ _
    · exact neg_add _ _
    · rfl
    · exact (congrArg Neg.neg (add_zero _)).trans (add_zero _).symm

lemma pocket_slide (b : Ann K) (u : K4) (t z) :
    b.pocket (slide t z u) =
      slide (t * b.pocketUnit * b.red) (z * b.pocketUnit / 3) (b.pocket u) := by
  ext i
  fin_cases i
  · change (u 0 + t) * _ * _ = _
    rw [add_mul, add_mul]
    rfl
  · change (u 1 + z) * _ / _ = _
    rw [add_mul, add_div]
    rfl
  · exact (congrArg b.atDepth (add_zero _)).trans (add_zero _).symm
  · exact (congrArg (· / b.a) (add_zero _)).trans (add_zero _).symm

section
variable (h : b.Regular w)
include h

lemma land_slide (hu : u ∈ b.pocketBand) (e : Bool) (t z) :
    land b e (slide t z u) =
      AxK.shiftT (sign e * t * b.pocketUnit * b.red)
        (AxK.rot (sign e * z * b.pocketUnit / 3) (land b e u)) := by
  rw [land, mirror_slide, pocket_slide, h.chart_slide]
  · rfl
  · exact mirror_band hu e

lemma land_time (hu : u ∈ b.pocketBand) (e : Bool) :
    land b e u 0 = sign e * u 0 * b.pocketUnit * b.red := by
  rw [land, h.time, ← mirror_time]
  · rfl
  · exact mirror_band hu e

lemma land_true (hu : u ∈ b.pocketBand) :
    land b true u = AxK.rev (land b false u) :=
  h.pocket_flip hu

omit h in
lemma rev_twice (u : K4) : AxK.rev (AxK.rev u) = u := by
  ext i
  fin_cases i
  · exact neg_neg _
  · rfl
  · exact neg_neg _
  · exact neg_neg _

lemma land_flip (hu : u ∈ b.pocketBand) {d : Bool} (hd : e ≠ d) :
    land b d u = AxK.rev (land b e u) := by
  cases e <;> cases d
  · exact (hd rfl).elim
  · exact land_true h hu
  · rw [land_true h hu, rev_twice]
  · exact (hd rfl).elim

lemma land_tube (hu : u ∈ b.pocketBand) (e : Bool) :
    land b e u ∈ b.tube :=
  h.toCharted.into (show b.pocket (mirror e u) ∈ b.band from mirror_band hu e)

lemma land_eq {v : K4} (hu : u ∈ b.pocketBand) (hv : v ∈ b.pocketBand) (e : Bool) :
    land b e u = land b e v ↔
      u 0 = v 0 ∧ Turn ((u 1 - v 1) * b.pocketUnit / 3) ∧
      u 2 = v 2 ∧ Turn ((u 3 - v 3) / b.a) := by
  have er : land b e u = land b e v ↔ land b false u = land b false v := by
    cases e
    · rfl
    · rw [land_true h hu, land_true h hv]
      exact (Function.LeftInverse.injective rev_twice).eq_iff
  rw [er]
  change b.chart (b.pocket u) = b.chart (b.pocket v) ↔ _
  rw [h.chart_eq (show b.pocket u ∈ b.band from hu) (show b.pocket v ∈ b.band from hv)]
  rw [Deck, Pi.sub_apply, sub_eq_zero, Pi.sub_apply, Pi.sub_apply, sub_eq_zero, Pi.sub_apply]
  have ht : b.pocket u 0 = b.pocket v 0 ↔ u 0 = v 0 := by
    change u 0 * _ * _ = v 0 * _ * _ ↔ _
    rw [mul_left_inj' h.red_pos.ne', mul_left_inj' h.pocketUnit_pos.ne']
  have hd : b.pocket u 2 = b.pocket v 2 ↔ u 2 = v 2 := by
    change _ + u 2 / _ = _ + v 2 / _ ↔ _
    rw [add_right_inj, div_left_inj' h.a.pos.ne']
  rw [ht, hd, sub_mul, sub_div, sub_div]
  rfl

lemma land_deck (hu : u ∈ b.pocketBand) (e : Bool) {z} (hz : Turn (z * b.pocketUnit / 3)) :
    land b e (slide 0 z u) = land b e u := by
  have hu' : slide 0 z u ∈ b.pocketBand := by
    change b.Wide (b.atDepth (u 2 + 0))
    rw [add_zero]
    exact hu
  refine (land_eq h hu' hu e).mpr ⟨add_zero _, ?_, add_zero _, ?_⟩
  · change Turn ((u 1 + z - u 1) * _ / _)
    rwa [add_sub_cancel_left]
  · change Turn ((u 3 + 0 - u 3) / _)
    rw [add_sub_cancel_left, zero_div, Turn, zero_div]
    exact IntK.zero

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs

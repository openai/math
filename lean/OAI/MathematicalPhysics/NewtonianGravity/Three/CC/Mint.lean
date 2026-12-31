module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.MacroCore
import OAI.MathematicalPhysics.NewtonianGravity.Three.Synth.Deep
import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.NCReal
import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Exec
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact

/-!
# Exact pulse synthesis

Reduce the token-level minting contract to synthesis with signed pulse words.
The words are easy to index, and also permit predicting the lift of
every prefix in NC. A word is made conditional at the very end, when
producing tokens.

`Task` bundles synthesis requests. Exactness and geometric validity
are required only eventually as shift increases. When the shape is
linear or constant we force exponent ≥ 6·shift; this is no restriction
for actual enabled calls. Hence all requests here are realizable.

Apply the algebra of Deep. Starting from unit-scale pulses,
use quarter turns to get the desired axes, then shallow squeezes
to get coarse root shears; then the deep synthesis.

Control validity radii in move units. For non-translating words we can
accommodate arbitrarily many units on input and get a constant factor
growth on output: this property is stable under fixed-length composition.
Even a squeeze and inverse squeeze enclosing a shear qualify as such a
block: crudely bound its expense in radius by 2·4^h (h the squeeze
height), then sharpen using the exact formula at the endpoint.

For translating or central synthesis, interleave unit translations with
already synthesized root shears. Here we have stringent radius limits
and just a few steps. All radii are checked explicitly.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Mint

open Filter NC CB Macro Rev

variable {d R : ℕ}

abbrev Letter (d : ℕ) := Pulse d × Bool
abbrev Word (d : ℕ) := List (Letter d)

def fire (f : Format) (l : Letter d) : Lift d ℂ := l.1.act f l.2

def play (f : Format) (w : Word d) : Lift d ℂ := (w.reverse.map (fire f)).prod

@[simp] theorem play_nil (f : Format) : play (d := d) f [] = 1 := rfl

theorem play_append (f : Format) (v w : Word d) :
    play f (v ++ w) = play f w * play f v := by
  rw [play, List.reverse_append, List.map_append, List.prod_append, play, play]

@[simp] theorem play_singleton (f : Format) (l : Letter d) : play f [l] = fire f l :=
  mul_one _

theorem play_cons (f : Format) (l : Letter d) (w : Word d) :
    play f (l :: w) = play f w * fire f l := by
  simpa using play_append f [l] w

/-- All cuts within the envelope and each pulse geometrically valid. -/
def Travel (f : Format) : Word d → Pairs d ℂ → Prop
  | [], z => ‖z‖ ≤ f.eps
  | l :: w, z => ‖z‖ ≤ f.eps ∧
      (l.1.Small f z ∧ l.1.Small f ((fire f l).f z)) ∧
      Travel f w ((fire f l).f z)

namespace Travel

variable {f : Format} {v w : Word d} {z : Pairs d ℂ}

theorem append (h : Travel f v z) (g : Travel f w ((play f v).f z)) :
    Travel f (v ++ w) z := by
  induction v generalizing z with
  | nil => exact g
  | cons l v ih =>
    obtain ⟨a, b, c⟩ := h
    rw [play_cons] at g
    exact ⟨a, b, ih c g⟩

theorem after (h : Travel f (v ++ w) z) : Travel f w ((play f v).f z) := by
  induction v generalizing z with
  | nil => exact h
  | cons l v ih =>
    obtain ⟨_, _, c⟩ := h
    rw [play_cons]
    exact ih c

theorem le (h : Travel f w z) : ‖z‖ ≤ f.eps := by
  cases w with
  | nil => exact h
  | cons => exact h.1

theorem drop (h : Travel f w z) (i : ℕ) :
    Travel f (w.drop i) ((play f (w.take i)).f z) :=
  after (by rwa [List.take_append_drop])

end Travel

/-! ## Tasks -/

structure Task (d R : ℕ) where
  shift : ℕ
  tag : Shape d × Bool
  p : ℕ
  bound : p ≤ R * shift

def fmt (s : ℕ) : Format := ⟨0, s, 0⟩
abbrev Task.f (t : Task d R) := fmt t.shift

def goal (a : Shape d × Bool) (t : Task d R) : Lift d ℂ :=
  a.1.lift (coin a.2 (if a.1.degree < 2 then max t.p (6 * t.shift) else t.p))

abbrev eventuallyTask (d R : ℕ) : Filter (Task d R) := comap Task.shift atTop

variable {α : Type}

structure Ready (C : Ctx α) (t : α → Task d R) : Prop where
  shift : Runs .nc C (fun a => (t a).shift)
  poly : C.Poly (fun a => (t a).shift)
  tag : Runs .nc C (fun a => (t a).tag)
  p : Runs .nc C (fun a => (t a).p)

theorem Ready.lift {C : Ctx α} {t : α → Task d R} (h : Ready C t)
    {β : Type} {D : Ctx β} {k : β → α} (e : Ext C D k) :
    Ready D (fun b => t (k b)) :=
  ⟨h.shift.lift e, e.poly h.poly, h.tag.lift e, h.p.lift e⟩

def Quick {X : Type} [Encode X] (x : Task d R → X) : Prop :=
  ∀ {α : Type} {C : Ctx α} {t}, Ready C t → Runs .nc C (fun a => x (t a))

structure Easy (w : Task d R → Word d) : Prop where
  cost : ∃ c : ℕ, ∀ t, (w t).length ≤ c * (t.shift + 1)
  index {α : Type} {C : Ctx α} {t} (h : Ready C t) : Index .nc C (fun a => w (t a))
  predict {α : Type} {C : Ctx α} {t} (h : Ready C t) {i : α → ℕ} (hi : Runs .nc C i) :
    RunsLift .nc C (fun a => play (t a).f ((w (t a)).take (i a)))

/-! ## Conditional implementation -/

def run (en : Wire) (w : Word d) : Plan d :=
  w.map (fun l => .pulse l.1 l.2 en)

@[simp] theorem run_length (en : Wire) (w : Word d) : (run en w).length = w.length :=
  List.length_map _

theorem index_run {C : Ctx α} {en : α → Wire} {w : α → Word d}
    (he : Runs .nc C en) (hw : Index .nc C w) :
    Index .nc C (fun a => run (en a) (w a)) :=
  hw.map (fun e _ hl _ => Token.runs_pulse hl.fst hl.snd (he.lift e))

def trace (f : Format) (en : Wire) (m : ℕ) (w : Word d) : Tape d where
  state i := ⟨m, if en.read m then play (fmt f.shift) (w.take i) else 1⟩
  wit _ := 0

theorem trace_valid {f : Format} {en : Wire} {m : ℕ} {w : Word d}
    {dom : Set (Pairs d ℂ)} {F : Lift d ℂ} (fit : en.Fits f.width) (mem : m.size ≤ f.width)
    (trav : ∀ z ∈ dom, Travel (fmt f.shift) w z)
    (out : (if en.read m then play (fmt f.shift) w else 1) = F) :
    Valid f (run en w) dom ⟨m, 1⟩ ⟨m, F⟩ (trace f en m w) := by
  let s := fun i => (trace f en m w).state i
  have ok (i z) (hz : z ∈ dom) : ‖(s i).pose.f z‖ ≤ f.eps := by
    simp only [s, trace]
    split
    · exact ((trav z hz).drop i).le
    · exact (trav z hz).le
  constructor
  · simp [trace]
  · simp only [trace, run_length, List.take_length, out]
  · exact fun i _ => ⟨mem, ok i⟩
  intro i hi
  have hw : i < w.length := by simpa using hi
  simp only [run, List.getElem_map]
  let t := Token.pulse w[i].1 w[i].2 en
  have pose : t.act f m * (s i).pose = (s (i + 1)).pose := by
    simp only [t, Token.act, s, trace]
    cases en.read m with
    | false => exact one_mul _
    | true =>
      rw [List.take_add_one, List.getElem?_eq_getElem hw, Option.toList_some,
        play_append, play_singleton]
      rfl
  refine ⟨fit, ?_, rfl, pose, fun _ => rfl⟩
  intro z hz
  change t.Valid f m 0 ((s i).pose.f z)
  refine ⟨ok i z hz, ?_, ?_⟩
  · have := ok (i + 1) z hz
    rw [← pose] at this
    exact this
  · intro hen
    simp only [t, Token.act, s, trace, hen]
    have := (trav z hz).drop i
    rw [List.drop_eq_getElem_cons hw] at this
    exact this.2.1

theorem exec_raw {m : Mode} {C : Ctx α} {f : α → Format} {en : α → Wire}
    {mem : α → ℕ} {t : α → Task d R} {w : Task d R → Word d}
    {dom : α → Set (Pairs d ℂ)} {F : α → Lift d ℂ}
    (he : Runs .nc C en) (hm : Runs m C mem) (ht : Ready C t)
    (shift : ∀ a, (t a).shift = (f a).shift) (easy : Easy w)
    (ok : ∀ᶠ a in C.l, (en a).Fits (f a).width ∧ (mem a).size ≤ (f a).width ∧
      (∀ z ∈ dom a, Travel (t a).f (w (t a)) z) ∧
      (if (en a).read (mem a) then play (t a).f (w (t a)) else 1) = F a) :
    Exec m C f (fun a => run (en a) (w (t a))) dom
      (fun a => ⟨mem a, 1⟩) (fun a => ⟨mem a, F a⟩) := by
  refine ⟨fun a => trace (f a) (en a) (mem a) (w (t a)),
    ?_, (index_run he (easy.index ht)).length, ?_, fun _ _ _ _ => .const _⟩
  · filter_upwards [ok] with a ha
    simp only [Task.f, shift] at ha
    exact trace_valid ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  · intro β D k e i hi _
    refine ⟨hm.lift e, RunsLift.ite
      (((Wire.runs_read he.up hm).lift e).eq (.const true)) ?_ .one⟩
    have h := easy.predict (ht.lift e) hi
    simp only [Task.f, shift] at h
    exact h.up

def request (R shift : ℕ) (s : Shape d) (neg : Bool) (depth : ℕ) : Task d R :=
  ⟨shift, (s, neg), min depth (R * shift), min_le_right ..⟩

theorem ready_request (R) {C : Ctx α} {shift : α → ℕ} {s : α → Shape d}
    {neg : α → Bool} {depth : α → ℕ} (r : Runs .nc C shift) (p : C.Poly shift)
    (rs : Runs .nc C s) (rn : Runs .nc C neg) (rd : Runs .nc C depth) :
    Ready C (fun a => request R (shift a) (s a) (neg a) (depth a)) :=
  ⟨r, p, rs.pair rn, by simp only [request]; nc⟩

/-- Sufficient to produce the signed pulse words. -/
theorem compile {w : Task d R → Word d} (easy : Easy w)
    (good : ∀ᶠ t in eventuallyTask d R,
      play t.f (w t) = goal t.tag t ∧ ∀ z, ‖z‖ ≤ t.f.unit → Travel t.f (w t) z) :
    Nonempty (Mint d R) := by
  obtain ⟨start, h⟩ := eventually_atTop.1 (eventually_comap.1 good)
  obtain ⟨cost, hc⟩ := easy.cost
  let plan := fun shift s neg depth en =>
    fit (cost * (shift + 1)) .skip (run en (w (request R shift s neg depth)))
  refine ⟨cost, start, plan, fun _ _ _ _ _ => length_fit .., ?_, ?_⟩
  · intro _ _ _ _ _ _ _ r p rs rn rd re
    exact (index_run re (easy.index (ready_request R r p rs rn rd))).fit
      ((Runs.const cost).mul (r.add (.const 1))) (.const _)
  · intro α m C f s neg depth en mem rf p rs rn rd re rm ok
    have r := Format.runs_shift rf
    refine (exec_raw re rm (ready_request R r p rs rn rd) (fun _ => rfl) easy ?_).pad
      ((Runs.const cost).mul (r.add (.const 1))) ?_
    · filter_upwards [ok] with a ha
      obtain ⟨hs, he, hw, hd, hlo⟩ := ha
      obtain ⟨eq, trav⟩ := h _ hs (request R (f a).shift (s a) (neg a) (depth a)) rfl
      refine ⟨he, hw, ?_, ?_⟩
      · intro z hz
        exact trav z ((show ‖z‖ ≤ (f a).unit ^ 3 from hz).trans
          (pow_le_of_le_one (f a).unit_pos.le ((f a).unit_le.trans (f a).eps_le_one) (by decide)))
      · rw [eq]
        split
        · rename_i he
          simp only [goal, request, min_eq_left hd]
          split
          · rename_i hdg
            rw [max_eq_left (hlo he hdg)]
          · rfl
        · exact (Shape.lift_zero _).symm
    · exact Eventually.of_forall fun a => (run_length ..).le.trans (hc _)

/-! ## Easy words -/

namespace Easy

variable {v w : Task d R → Word d}

theorem nil : Easy (R := R) (d := d) (fun _ => []) where
  cost := ⟨0, fun _ => Nat.zero_le _⟩
  index _ := .const _
  predict _ _ _ := by
    simp only [List.take_nil, play_nil]
    exact .one

theorem append (h : Easy v) (g : Easy w) :
    Easy (fun t => v t ++ w t) where
  cost := by
    obtain ⟨a, ha⟩ := h.cost
    obtain ⟨b, hb⟩ := g.cost
    refine ⟨a + b, fun t => ?_⟩
    rw [List.length_append, add_mul]
    exact Nat.add_le_add (ha t) (hb t)
  index ht := (h.index ht).append (g.index ht)
  predict ht _ hi := by
    simp only [List.take_append, play_append]
    exact (g.predict ht (hi.sub (h.index ht).length)).mul (h.predict ht hi)

theorem ite {q : Task d R → Prop} [DecidablePred q] (hq : Quick q) (h : Easy v) (g : Easy w) :
    Easy (fun t => if q t then v t else w t) where
  cost := by
    obtain ⟨a, ha⟩ := h.cost
    obtain ⟨b, hb⟩ := g.cost
    refine ⟨max a b, fun t => ?_⟩
    split
    · exact (ha t).trans (Nat.mul_le_mul_right _ (le_max_left ..))
    · exact (hb t).trans (Nat.mul_le_mul_right _ (le_max_right ..))
  index ht := .ite (hq ht) (h.index ht) (g.index ht)
  predict ht _ hi :=
    (RunsLift.ite (hq ht) (h.predict ht hi) (g.predict ht hi)).congr
      (Eventually.of_forall fun _ => by beta_reduce; split <;> rfl)

theorem single (l : Letter d) : Easy (R := R) (fun _ => [l]) where
  cost := ⟨1, fun t => by rw [one_mul]; exact Nat.succ_pos _⟩
  index _ := .const _
  predict := by
    intro α C t ht i hi
    have rf : Runs .nc C (fun a => (t a).f) := Format.runs_mk (.const _) ht.shift (.const _)
    have h : RunsLift .nc C (fun a => fire (t a).f l) :=
      Pulse.runs_act (.const _) rf (.const _) ht.poly
    refine (RunsLift.ite (hi.eq (.const 0)) .one h).congr (Eventually.of_forall fun a => ?_)
    beta_reduce
    cases i a <;> simp

end Easy

/-- Single doubling factor with direction. -/
def factor (n : Bool) : ℂˣ := bif n then twoU⁻¹ else twoU

@[simp] theorem factor_not (n) : factor (!n) = (factor n)⁻¹ := by cases n <;> simp [factor]

theorem fire_double (f : Format) (i : Fin d) (n) :
    fire f (.double i, n) = Lift.linear (Sp.squeeze i (factor n)) := by
  cases n
  · rfl
  · rw [show factor true = twoU⁻¹ from rfl, Sp.squeeze_inv, map_inv]
    rfl

theorem play_doubles (f : Format) (i : Fin d) (n) (k : ℕ) :
    play f (List.replicate k (.double i, n)) = Lift.linear (Sp.squeeze i (factor n ^ k)) := by
  induction k with
  | zero => rw [List.replicate_zero, play_nil, pow_zero, Sp.squeeze_one, map_one]
  | succ k ih =>
    rw [List.replicate_succ, play_cons, ih, fire_double, pow_succ, Sp.squeeze_mul, map_mul]

theorem Easy.doubles (x : Fin d) (n) {k : Task d R → ℕ} (hk : Quick k) (le : ∀ t, k t ≤ t.shift) :
    Easy (fun t => List.replicate (k t) (.double x, n)) where
  cost := ⟨1, fun t => by rw [List.length_replicate, one_mul]; exact (le t).trans (Nat.le_succ _)⟩
  index ht := .replicate (hk ht) (.const _)
  predict ht i hi := by
    simp only [List.take_replicate, play_doubles]
    refine RunsLift.linear (.squeeze (.const _) (.pow ?_ (hi.minNat (hk ht))
      (ht.poly.mono (Eventually.of_forall fun _ => (min_le_right ..).trans (le _)))))
    cases n
    · exact runs_twoU
    · exact runs_twoU.inv

/-! ## Radius-sensitive synthesis -/

variable {A B C : Task d R → ℕ}

/-- Radius counted in move units. -/
def rad (f : Format) (a : ℕ) : ℝ := a * f.unit

theorem rad_mono {a b} (h : a ≤ b) (f : Format) : rad f a ≤ rad f b :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) f.unit_pos.le

theorem rad_mul (f : Format) (a b) : rad f (a * b) = a * rad f b := by
  rw [rad, rad, Nat.cast_mul, mul_assoc]

@[simp] theorem rad_one (f : Format) : rad f 1 = f.unit := by
  rw [rad, Nat.cast_one, one_mul]

theorem rad_eps (f : Format) : rad f (2 ^ f.shift) = f.eps := by
  rw [rad, f.unit_eq, Format.eps, Nat.cast_pow, Nat.cast_ofNat, sq,
    mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

def Safe (A : Task d R → ℕ) : Prop :=
  ∀ᶠ t in eventuallyTask d R, rad t.f (A t) ≤ t.f.eps

theorem Safe.smaller (h : Safe B) (le : ∀ t, A t ≤ B t) : Safe A :=
  h.mono fun t ht => (rad_mono (le t) _).trans ht

theorem Safe.of_double (h : Safe (fun t => 2 * A t)) : Safe A :=
  h.smaller fun t => Nat.le_mul_of_pos_left _ (by decide)

theorem large (n) : ∀ᶠ t in eventuallyTask d R, n ≤ t.shift :=
  tendsto_comap.eventually (eventually_ge_atTop n)

theorem safe_of_le (h : ∀ᶠ t in eventuallyTask d R, A t ≤ 2 ^ t.shift) : Safe A :=
  h.mono fun _ ht => (rad_mono ht _).trans (rad_eps _).le

theorem Safe.const (n) : Safe (d := d) (R := R) (fun _ => n) :=
  safe_of_le ((large n).mono fun _ h => h.trans (Nat.lt_two_pow_self.le))

/-- Synthesize F, with geometric validity and output radius B
for inputs of radius A. -/
def Reach (A B : Task d R → ℕ) (F : Task d R → Lift d ℂ) : Prop :=
  ∃ w, Easy w ∧ ∀ᶠ t in eventuallyTask d R, play t.f (w t) = F t ∧
    ∀ z, ‖z‖ ≤ rad t.f (A t) → Travel t.f (w t) z ∧ ‖(F t).f z‖ ≤ rad t.f (B t)

variable {F G : Task d R → Lift d ℂ}

namespace Reach

theorem congr (h : Reach A B F) (e : ∀ t, F t = G t) : Reach A B G :=
  funext e ▸ h

theorem larger (h : Reach A B F) (e : ∀ t, B t ≤ C t) : Reach A C F := by
  obtain ⟨w, c, h⟩ := h
  refine ⟨w, c, h.mono fun t ht => ⟨ht.1, fun z hz => ?_⟩⟩
  obtain ⟨a, b⟩ := ht.2 z hz
  exact ⟨a, b.trans (rad_mono (e t) _)⟩

/-- Improve using exact endpoint. -/
theorem sharpen (h : Reach A B F)
    (e : ∀ᶠ t in eventuallyTask d R, ∀ z, ‖z‖ ≤ rad t.f (A t) → ‖(F t).f z‖ ≤ rad t.f (C t)) :
    Reach A C F := by
  obtain ⟨w, c, h⟩ := h
  exact ⟨w, c, (h.and e).mono fun _ ⟨ht, he⟩ => ⟨ht.1, fun z hz => ⟨(ht.2 z hz).1, he z hz⟩⟩⟩

theorem one (h : Safe A) : Reach A A (fun _ => 1) :=
  ⟨_, Easy.nil, h.mono fun _ ht => ⟨rfl, fun _ hz => ⟨hz.trans ht, hz⟩⟩⟩

theorem mul (h : Reach B C F) (g : Reach A B G) :
    Reach A C (fun t => F t * G t) := by
  obtain ⟨v, c, h⟩ := h
  obtain ⟨w, b, g⟩ := g
  refine ⟨_, b.append c, ?_⟩
  filter_upwards [h, g] with t hf hg
  refine ⟨by rw [play_append, hf.1, hg.1], fun z hz => ?_⟩
  obtain ⟨pw, bw⟩ := hg.2 z hz
  obtain ⟨pv, bv⟩ := hf.2 _ bw
  exact ⟨pw.append (by rwa [hg.1]), bv⟩

theorem ite {q : Task d R → Prop} [DecidablePred q] (hq : Quick q)
    (h : Reach A B F) (g : Reach A B G) :
    Reach A B (fun t => if q t then F t else G t) := by
  obtain ⟨v, c, h⟩ := h
  obtain ⟨w, b, g⟩ := g
  refine ⟨_, Easy.ite hq c b, ?_⟩
  filter_upwards [h, g] with t hf hg
  split
  · exact hf
  · exact hg

theorem single (hA : Safe A) (hB : Safe B) (l : Letter d)
    (e : ∀ᶠ t in eventuallyTask d R, fire t.f l = F t ∧
      ∀ z, ‖z‖ ≤ rad t.f (A t) →
        (l.1.Small t.f z ∧ l.1.Small t.f ((F t).f z)) ∧ ‖(F t).f z‖ ≤ rad t.f (B t)) :
    Reach A B F := by
  refine ⟨_, Easy.single l, ?_⟩
  filter_upwards [hA, hB, e] with t ha hb he
  refine ⟨by rw [play_singleton, he.1], fun z hz => ?_⟩
  obtain ⟨a, b⟩ := he.2 z hz
  rw [Travel, he.1]
  exact ⟨⟨hz.trans ha, a, b.trans hb⟩, b⟩

end Reach

open Synth

abbrev Can (a b : ℕ) (F : Task d R → Lift d ℂ) := Reach (fun _ => a) (fun _ => b) F

/-- Available for any fixed number of move units as input radius,
with some fixed number of units as output radius.
Closed under composition. -/
def stock (d R : ℕ) : Supply (Task d R) d ℂ where
  has F := ∀ a, ∃ b, Can a b F
  one a := ⟨a, Reach.one (.const a)⟩
  mul h g a := by
    obtain ⟨b, g⟩ := g a
    obtain ⟨c, h⟩ := h b
    exact ⟨c, h.mul g⟩

theorem Quick.tests {x : Task d R → ℕ} (h : Quick x) : (stock d R).Tests x := by
  intro n F G hF hG a
  obtain ⟨b, f⟩ := hF a
  obtain ⟨c, g⟩ := hG a
  exact ⟨max b c, Reach.ite (fun ht => (h ht).eq (.const n))
    (f.larger (fun _ => le_max_left ..)) (g.larger (fun _ => le_max_right ..))⟩

theorem of_can (h : ∀ tag, Can (d := d) (R := R) 1 100 (goal tag)) :
    Nonempty (Mint d R) := by
  obtain ⟨w, c, g⟩ : Can (d := d) (R := R) 1 100 (fun t => goal t.tag t) :=
    dispatch Task.tag
      (fun tag _ _ => Reach.ite (fun ht => ht.tag.eq (.const tag)))
      Finset.univ (fun _ => Finset.mem_univ _) (.ct, false) goal h
  exact compile c (g.mono fun _ ht => ⟨ht.1, fun z hz => (ht.2 z (by rwa [rad_one])).1⟩)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Mint

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Mint

open Filter NC CB Synth Shape Lift

variable {d R : ℕ} {A B : Task d R → ℕ}

/-! ## Quarter turns -/

section

variable (i : Fin d) (z : Pairs d ℂ)

theorem back_p : (Sp.turn i)⁻¹ z (.inr i) = z (.inl i) := by
  rw [← Sp.turn_q i ((Sp.turn i)⁻¹ z), Sp.apply_inv_apply]

theorem norm_turn : ‖Sp.turn i z‖ = ‖z‖ := by
  have h (x : Axis d) :
      ‖Sp.turn i z x‖ ≤ ‖z‖ ∧ ‖z x‖ ≤ ‖Sp.turn i z‖ := by
    by_cases e : x.pair = i
    · subst i
      cases x with
      | inl j =>
        constructor
        · rw [Axis.pair_inl, Sp.turn_q]
          exact norm_le_pi_norm ..
        · rw [← norm_neg, ← Sp.turn_p]
          exact norm_le_pi_norm ..
      | inr j =>
        constructor
        · rw [Axis.pair_inr, Sp.turn_p, norm_neg]
          exact norm_le_pi_norm ..
        · rw [← Sp.turn_q j z]
          exact norm_le_pi_norm ..
    · constructor
      · rw [Sp.turn_off _ _ _ e]
        exact norm_le_pi_norm ..
      · rw [← Sp.turn_off _ z _ e]
        exact norm_le_pi_norm ..
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => (h x).1)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => (h x).2)

end

/-- Free change of frame at any safe radius. -/
def Free (P : Sp d ℂ) : Prop :=
  ∀ ⦃R : ℕ⦄ ⦃A : Task d R → ℕ⦄, Safe A →
    Reach A A (fun _ => linear P) ∧ Reach A A (fun _ => (linear P)⁻¹)

namespace Free

variable {P Q : Sp d ℂ}

theorem one : Free (1 : Sp d ℂ) := by
  intro R A h
  rw [map_one, inv_one]
  exact ⟨Reach.one h, Reach.one h⟩

theorem mul (p : Free P) (q : Free Q) : Free (P * Q) := by
  intro R A h
  rw [map_mul, mul_inv_rev]
  exact ⟨(p h).1.mul (q h).1, (q h).2.mul (p h).2⟩

theorem inv (p : Free P) : Free P⁻¹ := by
  intro R A h
  rw [map_inv, inv_inv]
  exact (p h).symm

theorem turn (i : Fin d) : Free (Sp.turn i) := by
  intro R A h
  constructor
  · refine Reach.single h h (.turn i, false) (Eventually.of_forall fun _ =>
      ⟨rfl, fun z hz => ⟨⟨trivial, trivial⟩, ?_⟩⟩)
    rwa [f_linear, norm_turn]
  · refine Reach.single h h (.turn i, true) (Eventually.of_forall fun _ =>
      ⟨rfl, fun z hz => ⟨⟨trivial, trivial⟩, ?_⟩⟩)
    rwa [← map_inv, f_linear, ← norm_turn i, Sp.apply_inv_apply]

theorem conj (p : Free P) (ha : Safe A) (hb : Safe B) {F} (r : Reach A B F) :
    Reach A B (fun t => (linear P)⁻¹ * F t * linear P) :=
  ((p hb).2.mul r).mul (p ha).1

theorem aim_q (x : Axis d) :
    ∃ P : Sp d ℂ, Free P ∧ ∀ z, P z (.inl x.pair) = 1 * z x := by
  cases x with
  | inl => exact ⟨1, one, fun z => (one_mul _).symm⟩
  | inr i => exact ⟨_, turn i, fun z => by rw [Axis.pair_inr, Sp.turn_q, one_mul]⟩

theorem aim_p (x : Axis d) :
    ∃ P : Sp d ℂ, Free P ∧ (∀ z, P z (.inr x.pair) = 1 * z x) ∧
      (∀ z (y : Axis d), y.pair ≠ x.pair → P z y = z y) := by
  cases x with
  | inr => exact ⟨1, one, fun z => (one_mul _).symm, fun _ _ _ => rfl⟩
  | inl i =>
    refine ⟨_, (turn i).inv, fun z => by rw [Axis.pair_inl, back_p, one_mul], ?_⟩
    intro z y h
    rw [Axis.pair_inl] at h
    rw [← Sp.turn_off _ ((Sp.turn i)⁻¹ z) _ h, Sp.apply_inv_apply]

end Free

/-! ## Unit pulses -/

@[simp] theorem norm_signed (n) (c : ℂ) : ‖signed n c‖ = ‖c‖ := by cases n <;> simp

theorem shear_bound {f : Format} {z : Pairs d ℂ} {a : ℕ} {s : Shape d} {c : ℂ}
    (ha : rad f a ≤ f.eps) (hz : ‖z‖ ≤ rad f a) (hs : 2 ≤ s.degree) (hc : ‖c‖ ≤ 1) :
    ‖(s.lift c).f z‖ ≤ rad f (2 * a) := by
  rw [f_lift, rad_mul, Nat.cast_ofNat, two_mul]
  refine (s.norm_step_le ..).trans (add_le_add hz ?_)
  have h := (hz.trans ha).trans f.eps_le_one
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hc).trans
    ((pow_le_of_le_one (norm_nonneg z) h (by omega)).trans hz)

theorem Reach.shear (h : Safe A) {s : Shape d} {c : Task d R → ℂ}
    (hs : 2 ≤ s.degree) (hc : ∀ t, ‖c t‖ ≤ 1)
    (w : Reach A B (fun t => s.lift (c t))) :
    Reach A (fun t => 2 * A t) (fun t => s.lift (c t)) :=
  w.sharpen (h.mono fun t ht _ hz => shear_bound ht hz hs (hc t))

section

variable (h : Safe (fun t => 2 * A t))
include h

theorem unit_rigid (l : Pulse d) (sm : ∀ f z, l.Small f z) (s : Shape d)
    (pos : ∀ f, l.pos f = s.lift 1) (hs : 2 ≤ s.degree) (n) :
    Reach A (fun t => 2 * A t) (fun _ => s.lift (signed n 1)) := by
  refine Reach.single h.of_double h (l, n) (h.of_double.mono fun t ht =>
    ⟨?_, fun _ hz => ⟨⟨sm .., sm ..⟩, shear_bound ht hz hs (by simp)⟩⟩)
  cases n
  · exact pos _
  · exact (congrArg Inv.inv (pos _)).trans (lift_neg ..).symm

theorem unit_quad (x : Axis d) (n) :
    Reach A (fun t => 2 * A t) (fun _ => (quad x).lift (signed n 1)) := by
  obtain ⟨P, f, p⟩ := Free.aim_q x
  have g := unit_rigid h (.square x.pair) (fun _ _ => trivial)
    (quad (.inl x.pair)) (fun _ => rfl) le_rfl n
  refine (f.conj h.of_double h g).congr fun _ => ?_
  rw [quad_conj p, one_pow, mul_one]

theorem unit_cubic (x : Axis d) (n) :
    Reach A (fun t => 2 * A t) (fun _ => (cubic x).lift (signed n 1)) := by
  obtain ⟨P, f, p⟩ := Free.aim_q x
  have g := unit_rigid h (.cubic x.pair) (fun _ _ => trivial)
    (cubic (.inl x.pair)) (fun _ => rfl) (by rw [degree]; decide) n
  refine (f.conj h.of_double h g).congr fun _ => ?_
  rw [cubic_conj p, one_pow, mul_one]

theorem unit_mix (x y : Axis d) (n) :
    Reach A (fun t => 2 * A t) (fun _ => (mix x y).lift (signed n 1)) := by
  by_cases e : x.pair = y.pair
  · simp only [lift_mix_zero e]
    exact (Reach.one h.of_double).larger (fun _ => Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨P, f, p, u⟩ := Free.aim_p x
  obtain ⟨Q, g, q, v⟩ := Free.aim_p y
  have hx z : (P * Q) z (.inr x.pair) = 1 * z x := by
    rw [Sp.mul_apply, p, v _ _ e]
  have hy z : (P * Q) z (.inr y.pair) = 1 * z y := by
    rw [Sp.mul_apply, u _ (.inr y.pair) (Ne.symm e), q]
  have w := unit_rigid h (.mix x.pair y.pair) (fun _ _ => trivial)
    (mix (.inr x.pair) (.inr y.pair)) (fun _ => rfl) le_rfl n
  refine ((f.mul g).conj h.of_double h w).congr fun _ => ?_
  rw [mix_conj hx hy e e, one_mul, mul_one]

end

theorem base (r : Root d) : (stock d R).Gives r.shape (fun _ => 1) := by
  intro n a
  refine ⟨2 * a, ?_⟩
  cases r with
  | long x => exact unit_quad (A := fun _ => a) (.const _) x n
  | short x y => exact unit_mix (A := fun _ => a) (.const _) x y n

theorem move (ha : ∀ t, A t + 1 ≤ 100) (x : Axis d) (n) :
    Reach A (fun t => A t + 1) (fun t => (lin x).lift (signed n (t.f.unit : ℂ))) := by
  have hb := (Safe.const 100).smaller ha
  have h := hb.smaller (A := A) (fun _ => Nat.le_succ _)
  obtain ⟨P, f, p, -⟩ := Free.aim_p x
  suffices g : Reach A (fun t => A t + 1)
      (fun t => (lin (.inr x.pair)).lift (signed n (t.f.unit : ℂ))) from
    (f.conj h hb g).congr fun _ => by rw [lin_conj p, mul_one]
  refine Reach.single h hb (.move x.pair, n) (Eventually.of_forall fun t => ⟨?_, ?_⟩)
  · cases n
    · rfl
    · exact (lift_neg ..).symm
  · intro z hz
    have u := t.f.unit_pos
    have small {w : Pairs d ℂ} (hw : ‖w‖ ≤ rad t.f (A t + 1)) :
        ‖w (.inl x.pair)‖ ≤ 100 * t.f.unit := by
      have g := hw.trans (rad_mono (ha t) _)
      rw [rad, Nat.cast_ofNat] at g
      exact (norm_le_pi_norm ..).trans g
    suffices ho : ‖(lin (.inr x.pair)).step (signed n (t.f.unit : ℂ)) z‖ ≤ rad t.f (A t + 1)
      from ⟨⟨small (hz.trans (rad_mono (Nat.le_succ _) _)), small ho⟩, ho⟩
    rw [step, X, rad, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (norm_add_le ..).trans (add_le_add hz ?_)
    rw [norm_smul, Axis.norm_vec, mul_one, norm_signed, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos u]

/-! ## Squeeze runs -/

theorem factor_bound (n) : ‖(factor n : ℂ)‖ ≤ 2 := by
  have h : ‖(twoU : ℂ)‖ = 2 := by change ‖(2 : ℂ)‖ = 2; exact Complex.norm_ofNat _
  cases n
  · exact h.le
  · change ‖(↑(twoU⁻¹) : ℂ)‖ ≤ 2
    rw [Units.val_inv_eq_inv_val, norm_inv, h]
    exact (inv_le_one_of_one_le₀ one_le_two).trans one_le_two

theorem fire_double_bound {f : Format} (i : Fin d) (n) {z : Pairs d ℂ} {a : ℕ}
    (hz : ‖z‖ ≤ rad f a) :
    ‖(fire f (.double i, n)).f z‖ ≤ rad f (2 * a) := by
  rw [fire_double, f_linear, rad_mul, Nat.cast_ofNat]
  refine (Sp.norm_apply_le ..).trans (mul_le_mul ?_ hz (norm_nonneg _) zero_le_two)
  exact Sp.norm_clm_squeeze_le i one_le_two (factor_bound n)
    (by rw [← factor_not]; exact factor_bound _)

theorem doubles_bound {f : Format} (i : Fin d) (n) (k : ℕ) {a} {z : Pairs d ℂ}
    (ha : rad f (2 ^ k * a) ≤ f.eps) (hz : ‖z‖ ≤ rad f a) :
    Travel f (List.replicate k (.double i, n)) z ∧
    ‖(play f (List.replicate k (.double i, n))).f z‖ ≤ rad f (2 ^ k * a) := by
  induction k generalizing z a with
  | zero =>
    rw [pow_zero, one_mul] at ha ⊢
    exact ⟨hz.trans ha, hz⟩
  | succ k ih =>
    have hle : a ≤ 2 ^ (k + 1) * a := Nat.le_mul_of_pos_left a (Nat.two_pow_pos _)
    have heps := (hz.trans (rad_mono hle _)).trans ha
    rw [pow_succ, mul_assoc] at ha ⊢
    rw [List.replicate_succ, Travel, play_cons]
    obtain ⟨t, b⟩ := ih ha (fire_double_bound i n hz)
    exact ⟨⟨heps, ⟨trivial, trivial⟩, t⟩, b⟩

structure Shallow (k : Task d R → ℕ) : Prop where
  quick : Quick k
  bound : ∀ᶠ t in eventuallyTask d R, 4 * k t ≤ t.shift

namespace Shallow

variable {k : Task d R → ℕ}

theorem squeeze (h : Shallow k) (hb : Safe (fun t => 2 ^ k t * A t)) (i : Fin d) (n) :
    Reach A (fun t => 2 ^ k t * A t)
      (fun t => linear (Sp.squeeze i (factor n ^ k t))) := by
  have q : Quick (fun t => min (k t) t.shift) := fun ht => (h.quick ht).minNat ht.shift
  refine ⟨_, Easy.doubles i n q (fun _ => min_le_right ..), ?_⟩
  filter_upwards [hb, h.bound] with t ha hk
  rw [min_eq_left (by omega : k t ≤ t.shift), ← play_doubles t.f]
  exact ⟨rfl, fun _ => doubles_bound _ _ _ ha⟩

theorem safe (h : Shallow k) (a : ℕ) :
    Safe (fun t => 2 ^ k t * (2 * (2 ^ k t * a))) := by
  apply safe_of_le
  filter_upwards [h.bound, large (2 * (a + 1))] with t hk ha
  rw [← mul_assoc 2, ← pow_succ', ← mul_assoc, ← pow_add]
  refine (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := a)).le).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def pre (x : Axis d) (j : ℕ) : Sp d ℂ :=
  Sp.squeeze x.pair (factor x.isLeft ^ j)

theorem pre_ax (x : Axis d) (j) (z) :
    pre x j z x = (2 ^ j)⁻¹ * z x := by
  cases x <;> simp [pre, factor, inv_pow]

end Shallow

theorem tiny_bound (j) (n) : ‖signed n ((2 ^ j)⁻¹ : ℂ)‖ ≤ 1 := by
  rw [norm_signed, norm_inv, norm_pow, Complex.norm_ofNat]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

namespace Shallow

theorem coarse {k : Task d R → ℕ} (h : Shallow k) (x y : Axis d) :
    (stock d R).Gives (mix x y) (fun t => (2 ^ k t)⁻¹) := by
  by_cases e : x.pair = y.pair
  · exact Supply.gives_trivial _ e _
  intro n a
  let s := fun t => 2 ^ k t * a
  have hw := h.safe a
  have hb : Safe (fun t => 2 * s t) :=
    hw.smaller fun _ => Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have start := h.squeeze (A := fun _ => a) hb.of_double x.pair x.isLeft
  have stop := h.squeeze hw x.pair (!x.isLeft)
  have w := (stop.mul (unit_mix hb x y n)).mul start
  refine ⟨2 * a, Reach.shear (.const a) le_rfl (fun _ => tiny_bound _ n)
    (w.congr (fun t => ?_))⟩
  have off z : pre x (k t) z y = 1 * z y := by
    rw [pre, Sp.squeeze_off _ _ _ _ (Ne.symm e), one_mul]
  rw [factor_not, inv_pow, Sp.squeeze_inv, map_inv]
  change (linear (pre x (k t)))⁻¹ * _ * linear (pre x (k t)) = _
  rw [mix_conj (pre_ax _ _) off e e, mul_one, signed_mul, one_mul]

end Shallow

/-! ## Deep synthesis -/

def Task.high (t : Task d R) : ℕ := max t.p (6 * t.shift)

structure Depth (p : Task d R → ℕ) : Prop where
  quick : Quick p
  le (t) : p t ≤ t.high + 6

theorem tests {p : Task d R → ℕ} (q : Quick p) (m c) :
    (stock d R).Tests (fun t => slack m (c + p t)) :=
  Quick.tests (fun h => (Runs.const m).sub (((Runs.const c).add (q h)).mod (.const m)))

variable (hd : 2 ≤ d)
include hd

theorem deep {p : Task d R → ℕ} (hp : Depth p) (r : Root d) :
    (stock d R).Gives r.shape (fun t => (2 ^ p t)⁻¹) := by
  let J := 4 * (R + 8)
  have hJ : 0 < J := by omega
  have hs : Shallow (fun t => roundUp (2 * J) (J + 1 + p t)) := by
    refine ⟨fun h => (((Runs.const (J + 1)).add (hp.quick h)).div (.const _)).add (.const _), ?_⟩
    filter_upwards [large (4 * (3 * J + 1))] with t ht
    have h₁ : p t ≤ (R + 8) * t.shift := by
      have := hp.le t
      have := t.bound
      rw [add_mul]
      unfold Task.high at *
      omega
    have h₂ : 4 * p t ≤ J * t.shift := by
      rw [show J = 4 * (R + 8) from rfl, mul_assoc]
      exact Nat.mul_le_mul_left _ h₁
    have h₃ : t.shift ≤ J * t.shift := Nat.le_mul_of_pos_left _ hJ
    have hm : 0 < 2 * J := by omega
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [mul_left_comm, aligned hm, mul_assoc 2 J]
    have := slack_le (2 * J) (J + 1 + p t)
    omega
  exact (stock d R).deepenOne hd hJ p base hs.coarse (tests hp.quick _ _) r

theorem at_p (s : Shape d) (hs : 2 ≤ s.degree) :
    (stock d R).Gives s (fun t => (2 ^ t.p)⁻¹) := by
  have dp : Depth (Task.p (d := d) (R := R)) :=
    ⟨fun h => h.p, fun _ => by unfold Task.high; omega⟩
  cases s with
  | ct | lin => rw [degree] at hs; omega
  | quad x => exact deep hd dp (.long x)
  | mix x y => exact deep hd dp (.short x y)
  | cubic z =>
    have d₁ : Depth (d := d) (R := R) (fun t => roundUp 6 (1 + t.p)) :=
      ⟨fun h => (((Runs.const 1).add h.p).div (.const 6)).add (.const 1),
        fun _ => by unfold roundUp Task.high; omega⟩
    have d₂ : Depth (d := d) (R := R) (fun t => roundUp 6 (1 + t.p) * 2) :=
      ⟨fun h => (d₁.quick h).mul (.const 2), fun _ => by unfold roundUp Task.high; omega⟩
    exact (stock d R).deepenCubic hd Task.p
      (fun x n a => ⟨2 * a, unit_cubic (A := fun _ => a) (.const _) x n⟩)
      (fun x y => deep hd d₁ (.short x y))
      (fun x y => deep hd d₂ (.short x y))
      (tests dp.quick _ _) z

/-! ## Translation and central synthesis -/

omit hd in
theorem exact_radii (p : Task d R → ℕ) (s : Shape d) (hs : 2 ≤ s.degree)
    (h : (stock d R).Gives s (fun t => (2 ^ p t)⁻¹)) (n) (a) :
    Can a (2 * a) (fun t => s.lift (signed n ((2 ^ p t)⁻¹))) := by
  obtain ⟨_, w⟩ := h n a
  exact Reach.shear (.const a) hs (fun _ => tiny_bound ..) w

theorem pull_step {p : Task d R → ℕ} (hp : Depth p) (x y : Axis d) (n) (a) :
    Can a (2 * a) (fun t => linear (pull x y (signed n ((2 ^ p t)⁻¹)))) := by
  refine (exact_radii p (mix x.swap y) le_rfl (deep hd hp (.short _ _))
    (x.isRight ^^ n) a).congr fun t => ?_
  rw [pull, signed_xor, Root.linear_sp, Root.shape]

theorem swing {p : Task d R → ℕ} (hp : Depth p) (x y : Axis d)
    (n r) (a) (h : 2 * a + 1 ≤ 100) :
    Can a (2 * (2 * a + 1)) (fun t =>
      tilt x y (signed n ((2 ^ p t)⁻¹)) ((lin x).lift (signed r (t.f.unit : ℂ)))) := by
  have start := pull_step hd hp x y n a
  have stop := pull_step hd hp x y (!n) (2 * a + 1)
  refine ((stop.mul (move (A := fun _ => 2 * a) (fun _ => h) x r)).mul start).congr fun t => ?_
  rw [signed_not, pull_neg, map_inv, tilt]

omit hd in
theorem sub_depth (j) : Depth (d := d) (R := R) (fun t => t.high - j * t.shift) :=
  ⟨fun h => (h.p.maxNat ((Runs.const 6).mul h.shift)).sub ((Runs.const j).mul h.shift),
    fun _ => by omega⟩

omit hd in
theorem unit_formula (t : Task d R) :
    (t.f.unit : ℂ) = ((2 : ℂ) ^ (2 * t.shift))⁻¹ := by
  rw [Format.unit, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rfl

theorem translation (y : Axis d) (n) :
    Can (R := R) 1 7 (fun t => (lin y).lift (signed n ((2 ^ t.high)⁻¹))) := by
  obtain ⟨x, h⟩ := another hd y
  have w := swing (R := R) hd (sub_depth 2) x y n false 1 (by decide)
  have u := move (R := R) (A := fun _ => 6) (fun _ => by decide) x true
  refine (u.mul w).congr fun t => ?_
  rw [signed_true, signed_false, toLin h, unit_formula, mul_signed, ← mul_inv, ← pow_add,
    Nat.add_sub_of_le (by unfold Task.high; omega : 2 * t.shift ≤ t.high)]

theorem central (n) :
    Can (d := d) (R := R) 1 46 (fun t => ct.lift (signed n ((2 ^ t.high)⁻¹))) := by
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨x, h⟩ := another hd (.inl i)
  have u := move (R := R) (A := fun _ => 1) (fun _ => by decide) (.inr i) true
  have v := swing (R := R) hd (sub_depth 4) x (.inl i) n true 2 (by decide)
  have w := move (R := R) (A := fun _ => 10) (fun _ => by decide) (.inr i) false
  have z := swing (R := R) hd (sub_depth 4) x (.inl i) n false 11 (by decide)
  refine (((z.mul w).mul v).mul u).congr fun t => ?_
  have h' : x.pair ≠ i := h
  rw [signed_true, signed_false, toCt h', unit_formula, mul_signed, inv_pow, ← pow_mul,
    show 2 * t.shift * 2 = 4 * t.shift by omega, ← mul_inv, ← pow_add,
    Nat.add_sub_of_le (by unfold Task.high; omega : 4 * t.shift ≤ t.high)]

omit hd in
theorem cast_coin (n) (j) : (coin n j : ℂ) = signed n ((2 ^ j)⁻¹) := by
  cases n <;> simp [coin]

theorem can_all (tag) : Can (d := d) (R := R) 1 100 (goal tag) := by
  obtain ⟨s, n⟩ := tag
  unfold goal
  by_cases hs : s.degree < 2
  · simp only [ite_eq_left hs, cast_coin]
    cases s with
    | ct => exact (central hd n).larger (fun _ => by decide)
    | lin y => exact (translation hd y n).larger (fun _ => by decide)
    | quad | mix | cubic => rw [degree] at hs; omega
  · simp only [ite_eq_right hs, cast_coin]
    have hs' := Nat.le_of_not_gt hs
    exact (exact_radii Task.p s hs' (at_p hd s hs') n 1).larger (fun _ => by decide)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Mint

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC

public theorem minting : Minting :=
  fun _ hd _ => Mint.of_can (Mint.can_all hd)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC

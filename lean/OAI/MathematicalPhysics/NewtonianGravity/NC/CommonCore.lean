module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Machine
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.NC.BackendRate
import OAI.MathematicalPhysics.NewtonianGravity.NC.Backend.Shallow
import Mathlib.Data.Fintype.EquivFin

/-!
# Basic computational rules

Uses both modes:
* `Runs .nc C x`: uniform shallow circuits.
* `Runs (.rate r) C x`: bit machine with space rate `max 0 r`.

## Cross-context composition

`Runs.feed` computes in mode `m` the output of an NC procedure at any
polynomially bounded size, provided target size and input are computed
in mode `m`. The analogue `Runs.rate_feed` for feeding a space-rate
procedure adds the rates (after scaling). `Runs.supply` is a convenient
form with one new operand.

## Extending contexts

All operations and arguments respect extension of the context, i.e. more
data, reindexing, restrictions; see `Ext` and `Runs.lift`. To express
uniformity of an operation with additional inputs, it is often convenient
to quantify over extensions. Same universe is enough (even for encoded data
types in high universes).

## Iteration

* `Runs.iter` for NC iteration (polylogarithmic count).
* `Runs.rate_loop` for space-rate iteration until termination (unbounded
  count, step cost + constant times state bit length).

## Mode-polymorphic rules

Pairing, branching, equality, word/tabulation primitives to get started on
bounded logic and arithmetic.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter Backend

universe u
variable {α : Type u} {β γ : Type*} {m : Mode}

attribute [nc_pred] Runs IsPoly Ext
attribute [nc_alias] Polylog Ctx.Poly Ctx.Small
attribute [nc_pred 0 2 intro] Each

attribute [nc high] IsPoly.const IsPoly.self
attribute [nc] IsPoly.mul IsPoly.add IsPoly.max IsPoly.pow Runs.encode

variable {δ : Type*} {C : Ctx α} {D : Ctx δ}
variable {r s t : ℝ}

namespace Runs

/-! ### Basic primitives -/

variable [Encode β] {x : α → β}

/-- Circuit computation is also space-rate computation (rate zero suffices). -/
theorem up (h : Runs .nc C x) : Runs m C x := by
  cases m with
  | nc => exact h
  | rate => exact h.rate_of_shallow _

@[nc high] theorem const (z : β) : Runs m C (fun _ => z) := (Shallow.const z).up
@[nc] theorem n : Runs m C C.n := Shallow.size.up
@[nc] theorem inp : Runs m C C.inp := Shallow.inp.up

@[nc] theorem pair [Encode γ] {y : α → γ} (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => (x a, y a)) := by
  cases m with
  | nc => exact Shallow.pair hx hy
  | rate => exact Rate.pair hx hy

/-- Compose two rate-bounded algorithms, adding the rates (after scaling). -/
theorem rate_feed (h : Runs (.rate r) C x) {p : δ → α}
    (hp : Tendsto p D.l C.l) (hb : RateBound D.l D.n t (fun a => C.n (p a)))
    (hn : Runs (.rate s) D (fun a => C.n (p a)))
    (hi : Runs (.rate s) D (fun a => C.inp (p a)))
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Runs (.rate (s + r*t)) D (fun a => x (p a)) :=
  Rate.feed h hp hb hn hi hr hs

theorem cases {p : α → Prop} (hp : Runs m C p)
    (ht : Runs m (C.on {a | p a}) x)
    (hf : Runs m (C.on {a | ¬ p a}) x) :
    Runs m C x := by
  cases m with
  | nc => exact Shallow.cases hp ht hf
  | rate => exact Rate.cases hp ht hf

/-- Space-rate loop, no count register. Step result computable given current
state (which might include a count if desired), done tested before step. -/
theorem rate_loop (x : α → ℕ → β) (len : α → ℕ) {w : α → ℕ}
    (bw : RateBound C.l C.n s w)
    (bx : ∀ᶠ a in C.l, ∀ i ≤ len a, (code (x a i)).size ≤ w a)
    (hs : Runs (.rate r) C (fun a => x a 0))
    (hdone : ∀ {γ : Type u} {D : Ctx γ} {p}, Ext C D p → ∀ {i : γ → ℕ},
      (∀ᶠ a in D.l, i a ≤ len (p a)) →
      Runs .nc D (fun a => x (p a) (i a)) →
      Runs (.rate r) D (fun a => i a = len (p a)))
    (hstep : ∀ {γ : Type u} {D : Ctx γ} {p}, Ext C D p → ∀ {i : γ → ℕ},
      (∀ᶠ a in D.l, i a < len (p a)) →
      Runs .nc D (fun a => x (p a) (i a)) →
      Runs (.rate r) D (fun a => x (p a) (i a+1)))
    (hr : 0 ≤ r) :
    Runs (.rate (r + 8*s)) C (fun a => x a (len a)) :=
  Rate.loop x len bw bx hs hdone hstep hr

/-! ### Composition -/

theorem rate_max : Runs (.rate (max 0 r)) C x ↔ Runs (.rate r) C x := by
  simp only [Runs, Computes, ← max_assoc, max_self]

/-- It suffices to solve in NC when given an extra operand
(which itself is computable in mode `m`). -/
theorem supply [Encode γ] {z : α → γ} (hz : Runs m C z)
    (h : Runs .nc (C.more z hz.small) x) : Runs m C x := by
  have hi : Runs m C (C.more z hz.small).inp := (inp.pair hz).encode
  cases m with
  | nc => exact Shallow.feed h tendsto_id IsPoly.self n hi
  | rate r =>
    apply rate_max.mp
    simpa only [zero_mul, add_zero] using!
      ((h.up (m := .rate 0)).rate_feed (D := C) tendsto_id RateBound.self
        n (rate_max.mpr hi) le_rfl (le_max_left ..))

theorem rate_supply [Encode γ] {z : α → γ} (hz : Runs (.rate s) C z)
    (h : Runs (.rate r) (C.more z hz.small) x) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    Runs (.rate (s+r)) C x := by
  simpa only [mul_one] using!
    h.rate_feed (D := C) tendsto_id RateBound.self n (inp.pair hz).encode hr hs

/-- The new operand is available. -/
theorem extra {hx : C.Small x} : Runs m (C.more x hx) x :=
  up (Shallow.unpair (z := fun a => (C.inp a, x a)) inp).2

@[nc] theorem fst [Encode γ] {z : α → β × γ} (h : Runs m C z) :
    Runs m C (fun a => (z a).1) :=
  h.supply (Shallow.unpair extra).1

@[nc] theorem snd [Encode γ] {z : α → β × γ} (h : Runs m C z) :
    Runs m C (fun a => (z a).2) :=
  h.supply (Shallow.unpair extra).2

@[nc] theorem weave {f g : α → ℕ} (hf : Runs m C f) (hg : Runs m C g) :
    Runs m C (fun a => weave (f a) (g a)) :=
  (hf.pair hg).encode

theorem of_weave {f g : α → ℕ} (h : Runs m C (fun a => NC.weave (f a) (g a))) :
    Runs m C f ∧ Runs m C g :=
  let h' : Runs m C (fun a => (f a, g a)) := h
  ⟨h'.fst, h'.snd⟩

/-- Run an NC algorithm at another size with computed input. -/
theorem feed (h : Runs .nc C x) {p : δ → α}
    (hp : Tendsto p D.l C.l) (hb : D.Poly (fun a => C.n (p a)))
    (hn : Runs m D (fun a => C.n (p a))) (hi : Runs m D (fun a => C.inp (p a))) :
    Runs m D (fun a => x (p a)) :=
  (hn.pair hi).supply (Shallow.feed h hp hb extra.fst extra.snd)

/-- Irrespective of mode, the context may be extended. -/
theorem lift (h : Runs m C x) {p} (e : Ext C D p) :
    Runs m D (fun a => x (p a)) := by
  have hn : Runs .nc D (fun a => C.n (p a)) :=
    n.congr (Eventually.of_forall fun _ => (e.n _).symm)
  cases m with
  | nc => exact h.feed e.tendsto (e.poly IsPoly.self) hn e.inp
  | rate r =>
    apply rate_max.mp
    have hb : RateBound D.l D.n 1 (fun a => C.n (p a)) := by
      rw [funext e.n]
      exact RateBound.self
    simpa only [mul_one, zero_add] using
      (rate_max.mpr h).rate_feed e.tendsto hb hn.up e.inp.up (le_max_left ..) le_rfl

end Runs

namespace Ext
variable {p : δ → α}

@[nc high] theorem refl (C : Ctx α) : Ext C C (fun a => a) :=
  ⟨fun _ => rfl, tendsto_id, Runs.inp⟩

theorem trans (e : Ext C D p) {E : Ctx β} {q} (f : Ext D E q) :
    Ext C E (fun a => p (q a)) :=
  ⟨fun _ => (e.n _).trans (f.n _), e.tendsto.comp f.tendsto, e.inp.lift f⟩

theorem small (e : Ext C D p) [Encode β] {x : α → β} (h : C.Small x) :
    D.Small (fun a => x (p a)) := e.poly h

theorem rate (e : Ext C D p) {f : α → ℕ} (h : RateBound C.l C.n r f) :
    RateBound D.l D.n r (fun a => f (p a)) := by
  rw [← funext e.n]
  exact h.pull e.tendsto

theorem polylog (e : Ext C D p) {f : α → ℕ} (h : Polylog C.l C.n f) :
    Polylog D.l D.n (fun a => f (p a)) := by
  rw [← funext e.n]
  exact h.pull e.tendsto

theorem on (C : Ctx α) (s : Set α) : Ext C (C.on s) (fun a => a) :=
  ⟨fun _ => rfl, tendsto_id.mono_left inf_le_left, Runs.inp⟩

theorem of_on (e : Ext C D p) {s : Set α} (hs : ∀ᶠ a in D.l, p a ∈ s) :
    Ext (C.on s) D p :=
  ⟨e.n, tendsto_inf.mpr ⟨e.tendsto, tendsto_principal.mpr hs⟩, e.inp⟩

theorem pull (C : Ctx α) (p : δ → α) : Ext C (C.pull p) p :=
  ⟨fun _ => rfl, tendsto_comap, Runs.inp⟩

theorem of_pull {q : β → α} {p : δ → β} (e : Ext C D (fun a => q (p a))) :
    Ext (C.pull q) D p :=
  ⟨e.n, tendsto_comap_iff.mpr e.tendsto, e.inp⟩

theorem fiber (C : Ctx α) (r : α → β → Prop) : Ext C (C.fiber r) Prod.fst :=
  (pull C Prod.fst).trans (on _ _)

theorem more [Encode β] {x : α → β} (h : C.Small x) :
    Ext C (C.more x h) (fun a => a) :=
  ⟨fun _ => rfl, tendsto_id,
    Runs.fst (z := fun a => (C.inp a, x a)) Runs.inp⟩

theorem of_more [Encode β] (e : Ext C D p) {x : α → β} {h : C.Small x}
    (hx : Runs .nc D (fun a => x (p a))) :
    Ext (C.more x h) D p :=
  ⟨e.n, e.tendsto, (e.inp.pair hx).encode⟩

theorem over {len : α → ℕ} (h : C.Small len) : Ext C (C.over len h) Prod.fst :=
  (fiber C _).trans (more (C.size_over h))

theorem of_over (e : Ext C D p) {len : α → ℕ} {h : C.Small len} {i}
    (hi : Runs .nc D i) (hil : ∀ᶠ a in D.l, i a < len (p a)) :
    Ext (C.over len h) D (fun a => (p a, i a)) :=
  ⟨e.n, C.tendsto_over e.tendsto hil, (e.inp.pair hi).encode⟩

end Ext

namespace Runs

variable [Encode β] {x : α → β}

theorem more [Encode γ] (hx : Runs m C x) {z : α → γ} (hz : C.Small z) :
    Runs m (C.more z hz) x :=
  hx.lift (Ext.more hz)

theorem index {len : α → ℕ} (h : C.Small len) :
    Runs m (C.over len h) Prod.snd := extra

theorem of_eventually_not {p : α → Prop} (h : ∀ᶠ a in C.l, ¬ p a) :
    Runs m C p :=
  (const False).congr (h.mono fun _ hp => (eq_false hp).symm)

theorem of_eventually {p : α → Prop} (h : ∀ᶠ a in C.l, p a) :
    Runs m C p :=
  (const True).congr (h.mono fun _ hp => (eq_true hp).symm)

theorem of_false (h : ∀ᶠ _ in C.l, False) : Runs m C x :=
  of_encode ((const 0).congr (h.mono fun _ => False.elim))

theorem of_subtype {s : Set α} (hs : ∀ᶠ a in C.l, a ∈ s)
    (h : Runs m (C.pull (Subtype.val : s → α)) (fun a => x a.val)) :
    Runs m C x := by
  classical
  by_cases he : ∃ a, a ∈ s
  · obtain ⟨a₀, ha₀⟩ := he
    let p : α → s := fun a => if ha : a ∈ s then ⟨a, ha⟩ else ⟨a₀, ha₀⟩
    have hp : ∀ᶠ a in C.l, (p a).val = a := hs.mono fun _ ha => by
      simp only [p, dite_eq_left ha]
    exact h.reindex
      (tendsto_comap_iff.mpr ((tendsto_congr' hp).mpr tendsto_id))
      (hp.mono fun _ => congrArg _) (hp.mono fun _ => congrArg _) (hp.mono fun _ => congrArg _)
  · exact of_false (hs.mono fun a ha => he ⟨a, ha⟩)

theorem of_subtype_on {s : Set α}
    (h : Runs m (C.pull (Subtype.val : s → α)) (fun a => x a.val)) :
    Runs m (C.on s) x :=
  of_subtype C.mem_on (h.lift
    (Ext.of_pull ((Ext.on C s).trans (Ext.pull _ Subtype.val))))

/-- Polylogarithmic iteration of NC steps; start and count need only mode `m`. -/
theorem iter (x : α → ℕ → β) {len : α → ℕ}
    (hl : Runs m C len) (bl : Polylog C.l C.n len)
    (bx : ∃ k : ℕ, ∀ᶠ a in C.l, ∀ i ≤ len a, (code (x a i)).size ≤ (C.n a + 2)^k)
    (hs : Runs m C (fun a => x a 0))
    (hstep : ∀ {γ : Type u} {D : Ctx γ} {p}, Ext C D p → ∀ {i}, Runs .nc D i →
      (∀ᶠ a in D.l, i a < len (p a)) →
      Runs .nc D (fun a => x (p a) (i a)) →
      Runs .nc D (fun a => x (p a) (i a+1))) :
    Runs m C (fun a => x a (len a)) :=
  (hl.pair hs).supply (Shallow.iter x extra.fst bl bx extra.snd
    (fun e => hstep ((Ext.more _).trans e)))

@[nc] theorem eq {y : α → β} (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a = y a) :=
  (hx.pair hy).supply (Shallow.eq extra.fst extra.snd)

@[nc] theorem testBit {w i : α → ℕ} (hw : Runs m C w) (hi : Runs m C i) :
    Runs m C (fun a => (w a).testBit (i a)) :=
  (hw.pair hi).supply (Shallow.testBit extra.fst extra.snd)

theorem quickPoly {q : ℕ → ℕ → ℕ → ℕ} (h : Quick q) {f g k : α → ℕ}
    (hf : Runs m C f) (hg : Runs m C g) (hk : Runs m C k)
    (bf : C.Poly f) (bg : C.Poly g) (bk : C.Poly k) :
    Runs m C (fun a => q (f a) (g a) (k a)) :=
  (hf.pair (hg.pair hk)).supply
    (Shallow.quick h extra.fst extra.snd.fst extra.snd.snd bf bg bk)

end Runs

namespace Each

variable [Encode β] {len : α → ℕ} {f g : α → ℕ → β}

theorem over (h : Each m C len f) (hb : C.Small len) :
    Runs m (C.over len hb) (fun a => f a.1 a.2) :=
  h (Ext.over hb) (Runs.index hb)
    (C.eventually_over.mpr (Eventually.of_forall fun _ _ => id))

theorem of_over {hb : C.Small len}
    (h : Runs m (C.over len hb) (fun a => f a.1 a.2)) :
    Each m C len f :=
  fun e _ hi hil => h.lift (e.of_over hi hil)

theorem iff_over (hb : C.Small len) : Each m C len f ↔
    Runs m (C.over len hb) (fun a => f a.1 a.2) :=
  ⟨fun h => h.over hb, of_over⟩

theorem small (h : Each m C len f) (hb : C.Small len) :
    ∃ k : ℕ, ∀ᶠ a in C.l, ∀ i < len a, (code (f a i)).size ≤ (C.n a + 2)^k := by
  obtain ⟨k, hk⟩ := (h.over hb).small
  exact ⟨k, C.eventually_over.mp hk⟩

theorem congr (h : Each m C len f)
    (he : ∀ᶠ a in C.l, ∀ i < len a, f a i = g a i) :
    Each m C len g :=
  fun e _ hi hil => (h e hi hil).congr
    (((e.tendsto.eventually he).and hil).mono fun _ h => h.1 _ h.2)

theorem up (h : Each .nc C len f) : Each m C len f :=
  fun e _ hi hil => (h e hi hil).up

theorem get_nc (h : Each m C len f) {i} (hi : Runs .nc C i)
    (hil : ∀ᶠ a in C.l, i a < len a) :
    Runs m C (fun a => f a (i a)) :=
  h (Ext.refl C) hi hil

theorem get_of_nc (h : Each .nc C len f) {i} (hi : Runs m C i)
    (hil : ∀ᶠ a in C.l, i a < len a) :
    Runs m C (fun a => f a (i a)) :=
  hi.supply (h (Ext.more _) Runs.extra hil)

theorem lift (h : Each m C len f) {ζ : Type u} {D : Ctx ζ} {p} (e : Ext C D p) :
    Each m D (fun a => len (p a)) (fun a => f (p a)) :=
  fun e' => h (e.trans e')

/-- Apply across universes. -/
theorem access (h : Each m C len f) (hb : C.Small len) {p} (e : Ext C D p)
    {i} (hi : Runs .nc D i) (hil : ∀ᶠ a in D.l, i a < len (p a)) :
    Runs m D (fun a => f (p a) (i a)) :=
  (h.over hb).lift (e.of_over hi hil)

end Each

namespace Runs

variable [Encode β] {x y : α → β} {p q : α → Prop}

/-- Random access to addressed bits suffices. -/
theorem of_testBit_bound {k : ℕ} (hb : ∀ᶠ a in C.l, (code (x a)).size ≤ (C.n a + 2)^k)
    (h : Each m C (fun a => (C.n a + 2)^k) (fun a => (code (x a)).testBit)) :
    Runs m C x := by
  have tab := h.over (IsPoly.base k).size
  cases m with
  | nc => exact Shallow.tabulate hb tab
  | rate => exact Rate.tabulate hb tab

/-- Compute a polynomial-length word by addressed bits. -/
theorem of_testBit (hb : C.Small x)
    (h : ∀ {γ : Type u} {D : Ctx γ} {p}, Ext C D p → ∀ {i},
      Runs .nc D i → D.Poly i →
      Runs m D (fun a => (code (x (p a))).testBit (i a))) :
    Runs m C x := by
  obtain ⟨k, hk⟩ := hb
  exact of_testBit_bound hk (fun e _ hi hi' => h e hi
    ((e.poly (IsPoly.base k)).mono (hi'.mono fun _ => Nat.le_of_lt)))

/-! ### Conditionals, logic and finite types -/

theorem iff_congr (h : Runs m C p) (he : ∀ᶠ a in C.l, p a ↔ q a) :
    Runs m C q :=
  h.congr (he.mono fun _ => propext)

theorem ite_on [DecidablePred p] (hp : Runs m C p)
    (hx : Runs m (C.on {a | p a}) x)
    (hy : Runs m (C.on {a | ¬ p a}) y) :
    Runs m C (fun a => if p a then x a else y a) :=
  hp.cases
    (hx.congr (C.mem_on.mono fun _ h => (ite_eq_left h).symm))
    (hy.congr (C.mem_on.mono fun _ h => (ite_eq_right h).symm))

@[nc] theorem ite [DecidablePred p] (hp : Runs m C p)
    (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => if p a then x a else y a) :=
  hp.ite_on (hx.on _) (hy.on _)

@[nc] theorem dite [DecidablePred p] (hp : Runs m C p)
    {x : ∀ a, p a → β} {y : ∀ a, ¬ p a → β}
    (hx : Runs m (C.pull (Subtype.val : {a // p a} → α)) (fun a => x a.val a.property))
    (hy : Runs m (C.pull (Subtype.val : {a // ¬ p a} → α)) (fun a => y a.val a.property)) :
    Runs m C (fun a => if h : p a then x a h else y a h) :=
  hp.cases
    (of_subtype_on (hx.congr (Eventually.of_forall fun a => (dite_eq_left a.property).symm)))
    (of_subtype_on (hy.congr (Eventually.of_forall fun a => (dite_eq_right a.property).symm)))

@[nc] theorem not (hp : Runs m C p) : Runs m C (fun a => ¬ p a) :=
  hp.cases
    (of_eventually_not (C.mem_on.mono fun _ h => (· h)))
    (of_eventually C.mem_on)

@[nc] theorem ne (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a ≠ y a) :=
  (hx.eq hy).not

@[nc] theorem and (hp : Runs m C p) (hq : Runs m C q) :
    Runs m C (fun a => p a ∧ q a) :=
  hp.cases
    ((hq.on _).iff_congr (C.mem_on.mono fun _ h => (and_iff_right h).symm))
    (of_eventually_not (C.mem_on.mono fun _ h h' => h h'.1))

@[nc] theorem or (hp : Runs m C p) (hq : Runs m C q) :
    Runs m C (fun a => p a ∨ q a) :=
  hp.cases
    (of_eventually (C.mem_on.mono fun _ => Or.inl))
    ((hq.on _).iff_congr (C.mem_on.mono fun _ h => (or_iff_right h).symm))

theorem imp (hp : Runs m C p) (hq : Runs m C q) :
    Runs m C (fun a => p a → q a) :=
  (hp.not.or hq).iff_congr (Eventually.of_forall fun _ => imp_iff_not_or.symm)

@[nc] theorem iff (hp : Runs m C p) (hq : Runs m C q) :
    Runs m C (fun a => p a ↔ q a) :=
  (hp.eq hq).iff_congr (Eventually.of_forall fun _ => ⟨Iff.of_eq, propext⟩)

@[nc] theorem decide [DecidablePred p] (hp : Runs m C p) :
    Runs m C (fun a => decide (p a)) :=
  of_encode (hp.encode.congr (Eventually.of_forall fun _ => code_prop _))

theorem of_decide [DecidablePred p] (h : Runs m C (fun a => Decidable.decide (p a))) :
    Runs m C p :=
  of_encode (h.encode.congr (Eventually.of_forall fun _ => (code_prop _).symm))

/-- Finite disjunction (no uniformity requirement over the fixed finite type). -/
theorem finite_exists [Finite γ] {q : γ → α → Prop} (h : ∀ i, Runs m C (q i)) :
    Runs m C (fun a => ∃ i, q i a) := by
  classical
  let := Fintype.ofFinite γ
  have h' (s : Finset γ) : Runs m C (fun a => ∃ i ∈ s, q i a) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, false_and]
      exact const _
    | insert i s _ ih =>
      simp only [Finset.exists_mem_insert]
      exact (h i).or ih
  simpa only [Finset.mem_univ, true_and] using h' Finset.univ

/-- Finitely many computable guards covering all valid cases suffice. -/
theorem cover [Finite γ] {p : γ → α → Prop} (hp : ∀ i, Runs m C (p i))
    (hc : ∀ᶠ a in C.l, ∃ i, p i a)
    (hx : ∀ i, Runs m (C.on {a | p i a}) x) : Runs m C x := by
  classical
  let := Fintype.ofFinite γ
  have h' (s : Finset γ) : Runs m (C.on {a | ∃ i ∈ s, p i a}) x := by
    induction s using Finset.induction_on with
    | empty =>
      refine of_false (C.eventually_on.mpr (Eventually.of_forall fun _ h => ?_))
      obtain ⟨_, h, _⟩ := h
      exact Finset.notMem_empty _ h
    | insert i s _ ih =>
      apply ((hp i).on _).cases
      · exact (hx i).lift (((Ext.on C _).trans (Ext.on _ _)).of_on (Ctx.mem_on _))
      · refine ih.lift (((Ext.on C _).trans (Ext.on _ _)).of_on ?_)
        refine (Ctx.eventually_on _).mpr (C.eventually_on.mpr
          (Eventually.of_forall fun a h hn => ?_))
        exact ((Finset.exists_mem_insert i s (fun j => p j a)).mp h).resolve_left hn
  exact (h' Finset.univ).lift ((Ext.refl C).of_on
    (hc.mono fun _ => Exists.imp fun _ h => ⟨Finset.mem_univ _, h⟩))

theorem finite_cases [Finite γ] [Encode γ] {z : α → γ} (h : Runs m C z)
    (hx : ∀ i, Runs m (C.on {a | z a = i}) x) :
    Runs m C x :=
  cover (fun i => h.eq (const i)) (Eventually.of_forall fun _ => ⟨_, rfl⟩) hx

theorem finite_bind [Finite β] (hx : Runs m C x) [Encode γ] {g : α → β → γ}
    (hg : ∀ i, Runs m C (fun a => g a i)) :
    Runs m C (fun a => g a (x a)) :=
  hx.finite_cases fun i => ((hg i).on _).congr
    (C.mem_on.mono fun _ h => (congrArg _ h).symm)

/-- Any function of a finite domain. -/
theorem finite [Finite β] (hx : Runs m C x) [Encode γ] (g : β → γ) :
    Runs m C (fun a => g (x a)) :=
  hx.finite_bind (g := fun _ => g) (fun _ => const _)

theorem finite_of_eq [Finite β] (h : ∀ i, Runs m C (fun a => x a = i)) :
    Runs m C x :=
  cover h (Eventually.of_forall fun _ => ⟨_, rfl⟩)
    fun i => (const i).congr (C.mem_on.mono fun _ => Eq.symm)

@[nc] theorem bool_not {f : α → Bool} (hf : Runs m C f) :
    Runs m C (fun a => Bool.not (f a)) :=
  hf.finite _

@[nc] theorem bool_and {f g : α → Bool} (hf : Runs m C f) (hg : Runs m C g) :
    Runs m C (fun a => Bool.and (f a) (g a)) :=
  hf.finite_bind (g := fun a b => Bool.and b (g a)) (fun b => hg.finite (Bool.and b))

@[nc] theorem bool_or {f g : α → Bool} (hf : Runs m C f) (hg : Runs m C g) :
    Runs m C (fun a => Bool.or (f a) (g a)) :=
  hf.finite_bind (g := fun a b => Bool.or b (g a)) (fun b => hg.finite (Bool.or b))

@[nc] theorem bool_xor {f g : α → Bool} (hf : Runs m C f) (hg : Runs m C g) :
    Runs m C (fun a => Bool.xor (f a) (g a)) :=
  hf.finite_bind (g := fun a b => Bool.xor b (g a)) (fun b => hg.finite (Bool.xor b))

@[nc] theorem bool_toNat {f : α → Bool} (hf : Runs m C f) :
    Runs m C (fun a => Bool.toNat (f a)) :=
  hf.finite _

@[nc] theorem beq [BEq β] [LawfulBEq β] (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a == y a) := by
  classical
  exact (hx.eq hy).decide.congr (Eventually.of_forall fun _ => by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, beq_iff_eq])

@[nc] theorem bne [BEq β] [LawfulBEq β] (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => x a != y a) :=
  (hx.beq hy).bool_not

@[nc] theorem cond {f : α → Bool} (hf : Runs m C f) (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => cond (f a) (x a) (y a)) :=
  hf.finite_bind (g := fun a b => _root_.cond b (x a) (y a)) (by
    rintro (_|_)
    · exact hy
    · exact hx)

@[nc] theorem finMk {k : ℕ} {f : α → ℕ} (h : Runs m C f) {hb : ∀ a, f a < k} :
    Runs m C (fun a => (⟨f a, hb a⟩ : Fin k)) :=
  h

@[nc] theorem finVal {k : ℕ} {f : α → Fin k} (h : Runs m C f) :
    Runs m C (fun a => (f a).val) :=
  h

@[nc] theorem subtypeMk {s : β → Prop} (h : Runs m C x) {hb : ∀ a, s (x a)} :
    Runs m C (fun a => (⟨x a, hb a⟩ : Subtype s)) :=
  h

@[nc] theorem subtypeVal {s : β → Prop} {f : α → Subtype s} (h : Runs m C f) :
    Runs m C (fun a => (f a).val) :=
  h

theorem polySize {w : α → ℕ} (h : Runs m C w) :
    C.Poly (fun a => (w a).size) := h.small

end Runs

end OAI.MathematicalPhysics.NewtonianGravity.NC

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.FP
public import Mathlib.Tactic.FunProp

/-!
# Basic FP library

Automation for the grammar in `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.FP`.
Operations on propositions, tuples and lists; bounded quantifiers;
bounded recursion.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

attribute [fun_prop] F
attribute [fun_prop] F.comp F.ident F.const F.pair

instance : Code Bool := .copy Equiv.propEquivBool.symm

theorem Code.nonempty {α} (a : Code α) : Nonempty α := by
  induction a with
  | nat | int | rat | prop => exact inferInstance
  | list => exact ⟨[]⟩
  | pair _ _ ha hb => exact ⟨(Classical.choice ha, Classical.choice hb)⟩
  | copyFrom _ e hb => exact hb.map e.symm

def defaultOf (α : Type) [a : Code α] : α := Classical.choice a.nonempty

variable {α β γ : Type} [Code α] [Code β] [Code γ]

open scoped Classical

theorem F.congr {f g : α → β} (hf : F f) (h : ∀ x, f x = g x) : F g := funext h ▸ hf

@[fun_prop] theorem F.fst {f : α → β × γ} (hf : F f) : F (fun x => (f x).1) :=
  first.comp hf

@[fun_prop] theorem F.snd {f : α → β × γ} (hf : F f) : F (fun x => (f x).2) :=
  second.comp hf

@[fun_prop] theorem F.eq {f g : α → β} (hf : F f) (hg : F g) :
    F (fun x => f x = g x) := equal.comp (hf.pair hg)

@[fun_prop] theorem F.ite {p : α → Prop} [d : DecidablePred p] {f g : α → β}
    (hp : F p) (hf : F f) (hg : F g) :
    F (fun x => @_root_.ite _ (p x) (d x) (f x) (g x)) :=
  (select.comp (hp.pair (hf.pair hg))).congr (by
    intro x
    by_cases h : p x <;> simp [h])

@[fun_prop] theorem F.decision {p : α → Prop} [d : DecidablePred p] (hp : F p) :
    F (fun x => @Decidable.decide (p x) (d x)) := by
  apply F.congr (f := fun x => if p x then true else false)
  · fun_prop
  · intro x
    by_cases h : p x <;> simp [h]

@[fun_prop] theorem F.not {p : α → Prop} (hp : F p) : F (fun x => ¬ p x) :=
  (hp.eq (.const False)).congr (by simp)

@[fun_prop] theorem F.and {p q : α → Prop} (hp : F p) (hq : F q) : F (fun x => p x ∧ q x) :=
  (hp.ite hq (.const False)).congr (by intro x; by_cases h : p x <;> simp [h])

@[fun_prop] theorem F.or {p q : α → Prop} (hp : F p) (hq : F q) : F (fun x => p x ∨ q x) :=
  (hp.ite (.const True) hq).congr (by intro x; by_cases h : p x <;> simp [h])

@[fun_prop] theorem F.iff {p q : α → Prop} (hp : F p) (hq : F q) : F (fun x => p x ↔ q x) :=
  (hp.eq hq).congr (by simp)

@[fun_prop] theorem F.ne {f g : α → β} (hf : F f) (hg : F g) :
    F (fun x => f x ≠ g x) := (hf.eq hg).not

/-- Implication (alias for automation). -/
def Imp (p q : Prop) : Prop := p → q

@[fun_prop] theorem F.imp {p q : α → Prop} (hp : F p) (hq : F q) : F (fun x => Imp (p x) (q x)) :=
  (hp.not.or hq).congr (by simp [Imp, imp_iff_not_or])

@[fun_prop] theorem F.length {s : α → List β} (hs : F s) :
    F (fun x => (s x).length) := len.comp hs

@[fun_prop] theorem F.cons {f : α → β} {s : α → List β} (hf : F f) (hs : F s) :
    F (fun x => f x :: s x) := push.comp (hf.pair hs)

@[fun_prop] theorem F.getElemD {s : α → List β} {i : α → ℕ} {d : α → β}
    (hs : F s) (hi : F i) (hd : F d) :
    F (fun x => (s x)[i x]?.getD (d x)) :=
  read.comp (hs.pair (hi.pair hd))

@[fun_prop] theorem F.getD {s : α → List β} {i : α → ℕ} {d : α → β}
    (hs : F s) (hi : F i) (hd : F d) :
    F (fun x => (s x).getD (i x) (d x)) := hs.getElemD hi hd

@[fun_prop] theorem F.headD {s : α → List β} {d : α → β} (hs : F s) (hd : F d) :
    F (fun x => (s x).headD (d x)) :=
  (hs.getElemD (.const 0) hd).congr (by intro x; cases s x <;> rfl)

@[fun_prop] theorem F.flatten {s : α → List (List β)} (hs : F s) :
    F (fun x => (s x).flatten) := join.comp hs

@[fun_prop] theorem F.append {s t : α → List β} (hs : F s) (ht : F t) :
    F (fun x => s x ++ t x) :=
  (hs.cons (ht.cons (.const []))).flatten.congr (by simp)

theorem F.tabulate {f : α → ℕ → β} {n : α → ℕ}
    (hn : F n) (hf : F (fun x : α × ℕ => f x.1 x.2)) :
    F (fun x => (List.range (n x)).map (f x)) :=
  (enumerate hf).comp (ident.pair hn)

@[fun_prop] theorem F.range {n : α → ℕ} (hn : F n) :
    F (fun x => List.range (n x)) := by
  simpa using hn.tabulate (f := fun _ i => i) second

@[fun_prop] theorem F.map {s : α → List β} {f : α → β → γ}
    (hs : F s) (hf : F (fun x : α × β => f x.1 x.2)) :
    F (fun x => (s x).map (f x)) := by
  apply (hs.length.tabulate
    (f := fun x i => f x ((s x)[i]?.getD (defaultOf β))) (by fun_prop)).congr
  intro x
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hil : i < (s x).length := by simpa using hi'
    simp [hil]

@[fun_prop] theorem F.flatMap {s : α → List β} {f : α → β → List γ}
    (hs : F s) (hf : F (fun x : α × β => f x.1 x.2)) :
    F (fun x => (s x).flatMap (f x)) := (hs.map hf).flatten

@[fun_prop] theorem F.filter {s : α → List β} {p : α → β → Bool}
    (hs : F s) (hp : F (fun x : α × β => p x.1 x.2)) :
    F (fun x => (s x).filter (p x)) := by
  apply (hs.flatMap (f := fun x b => if p x b then [b] else []) (by fun_prop)).congr
  intro x
  induction s x with
  | nil => rfl
  | cons b s ih =>
    cases h : p x b <;> simp [ih, h]

@[fun_prop] theorem F.countP {s : α → List β} {p : α → β → Bool}
    (hs : F s) (hp : F (fun x : α × β => p x.1 x.2)) :
    F (fun x => (s x).countP (p x)) :=
  ((hs.filter hp).length).congr (by simp [List.countP_eq_length_filter])

@[fun_prop] theorem F.replicate {n : α → ℕ} {b : α → β} (hn : F n) (hb : F b) :
    F (fun x => List.replicate (n x) (b x)) :=
  (hn.tabulate (f := fun x _ => b x) (hb.comp first)).congr fun _ => by simp

@[fun_prop] theorem F.sum_nat {s : α → List ℕ} (hs : F s) :
    F (fun x => (s x).sum) :=
  (hs.map (f := fun _ n => List.range n) second.range).flatten.length.congr fun x => by
    simp [List.length_flatten, List.map_map, Function.comp_def]

/-- Bounded quantifiers (aliases for automation). -/
def AllIn {β : Type} (s : List β) (p : β → Prop) : Prop := ∀ b ∈ s, p b

def ExIn {β : Type} (s : List β) (p : β → Prop) : Prop := ∃ b ∈ s, p b

def AllLt (n : ℕ) (p : ℕ → Prop) : Prop := ∀ b < n, p b

def ExLt (n : ℕ) (p : ℕ → Prop) : Prop := ∃ b < n, p b

@[fun_prop] theorem F.allIn {s : α → List β} {p : α → β → Prop}
    (hs : F s) (hp : F (fun x : α × β => p x.1 x.2)) :
    F (fun x => AllIn (s x) (p x)) := by
  apply F.congr (f := fun x => (s x).filter (fun b => decide (¬ p x b)) = [])
  · fun_prop
  · simp [List.filter_eq_nil_iff, AllIn]

@[fun_prop] theorem F.exIn {s : α → List β} {p : α → β → Prop}
    (hs : F s) (hp : F (fun x : α × β => p x.1 x.2)) :
    F (fun x => ExIn (s x) (p x)) :=
  (hs.allIn (p := fun x b => ¬ p x b) hp.not).not.congr (by simp [AllIn, ExIn])

@[fun_prop] theorem F.allLt {n : α → ℕ} {p : α → ℕ → Prop}
    (hn : F n) (hp : F (fun x : α × ℕ => p x.1 x.2)) :
    F (fun x => AllLt (n x) (p x)) :=
  (hn.range.allIn hp).congr (by simp [AllIn, AllLt])

@[fun_prop] theorem F.exLt {n : α → ℕ} {p : α → ℕ → Prop}
    (hn : F n) (hp : F (fun x : α × ℕ => p x.1 x.2)) :
    F (fun x => ExLt (n x) (p x)) :=
  (hn.range.exIn hp).congr (by simp [ExIn, ExLt])

@[fun_prop] theorem F.mem {s : α → List β} {f : α → β} (hs : F s) (hf : F f) :
    F (fun x => f x ∈ s x) :=
  (hs.exIn (p := fun x b => b = f x) (by fun_prop)).congr (by simp [ExIn])

@[fun_prop] theorem F.list_all {s : α → List β} {p : α → β → Bool}
    (hs : F s) (hp : F (fun x : α × β => p x.1 x.2)) :
    F (fun x => (s x).all (p x)) := by
  apply F.congr (f := fun x => decide (AllIn (s x) (fun b => p x b)))
  · fun_prop
  · intro x; simp [AllIn, List.all_eq]

@[fun_prop] theorem F.list_any {s : α → List β} {p : α → β → Bool}
    (hs : F s) (hp : F (fun x : α × β => p x.1 x.2)) :
    F (fun x => (s x).any (p x)) := by
  apply F.congr (f := fun x => decide (ExIn (s x) (fun b => p x b)))
  · fun_prop
  · intro x; simp [ExIn, List.any_eq]

/-- First match in a list (fallback as first argument). -/
def seek {β : Type} (d : β) (s : List β) (p : β → Prop) : β := (s.filter fun b => decide (p b)).headD d

theorem seek_spec {β : Type} (d : β) {s : List β} {p : β → Prop} (h : ∃ b ∈ s, p b) :
    seek d s p ∈ s ∧ p (seek d s p) := by
  have hh : seek d s p ∈ s.filter (fun b => decide (p b)) := by
    rcases h with ⟨b, hb⟩
    have : b ∈ s.filter (fun b => decide (p b)) := by simpa
    unfold seek
    generalize List.filter .. = t at *
    cases t <;> simp_all
  simpa using hh

@[fun_prop] theorem F.seekF {d : α → β} {s : α → List β} {p : α → β → Prop}
    (hd : F d) (hs : F s) (hp : F (fun x : α × β => p x.1 x.2)) :
    F (fun x => seek (d x) (s x) (p x)) := by
  unfold BSDSpec.FP.seek
  fun_prop

/-- Certify a function by a polynomial-time graph check and containing list of candidates. -/
theorem F.of_test {f : α → β} {s : α → List β} {p : α → β → Prop}
    (hs : F s) (hp : F (fun x : α × β => p x.1 x.2))
    (hex : ∀ x, ∃ b ∈ s x, p x b)
    (hu : ∀ x, ∀ b ∈ s x, p x b → b = f x) : F f :=
  ((const (defaultOf β)).seekF hs hp).congr fun x => by
    exact (seek_spec _ (hex x)).elim (hu x _)

/-- Bounded integer recursion. -/
def scan (b : ℤ) (step : ℕ → ℤ → ℤ) (init : ℤ) : ℕ → ℤ
  | 0 => init
  | n+1 => max (-b) (min b (step n (scan b step init n)))

omit [Code α] in
private theorem length_tape (g : α × List ℤ → ℤ) (x : α) (b : ℤ) (n : ℕ) :
    (tape g x b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tape, ih]

@[fun_prop] theorem F.scanF {b init : α → ℤ} {step : α → ℕ → ℤ → ℤ} {n : α → ℕ}
    (hb : F b) (hs : F (fun x : α × ℕ × ℤ => step x.1 x.2.1 x.2.2)) (hi : F init) (hn : F n) :
    F (fun x => scan (b x) (step x) (init x) (n x)) := by
  let g (x : α × List ℤ) := step x.1 x.2.length (x.2.headD (init x.1))
  have hg : F g := by unfold g; fun_prop
  have hp := (hg.recur.comp (ident.pair (hb.pair hn))).headD hi
  apply hp.congr
  intro x
  induction n x with
  | zero => rfl
  | succ k ih =>
    rw [scan, ← ih, tape, List.headD_cons]
    dsimp [g]
    rw [length_tape]

theorem F.rec_of_step (val : α → ℕ → ℤ) (b : α → ℤ)
    (step : α → ℕ → ℤ → ℤ) {n : α → ℕ}
    (hb : F b) (hs : F (fun x : α × ℕ × ℤ => step x.1 x.2.1 x.2.2))
    (hi : F (fun x => val x 0)) (hn : F n)
    (hr : ∀ x, ∀ i < n x, step x i (val x i) = val x (i+1))
    (hw : ∀ x, ∀ i < n x, |val x (i+1)| ≤ b x) :
    F (fun x => val x (n x)) := by
  apply (hb.scanF (step := step) hs hi hn).congr
  intro x
  suffices ∀ k ≤ n x, scan (b x) (step x) (val x 0) k = val x k from this _ le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan, ih (by omega), hr x k hk]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hw x k hk)
    rw [min_eq_right h₂, max_eq_right h₁]

/-! ### Re-encoding

Make the instance via `instance : Code α := .copy e`, e.g. using a
product for a custom structure. The `F.copy`/`F.uncopy` constructors
then give fast encoding/decoding functions; the lemmas below are short
ways to prove `F` by composition using them. Register the constructor
and projections with `fun_prop`.
-/

theorem out_copy {δ : Type} (e : δ ≃ β) {f : α → δ} (h : F (fun x => e (f x))) :
    @F α δ _ (.copy e) f := by
  let : Code δ := .copy e
  exact ((F.uncopy e).comp h).congr (by simp)

theorem in_copy {δ : Type} (e : δ ≃ β) {f : δ → α} (h : F (fun x => f (e.symm x))) :
    @F δ α (.copy e) _ f := by
  let : Code δ := .copy e
  exact (h.comp (F.copy e)).congr (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Presentation

/-!
# Presentation with one- and two-coordinate relations

Each letter uses one or two slots for its mesh expansion and is basic
(soft) or linear in auxiliaries. Availability in a realization is
checked as usual on the shift itself (which may take fewer slots).

We arrange the relations by sets of at most two slots *for certification*.
The criterion on their shape is that they can be composed on those slots
at linear budget one, counting non-soft letter occurrences per monomial.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops


namespace Box
variable {d : Type} {D : Finset d} {B C : Box d}

def On (D : Finset d) (B : Box d) : Prop := ∀ i ∉ D, B i = 0

lemma On.of_le (h : C.On D) (hle : B ≤ C) : B.On D := by
  intro i hi
  obtain ⟨hl,hr⟩ := h i hi ▸ hle i
  apply le_antisymm
  · exact ⟨hl,hr⟩
  · exact ⟨(B i).fst_le_snd.trans hr,hl.trans (B i).fst_le_snd⟩

lemma On.add (h : B.On D) (k : C.On D) : (B+C).On D :=
  fun i hi => by simp [h i hi,k i hi]

lemma On.put (h : B.On D) {i} (hi : i ∈ D) (s) : (B.put i s).On D :=
  fun j hj => by rw [put_other (ne_of_mem_of_not_mem hi hj).symm, h j hj]


lemma on_zero : On D 0 := fun _ _ => rfl

lemma on_only {i} (hi : i ∈ D) {s} : (only i s).On D := on_zero.put hi _

lemma on_mix_zero : (mix D B 0).On D := fun _ => mix_notMem

lemma On.mix_eq (h : B.On D) : mix D B 0 = B := by
  funext i; by_cases e : i ∈ D
  · exact mix_mem e
  · simp [e,h i e]

lemma On.add_mix (h : B.On D) (C F) : B + mix D C F = mix D (B+C) F := by
  conv_lhs => rw [← h.mix_eq, mix_add_mix, zero_add]

lemma On.mix_add (h : C.On D) (B F) : mix D B F + C = mix D (B+C) F := by
  rw [add_comm,h.add_mix,add_comm C B]

lemma mix_put {i} (hi : i ∈ D) {s} :
    mix D (B.put i s) C = (mix D B C).put i s := by
  funext j; by_cases e : j = i
  · simp [e,hi]
  · simp [put, mix, e]

lemma mix_put_off {i} (hi : i ∉ D) {s} :
    mix D B (C.put i s) = (mix D B C).put i s := by
  funext j; by_cases e : j = i
  · simp [e,hi]
  · simp [put, mix, e]

end Box

open MvPolynomial

variable {d : Type}

/-- Formula shapes with a linear budget. -/
inductive Form {α : Type} (soft : Set α) (allowed : α → Prop) :
    ℕ → MvPolynomial α ℚ → Prop
  | zero {n} : Form soft allowed n 0
  | one {n} : Form soft allowed n 1
  | X (v) {n} : allowed v → (n = 0 → v ∈ soft) →
      Form soft allowed n (MvPolynomial.X v)
  | sub {n x y} : Form soft allowed n x → Form soft allowed n y → Form soft allowed n (x-y)
  | mul {n m k x y} : Form soft allowed n x → Form soft allowed m y → n + m ≤ k →
      Form soft allowed k (x*y)

variable {α : Type} {soft : Set α} {allowed : α → Prop} {n : ℕ} {x y : MvPolynomial α ℚ}

namespace Form

lemma X₀ {v} (h : allowed v) (hs : v ∈ soft) :
    Form soft allowed 0 (MvPolynomial.X v) :=
  .X v h (fun _ => hs)

lemma X₁ {v} (h : allowed v) :
    Form soft allowed 1 (MvPolynomial.X v) :=
  .X v h (by simp)

lemma add (h : Form soft allowed n x) (k : Form soft allowed n y) :
    Form soft allowed n (x+y) := by simpa using h.sub (.sub .zero k)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial α ℚ}
    (h : ∀ i ∈ s, Form soft allowed n (f i)) :
    Form soft allowed n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) .zero h

lemma vars (h : Form soft allowed n x) : ∀ v ∈ x.vars, allowed v := by
  classical
  induction h with
  | zero => simp
  | one => simp
  | X v h _ => simpa
  | sub _ _ ha hb =>
    intro v hv
    exact (Finset.mem_union.mp (vars_sub_subset _ hv)).elim (ha v) (hb v)
  | mul _ _ _ ha hb =>
    intro v hv
    exact (Finset.mem_union.mp (vars_mul _ _ hv)).elim (ha v) (hb v)

end Form

structure Riff (d : Type) where
  Letter : Type
  shift : Letter → Box d
  soft : Set Letter
  slots : Letter → Finset d
  card (v) : (slots v).card ≤ 2
  slim {v} : v ∈ soft → (slots v).card ≤ 1
  on (v) : (shift v).On (slots v)
  eqn : Finset d → MvPolynomial Letter ℚ → Prop
  bound {D p} : eqn D p → D.card ≤ 2
  shape {D p} : eqn D p → Form soft (fun v => slots v ⊆ D) 1 p

namespace Riff

variable (r : Riff d)

def presentation : Presentation d where
  Letter := r.Letter
  shift := r.shift
  EqIdx := Σ D : Finset d, {p // r.eqn D p}
  rel e := e.2.val
  uses e := e.2.val.vars
  vars _ := le_rfl

lemma relates {D x y} (h : r.eqn D (x - y)) :
    r.presentation.Relates D x y := by
  refine ⟨⟨D,x-y,h⟩,?_,rfl⟩
  intro v hv i hi
  exact r.on v i (fun e => hi ((r.shape h).vars v hv e))

end Riff

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

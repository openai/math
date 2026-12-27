module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Factor
public import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Filter
open scoped RealInnerProductSpace

/-!
Polynomial systems as in H: taps of polynomial signals (formal row
variables). Rows indexed in a possibly infinite ambient type; inactive
rows do not count in the factor's equivalence class. Temperature and
array coefficients are separate, so we can specialize the same system
at different temperatures or prices.

Data for the system is a list of taps (order doesn't matter but **multiplicity
matters** for exact Factor identity) called a `Bose`. The assignment of pairs
to rows is a separate argument, not part of the `Bose`.
-/

/-- A polynomial signal. -/
abbrev Signal (R K Λ : Type) [CommSemiring K] := Λ → MvPolynomial R K

/-- Signal tapped at given pair -/
abbrev Tap (P R K Λ : Type) [CommSemiring K] := Signal R K Λ × Pair P

/-- List of taps -/
abbrev Bose (P R K Λ : Type) [CommSemiring K] := List (Tap P R K Λ)

variable {R S K Λ Γ P Q : Type}

section
variable [CommSemiring K]

namespace Signal

/-- Row signal -/
def X (r : R) : Signal R K Λ := fun _ => MvPolynomial.X r

/-- Constant-in-rows signal -/
def C : (Λ → K) →+* Signal R K Λ where
  toFun a l := MvPolynomial.C (a l)
  map_zero' := by ext l : 1; simp
  map_one' := by ext l : 1; simp
  map_add' a b := by ext l : 1; simp
  map_mul' a b := by ext l : 1; simp

@[simp] lemma X_apply (r : R) (l : Λ) :
    (X r : Signal R K Λ) l = MvPolynomial.X r := rfl
@[simp] lemma C_apply (a : Λ → K) (l : Λ) :
    (C a : Signal R K Λ) l = MvPolynomial.C (a l) := rfl

def rename (f : R → S) : Signal R K Λ →+* Signal S K Λ :=
  RingHom.pi fun l => (MvPolynomial.rename f).toRingHom.comp (Pi.evalRingHom _ l)

def pull (g : Γ → Λ) : Signal R K Λ →+* Signal R K Γ :=
  RingHom.pi fun l => Pi.evalRingHom _ (g l)

def mapCoeff {L : Type} [CommSemiring L] (f : K →+* L) :
    Signal R K Λ →+* Signal R L Λ :=
  RingHom.pi fun l => (MvPolynomial.map f).comp (Pi.evalRingHom _ l)

variable (z w : Signal R K Λ)

@[simp] lemma rename_apply (f : R → S) (l) :
    rename f z l = MvPolynomial.rename f (z l) := rfl
@[simp] lemma pull_apply (g : Γ → Λ) (l) : pull g z l = z (g l) := rfl
@[simp] lemma mapCoeff_apply {L : Type} [CommSemiring L] (f : K →+* L) (l) :
    mapCoeff f z l = MvPolynomial.map f (z l) := rfl

@[simp] lemma rename_X (f : R → S) (r) :
    rename f (X r) = (X (f r) : Signal S K Λ) := by ext l : 1; simp
@[simp] lemma rename_C (f : R → S) (a : Λ → K) :
    rename f (C a) = C a := by ext l : 1; simp
@[simp] lemma pull_X (g : Γ → Λ) (r : R) :
    pull g (X r) = (X r : Signal R K Γ) := rfl
@[simp] lemma pull_C (g : Γ → Λ) (a : Λ → K) :
    pull g (C a) = (C (fun l => a (g l)) : Signal R K Γ) := rfl

@[simp] lemma mapCoeff_X {L : Type} [CommSemiring L] (f : K →+* L) (r) :
    mapCoeff f (X r) = (X r : Signal R L Λ) := by ext l : 1; simp
@[simp] lemma mapCoeff_C {L : Type} [CommSemiring L] (f : K →+* L) (a : Λ → K) :
    mapCoeff f (C a) = (C (fun l => f (a l)) : Signal R L Λ) := by ext l : 1; simp

/-- Active rows -/
def vars : Set R := {r | ∃ l, r ∈ (z l).vars}

lemma mem_vars (r) : r ∈ vars z ↔ ∃ l, r ∈ (z l).vars := Iff.rfl

lemma finite_vars [Finite Λ] : (vars z).Finite := by
  refine (Set.finite_iUnion (fun l => (z l).vars.finite_toSet)).subset ?_
  rintro _ h; exact Set.mem_iUnion.mpr h

lemma vars_X [Nontrivial K] (r) :
    vars (X r : Signal R K Λ) ⊆ {r} := by
  simp [vars, MvPolynomial.vars_X, Set.subset_def]
@[simp] lemma vars_C (a : Λ → K) :
    vars (C a : Signal R K Λ) = ∅ := by
  simp [vars, MvPolynomial.vars_C]
@[simp] lemma vars_zero : vars (0 : Signal R K Λ) = ∅ := by
  rw [←map_zero C,vars_C]

lemma vars_add : vars (z + w) ⊆ vars z ∪ vars w := by
  classical
  rintro r ⟨l,h⟩
  rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset (z l) (w l) h) with h|h
  · exact .inl ⟨l,h⟩
  · exact .inr ⟨l,h⟩

lemma vars_mul : vars (z * w) ⊆ vars z ∪ vars w := by
  classical
  rintro r ⟨l,h⟩
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul (z l) (w l) h) with h|h
  · exact .inl ⟨l,h⟩
  · exact .inr ⟨l,h⟩

lemma vars_sum {ι : Type*} {a : Finset ι} {x : ι → Signal R K Λ}
    {s} (h : ∀ i ∈ a, vars (x i) ⊆ s) : vars (∑ i ∈ a, x i) ⊆ s := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi]
    exact (vars_add ..).trans (Set.union_subset
      (h _ (Finset.mem_insert_self ..))
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma vars_pull (g : Γ → Λ) : vars (pull g z) ⊆ vars z := by
  rintro r ⟨l,h⟩; exact ⟨g l,h⟩

lemma vars_rename (f : R → S) : vars (rename f z) ⊆ f '' vars z := by
  rintro r ⟨l,h⟩
  obtain ⟨i,hi,rfl⟩ := MvPolynomial.mem_vars_rename f (z l) h
  exact ⟨i,⟨l,hi⟩,rfl⟩

end Signal

namespace Bose

variable (s : Bose P R K Λ)

/-- Active rows -/
def vars (s : Bose P R K Λ) : Set R := {r | ∃ a ∈ s, r ∈ a.1.vars}

lemma mem_vars (r) : r ∈ vars s ↔ ∃ a ∈ s, r ∈ a.1.vars := Iff.rfl
@[simp] lemma vars_nil : vars ([] : Bose P R K Λ) = ∅ := by simp [vars]
@[simp] lemma vars_cons (a) : vars (a :: s) = a.1.vars ∪ vars s := by ext; simp [mem_vars]

@[simp] lemma vars_append (s') : vars (s ++ s') = vars s ∪ vars s' := by
  ext; simp [mem_vars,or_and_right,exists_or]

lemma finite_vars [Finite Λ] : (vars s).Finite := by
  induction s with
  | nil => simp
  | cons a _ ih => simpa using a.1.finite_vars.union ih

def rename (f : R → S) (s : Bose P R K Λ) : Bose P S K Λ :=
  s.map fun a => (Signal.rename f a.1,a.2)

def pull (g : Γ → Λ) (s : Bose P R K Λ) : Bose P R K Γ :=
  s.map fun a => (Signal.pull g a.1,a.2)

def mapCoeff {L : Type} [CommSemiring L] (f : K →+* L) (s : Bose P R K Λ) :
    Bose P R L Λ :=
  s.map fun a => (Signal.mapCoeff f a.1,a.2)

def move (f : Pair P → Pair Q) (s : Bose P R K Λ) : Bose Q R K Λ :=
  s.map fun a => (a.1,f a.2)

lemma vars_rename (f : R → S) : vars (rename f s) ⊆ f '' vars s := by
  rintro r ⟨a,ha',h⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨i,hi,rfl⟩ := a.1.vars_rename f h
  exact ⟨i,⟨a,ha,hi⟩,rfl⟩

lemma vars_pull (g : Γ → Λ) : vars (pull g s) ⊆ vars s := by
  rintro r ⟨a,ha',h⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ha'
  exact ⟨a,ha,a.1.vars_pull g h⟩

@[simp] lemma vars_move (f : Pair P → Pair Q) :
  vars (move f s) = vars s := by simp [vars,move]

end Bose
end

namespace Format

/-- Degree legs, possibly infinitely many -/
def degrees (x : R → P) : Format P (R →₀ ℕ) where
  agrees p a b := ∀ r, x r = p → a r = b r
  equivalence _ := ⟨fun _ _ _ => rfl, fun h _ e => (h _ e).symm,
                       fun h g _ e => (h _ e).trans (g _ e)⟩
  sep h := Finsupp.ext fun r => h _ _ rfl
  finite a b := by
    classical
    refine ((a.support ∪ b.support).finite_toSet.image x).subset ?_
    intro p hp
    by_contra e
    refine hp (fun r hr => ?_)
    have : r ∉ a.support ∪ b.support := fun h => e ⟨r,h,hr⟩
    simp at this
    exact this.1.trans this.2.symm
  exists_mix s a b := by
    classical
    refine ⟨a.filter (fun r => x r ∈ s) + b.filter (fun r => x r ∉ s), ?_, ?_⟩ <;>
      rintro _ h r rfl <;> simp [h]

@[simp] lemma degrees_agrees (x : R → P) (p a b) :
    (degrees x).agrees p a b ↔ ∀ r, x r = p → a r = b r := Iff.rfl

@[simp] lemma map_degrees (x : R → P) (f : P → Q) :
    (degrees x).map f = degrees (fun r => f (x r)) := by
  ext
  simp only [map_agrees,degrees_agrees]
  exact ⟨fun h _ e => h _ e _ rfl, fun h _ e _ e' => h _ (e' ▸ e)⟩

lemma degrees_asep (x : R → P) {A : Type*} [AddCommMonoid A]
    (f : (R →₀ ℕ) → A) (hf : ∀ a b, f (a+b) = f a + f b) :
    (degrees x).ASep f := by
  intro s a b
  rw [←hf,←hf]; congr 1
  ext r
  simp only [Finsupp.add_apply]
  by_cases h : x r ∈ s
  · rw [(degrees x).mix_in h r rfl, (degrees x).mix_in h r rfl]
  · rw [(degrees x).mix_out h r rfl, (degrees x).mix_out h r rfl, add_comm]

end Format

namespace Bose

/-! Array definition on a family indexed by a finite type. -/

/-- Layout on row degrees -/
def rows (t : ℝ) (ρ : R → Pair P) : Layout P (R →₀ ℕ) where
  fmt := Format.degrees (fun r => (ρ r).1)
  score n := n.sum fun r k => -(ρ r).2 / t * k
  sep := Format.degrees_asep _ _ fun _ _ =>
    Finsupp.sum_add_index' (by simp) (by simp [mul_add])

@[simp] lemma rows_fmt (t : ℝ) (ρ : R → Pair P) :
    (rows t ρ).fmt = Format.degrees (fun r => (ρ r).1) := rfl
@[simp] lemma rows_score (t : ℝ) (ρ : R → Pair P) (n) :
    (rows t ρ).score n = n.sum fun r k => -(ρ r).2 / t * k := rfl

section
variable {I : Type} [Fintype I]

/-- Layout on tap degrees -/
def taps (t : ℝ) (τ : I → Pair P) : Layout P (I → ℕ) :=
  Layout.legs (fun i => (τ i).1) (fun i k => (τ i).2 / t * k)

@[simp] lemma taps_fmt (t : ℝ) (τ : I → Pair P) :
    (taps t τ).fmt = Format.legs (fun i => (τ i).1) := rfl
@[simp] lemma taps_score (t : ℝ) (τ : I → Pair P) (m) :
    (taps t τ).score m = ∑ i, (τ i).2 / t * m i := rfl

variable [CommSemiring K]

/-- Coefficient array -/
def entry (z : I → Signal R K Λ) (l : Λ) (w : (I → ℕ) × (R →₀ ℕ)) : K :=
  AddMonoidAlgebra.coeff (∏ i, z i l ^ w.1 i) w.2

/-- Factor of a family of taps -/
def family (t : ℝ) (ρ : R → Pair P) (z : I → Signal R K Λ) (τ : I → Pair P) :
    Factor P K Λ :=
  Factor.of ((taps t τ).prod (rows t ρ)) (entry z)

end

variable [CommSemiring K]

/-- Factor of a Bose system. -/
def fac (t : ℝ) (ρ : R → Pair P) (s : Bose P R K Λ) : Factor P K Λ :=
  family t ρ (fun i => (s.get i).1) (fun i => (s.get i).2)

end Bose

@[simp] lemma Signal.vars_neg [CommRing K] (z : Signal R K Λ) :
    vars (-z) = vars z := by simp [vars]

/-! Interpolation syntax -/

inductive Zip3 {A B C : Type*} (r : A → B → C → Prop) :
    List A → List B → List C → Prop
  | nil : Zip3 r [] [] []
  | cons {a b c l m n} : r a b c → Zip3 r l m n → Zip3 r (a::l) (b::m) (c::n)

namespace Zip3
variable {A B C : Type*} {r : A → B → C → Prop} {l m n}

lemma append (h : Zip3 r l m n) {l' m' n'} (h' : Zip3 r l' m' n') :
    Zip3 r (l++l') (m++m') (n++n') := by
  induction h with
  | nil => exact h'
  | cons g _ ih => exact .cons g ih

lemma of_map {D : Type*} {a b c} {w : List D}
    (h : ∀ d ∈ w, r (a d) (b d) (c d)) :
    Zip3 r (w.map a) (w.map b) (w.map c) := by
  induction w with
  | nil => exact .nil
  | cons d w ih =>
    exact .cons (h d (by simp)) (ih (fun _ hd => h _ (List.mem_cons_of_mem _ hd)))

lemma of_refl {s : A → A → A → Prop} (h : ∀ a ∈ l, s a a a) :
    Zip3 s l l l := by
  simpa using (of_map (a := id) (b := id) (c := id) h)

end Zip3

section
variable [PseudoMetricSpace P]

def Pair.Interp (u : ℝ) (a b c : Pair P) : Prop :=
  Step u a.1 b.1 c.1 ∧ c.2 = (1-u)*a.2 + u*b.2

lemma Pair.Interp.refl (u : ℝ) (a : Pair P) : Pair.Interp u a a a :=
  ⟨Step.refl ..,by simp [sub_mul]⟩

variable [CommSemiring K]

def Tap.Interp (u : ℝ) (a b c : Tap P R K Λ) : Prop :=
  a.1 = b.1 ∧ a.1 = c.1 ∧ Pair.Interp u a.2 b.2 c.2

lemma Tap.Interp.refl (u : ℝ) (a : Tap P R K Λ) :
    Tap.Interp u a a a := ⟨rfl,rfl,.refl ..⟩

end

/-- At a frequency, sums and differences of signals tapped high enough. -/
def Bose.span {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CommRing K] (s : Bose P R K Λ) (f : E → P) (q : E) (h : ℝ) :
    AddSubgroup (Signal R K Λ) :=
  AddSubgroup.closure {z | ∃ a : Pair E, (z,a.mapX f) ∈ s ∧ h ≤ a.eval q}

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

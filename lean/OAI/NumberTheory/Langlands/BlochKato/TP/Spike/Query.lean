module

import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Bridge

/-!
# Finitary PP normal form

Tuples specified from atomic blocks, linear equations and linear output.  This form is
closed under all the operations of `Bridge`; thus lengths on queries suffice for PP comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

/-- A block vocabulary has type B with arities A b. A query asks for selected
linear forms of simultaneous solutions, where each variable is constrained by one block,
and there are also finite homogeneous linear equations. -/
structure Query (K : Type) [CommRing K] {B : Type} (A : B → Type) (I : Type) where
  Var : Type
  [finite_var : Finite Var]
  block : Var → B
  Row : Type
  [finite_row : Finite Row]
  condition : Pen K (Σ v, A (block v)) Row
  output : Pen K (Σ v, A (block v)) I

attribute [instance] Query.finite_var Query.finite_row

namespace Query

variable {K : Type} [CommRing K] {B : Type} {A : B → Type} {I J : Type}
variable {X : Type} [AddCommGroup X] [Module K X]
variable (q : Query K A I) (s : (b : B) → Set (A b → X))

abbrev Coord := Σ v, A (q.block v)

def pool : Set (q.Coord → X) := bundleSet (fun v => s (q.block v))
def solutions : Set (q.Coord → X) := q.condition.kernel (q.pool s)
/-- Query result. -/
def run : Set (I → X) := q.output.write '' q.solutions s

theorem mono {s t : (b : B) → Set (A b → X)} (h : ∀ b, s b ⊆ t b) :
    q.run s ⊆ q.run t :=
  Set.image_mono fun _ hx => ⟨fun v => h _ (hx.1 v), hx.2⟩

def image (p : Pen K I J) : Query K A J :=
  {q with output := q.output.seq p}

theorem image_run (p : Pen K I J) : (q.image p).run s = p.write '' q.run s :=
  (Set.image_image p.write q.output.write (q.solutions s)).symm

def kernel [Finite J] (p : Pen K I J) : Query K A I :=
  { q with
    Row := q.Row ⊕ J
    finite_row := inferInstance
    condition := {
      write := fun x => Sum.elim (q.condition.write x) ((q.output.seq p).write x)
      natural := by
        intro _ _ _ _ _ _ f x i
        cases i
        · exact q.condition.natural f x _
        · exact (q.output.seq p).natural f x _
    } }

theorem kernel_solutions [Finite J] (p : Pen K I J) :
    (q.kernel p).solutions s = (q.output.seq p).kernel (q.solutions s) := by
  ext x
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨a, funext fun i => congrFun b (Sum.inl i)⟩,
      funext fun i => congrFun b (Sum.inr i)⟩
  · rintro ⟨⟨a, b⟩, c⟩
    refine ⟨a, funext ?_⟩
    rintro (i|i)
    · exact congrFun b i
    · exact congrFun c i

theorem kernel_run [Finite J] (p : Pen K I J) :
    (q.kernel p).run s = p.kernel (q.run s) := by
  ext y
  rw [run, kernel_solutions]
  constructor
  · rintro ⟨x, ⟨a, b⟩, rfl⟩
    exact ⟨⟨x, a, rfl⟩, b⟩
  · rintro ⟨⟨x, a, rfl⟩, b⟩
    exact ⟨x, ⟨a, b⟩, rfl⟩

variable (K A) in
def atom (b : B) : Query K A (A b) where
  Var := Unit
  block _ := b
  Row := Empty
  condition := Pen.select K Empty.elim
  output := Pen.select K (fun i => ⟨(), i⟩)

variable (K) in
theorem atom_run (b : B) : (atom K A b).run s = s b := by
  ext x
  constructor
  · rintro ⟨y, ⟨a, -⟩, rfl⟩
    exact a ()
  · intro hx
    exact ⟨fun i => x i.2, ⟨fun _ => hx, funext fun i => Empty.elim i⟩, rfl⟩

variable (K A I) in
def zero : Query K A I where
  Var := Empty
  block := Empty.elim
  Row := Empty
  condition := Pen.select K Empty.elim
  output := { write := fun _ => 0, natural := by intros; simp }

variable (K I) in
theorem zero_run : (zero K A I).run s = {0} := by
  ext x
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl
    exact ⟨0, ⟨fun i => Empty.elim i, funext fun i => Empty.elim i⟩, rfl⟩

section

variable [Finite I] {T : I → Type} (qs : (i : I) → Query K A (T i))

def bundle : Query K A (Σ i, T i) where
  Var := Σ i, (qs i).Var
  block v := (qs v.1).block v.2
  Row := Σ i, (qs i).Row
  condition := {
    write := fun x j => (qs j.1).condition.write (fun c => x ⟨⟨j.1, c.1⟩, c.2⟩) j.2
    natural := fun f x j =>
      (qs j.1).condition.natural f (fun c => x ⟨⟨j.1, c.1⟩, c.2⟩) j.2
  }
  output := {
    write := fun x j => (qs j.1).output.write (fun c => x ⟨⟨j.1, c.1⟩, c.2⟩) j.2
    natural := fun f x j =>
      (qs j.1).output.natural f (fun c => x ⟨⟨j.1, c.1⟩, c.2⟩) j.2
  }

theorem bundle_run : (bundle qs).run s = bundleSet (fun i => (qs i).run s) := by
  ext x
  constructor
  · rintro ⟨y, ⟨a, b⟩, rfl⟩ i
    exact ⟨fun c => y ⟨⟨i, c.1⟩, c.2⟩, ⟨fun v => a ⟨i, v⟩, funext fun j => congrFun b ⟨i, j⟩⟩, rfl⟩
  · intro h
    choose y hy ey using h
    exact ⟨fun c => y c.1.1 ⟨c.1.2, c.2⟩,
      ⟨fun v => (hy v.1).1 v.2, funext fun j => congrFun (hy j.1).2 j.2⟩,
      funext fun j => congrFun (ey j.1) j.2⟩

end

variable (K I) in
def blend : Pen K (duoTy I) I where
  write x i := x ⟨false, i⟩ + x ⟨true, i⟩
  natural := by intros; simp

def add (r : Query K A I) : Query K A I :=
  (bundle (fun b : Bool => bif b then r else q)).image (blend K I)

open scoped Pointwise in
theorem add_run (r : Query K A I) : (q.add r).run s = q.run s + r.run s := by
  rw [add, image_run, bundle_run]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy false, _, hy true, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨fun i => bif i.1 then y i.2 else x i.2, ?_, rfl⟩
    intro b; cases b; exact hx; exact hy

variable [∀ b, Finite (A b)] {c : Carpet K X} {s : (b : B) → Set (A b → X)}

lemma solutions_good (h : ∀ b, c.Good (s b)) : c.Good (q.solutions s) :=
  (c.bundle (s := fun v => s (q.block v)) fun _ => h _).kernel _

lemma run_good [Finite I] (h : ∀ b, c.Good (s b)) : c.Good (q.run s) :=
  (q.solutions_good h).image _

lemma over {N : Type} {U : Filter N} [Finite I] {t : N → (b : B) → Set (A b → X)}
    (h : ∀ b, c.Over U (s b) (t · b)) :
    c.Over U (q.run s) (fun n => q.run (t n)) := by
  have hp : c.Over U (q.pool s) (fun n => q.pool (t n)) :=
    Carpet.over_bundle (fun v => h _)
  exact (hp.kernel _).image _

end Query

namespace Query
variable {K : Type} [CommRing K] {B : Type} {A : B → Type} [∀ b, Finite (A b)]
variable {X : Type} [AddCommGroup X] [Module K X]
variable {Y : Type} [AddCommGroup Y] [Module K Y]
variable {c : Carpet K X} {d : Carpet K Y} {f : ℝ}
variable {s : (b : B) → Set (A b → X)} {t : (b : B) → Set (A b → Y)}

lemma rel {I : Type} [Finite I] (q : Query K A I) {b : Bridge c d f}
    (h : ∀ i, b.Rel (s i) (t i)) :
    b.Rel (q.run s) (q.run t) := by
  have hp : b.Rel (q.pool s) (q.pool t) := b.bund (fun _ => h _)
  exact (hp.kernel _).image _

/-- Preservation of lengths on all queries suffices for a PP bridge. -/
lemma bridge (hs : ∀ i, c.Good (s i)) (ht : ∀ i, d.Good (t i))
    (h : ∀ {I : Type} [Finite I] (q : Query K A I),
      d.rank (q.run t) = c.rank (q.run s) * f) :
    ∃ b : Bridge c d f, ∀ i, b.Rel (s i) (t i) := by
  refine ⟨{
    Rel := fun a u => ∃ q : Query K A _, q.run s = a ∧ q.run t = u
    valid := ?_
    bund := ?_
    pen := ?_
  }, fun i => ⟨atom K A i, atom_run _ _ _, atom_run _ _ _⟩⟩
  · rintro I _ a u ⟨q, rfl, rfl⟩
    exact ⟨q.run_good hs, q.run_good ht, h q⟩
  · intro I _ T _ a u hi
    choose q hs' ht' using hi
    exact ⟨bundle q, by simp [bundle_run, hs'], by simp [bundle_run, ht']⟩
  · rintro I J _ _ a u ⟨q, rfl, rfl⟩ p
    exact ⟨⟨q.image p, image_run .., image_run ..⟩, q.kernel p, kernel_run .., kernel_run ..⟩

lemma lower (hs : ∀ i, c.Good (s i)) (ht : ∀ i, d.Good (t i))
    (h : ∀ q : Query K A Unit, c.rank (q.run s) * f ≤ d.rank (q.run t))
    {I : Type} [Finite I] (q : Query K A I) :
    c.rank (q.run s) * f ≤ d.rank (q.run t) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ u : Finset I, (∀ x ∈ q.run s, ∀ j ∉ u, x j = 0) →
      c.rank (q.run s) * f ≤ d.rank (q.run t) from this .univ (by simp)
  intro u
  induction u using Finset.induction_on generalizing q with
  | empty =>
    intro he
    have hz : q.run s = {0} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨(q.run_good hs).zero_mem, fun x hx => funext fun j => he x hx j (by simp)⟩
    rw [hz, c.rank_zero, zero_mul]
    exact (q.run_good ht).rank_nonneg
  | @insert i u _ ih =>
    intro hu
    let p := Pen.select K (fun _ : Unit => i)
    rw [← (q.run_good hs).rank_exact p, ← (q.run_good ht).rank_exact p,
      add_mul, ← image_run, ← image_run, ← kernel_run, ← kernel_run]
    refine add_le_add (h _) (ih _ ?_)
    rw [kernel_run]
    rintro x ⟨hx, hz⟩ j hj
    by_cases hj' : j = i
    · rw [hj']; exact congrFun hz ()
    exact hu _ hx j (by simpa [hj'])

variable {I : Type}

def equation (q : Query K A I) : Query K A q.Row where
  Var := q.Var
  block := q.block
  Row := Empty
  condition := Pen.select K Empty.elim
  output := q.condition

def whole (q : Query K A I) : Query K A q.Coord :=
  {q with output := Pen.select K id}

omit [∀ b, Finite (A b)] in
lemma equation_run (q : Query K A I) : q.equation.run s = q.condition.write '' q.pool s := by
  suffices h : q.equation.solutions s = q.pool s by rw [run, h]; rfl
  exact Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, funext fun i => Empty.elim i⟩⟩

omit [∀ b, Finite (A b)] in
lemma whole_run (q : Query K A I) : q.whole.run s = q.solutions s := Set.image_id _

lemma partition (q : Query K A I) [Finite I] (hs : ∀ i, c.Good (s i)) :
    c.rank (q.equation.run s) +
      (c.rank (q.run s) + c.rank ((q.whole.kernel q.output).run s)) = c.rank (q.pool s) := by
  rw [kernel_run, whole_run, equation_run, run, (q.solutions_good hs).rank_exact]
  have hp : c.Good (q.pool s) := c.bundle fun _ => hs _
  exact hp.rank_exact _

/-- Reduce construction of a bridge to scalar query lower bounds. -/
theorem bridge_of_lower (hs : ∀ i, c.Good (s i)) (ht : ∀ i, d.Good (t i))
    (hlen : ∀ i, d.rank (t i) = c.rank (s i) * f)
    (h : ∀ q : Query K A Unit, c.rank (q.run s) * f ≤ d.rank (q.run t)) :
    ∃ b : Bridge c d f, ∀ i, b.Rel (s i) (t i) := by
  apply bridge hs ht
  intro I _ q
  apply le_antisymm _ (lower hs ht h q)
  let := Fintype.ofFinite q.Var
  have hp : d.rank (q.pool t) = c.rank (q.pool s) * f := by
    unfold pool
    rw [d.bundle_rank (fun v => ht _), c.bundle_rank (fun v => hs _),
      Finset.sum_mul]
    simp_rw [hlen]
  rw [← q.partition hs, add_mul, add_mul, ← q.partition ht] at hp
  by_contra! hlt
  exact (add_lt_add_of_le_of_lt (lower hs ht h q.equation)
    (add_lt_add_of_lt_of_le hlt (lower hs ht h _))).ne hp.symm

end Query
end OAI.NumberTheory.Langlands.BlochKato.TP.Spike

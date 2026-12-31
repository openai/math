module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Delta
public import Mathlib.Topology.Continuous

/-! # Nested tuple germs on a topological space -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

abbrev Test (X : Type) (n : ℕ) := (Fin n → X) → X → Prop

/-- Around x: for sufficiently close y₁ to x, y₂ to y₁, …, Q holds at
the tuple and its endpoint. The extra argument keeps the recursion and
empty-tuple case uniform. -/
def Near : {n : ℕ} → X → Test X n → Prop
  | 0, x, Q => Q Fin.elim0 x
  | _+1, x, Q => ∀ᶠ y in 𝓝 x, Near y (fun t => Q (Fin.cons y t))

def Often (Q : Test X n) : Prop := ∀ x, Near x Q

def Loose (Q : Test X n) : Prop := ∀ t x, Q t x → ∀ᶠ y in 𝓝 x, Q t y

namespace Near

variable {x : X} {P Q : Test X n}

lemma nil {Q : Test X 0} : Near x Q ↔ Q Fin.elim0 x := by rw [Near]

lemma cons {Q : Test X (n+1)} :
    Near x Q ↔ ∀ᶠ y in 𝓝 x, Near y (fun t => Q (Fin.cons y t)) := by rw [Near]

lemma tail {Q : Test X (n+1)} (h : Near x Q) :
    Near x (fun t => Q (Fin.cons x t)) :=
  (cons.mp h).self_of_nhds

lemma mono (h : Near x P) (f : ∀ t y, P t y → Q t y) : Near x Q := by
  induction n generalizing x with
  | zero => exact nil.mpr (f _ _ (nil.mp h))
  | succ n ih =>
    exact cons.mpr ((cons.mp h).mono fun _ hy => ih hy (fun _ _ => f _ _))

lemma of_all (h : ∀ t y, Q t y) : Near x Q := by
  induction n generalizing x with
  | zero => exact nil.mpr (h _ _)
  | succ n ih => exact cons.mpr (.of_forall fun _ => ih (fun _ _ => h _ _))

lemma and (h : Near x P) (k : Near x Q) :
    Near x (fun t y => P t y ∧ Q t y) := by
  induction n generalizing x with
  | zero => exact nil.mpr ⟨nil.mp h, nil.mp k⟩
  | succ n ih =>
    exact cons.mpr (((cons.mp h).and (cons.mp k)).mono fun _ a => ih a.1 a.2)

lemma near (h : Near x Q) (l : Loose Q) : ∀ᶠ y in 𝓝 x, Near y Q := by
  cases n with
  | zero => simpa only [nil] using l _ _ (nil.mp h)
  | succ n =>
    simp only [cons]
    exact (cons.mp h).eventually_nhds

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma map_cons (f : X → Y) (x) (t : Fin n → X) :
    f ∘ Fin.cons x t = Fin.cons (f x) (f ∘ t) := by
  funext i; cases i using Fin.cases <;> simp

lemma map {f : X → Y} (cf : Continuous f) {R : Test Y n} (h : Near (f x) R) :
    Near x (fun t y => R (f ∘ t) (f y)) := by
  induction n generalizing x with
  | zero => rw [nil, Subsingleton.elim (_ ∘ _) Fin.elim0]; exact nil.mp h
  | succ n ih =>
    rw [cons]
    refine ((cf.tendsto x).eventually (cons.mp h)).mono ?_
    intro y hy
    simp only [map_cons]
    exact ih hy

lemma map_iff {f : X → Y} (h : ∀ x, (𝓝 x).map f = 𝓝 (f x)) {R : Test Y n} :
    Near (f x) R ↔ Near x (fun t y => R (f ∘ t) (f y)) := by
  induction n generalizing x with
  | zero => rw [nil,nil, Subsingleton.elim (_ ∘ _) Fin.elim0]
  | succ n ih =>
    rw [cons, cons, ← h, eventually_map]
    simp only [map_cons]
    exact eventually_congr (.of_forall fun _ => ih)

lemma all_entries {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    Near x (fun (t : Fin n → X) y => (∀ i, p (t i)) ∧ p y) := by
  induction n generalizing x with
  | zero => exact nil.mpr ⟨fun i => i.elim0, h.self_of_nhds⟩
  | succ n ih =>
    refine cons.mpr (h.eventually_nhds.mono fun y hy => (ih hy).mono fun t z h => ⟨?_, h.2⟩)
    intro i
    cases i using Fin.cases
    · simpa using hy.self_of_nhds
    · simpa using h.1 _

lemma last : Near x (fun (t : Fin (n+1) → X) y => y = t (Fin.last n)) := by
  induction n generalizing x with
  | zero =>
    refine cons.mpr (.of_forall fun _ => nil.mpr ?_)
    rfl
  | succ n ih =>
    refine cons.mpr (.of_forall fun _ => ih.mono fun t y h => ?_)
    rw [← Fin.succ_last, Fin.cons_succ]
    exact h

omit [TopologicalSpace X] in
lemma skip_cons (t : Fin n → X) (x : X) (f : Δ m n) :
    Fin.cons x t ∘ f.skip = t ∘ f := by
  funext i; simp

omit [TopologicalSpace X] in
lemma take_cons (t : Fin n → X) (x : X) (f : Δ m n) :
    Fin.cons x t ∘ f.take = Fin.cons x (t ∘ f) := by
  funext i; cases i using Fin.cases <;> simp

lemma face (h : Near x Q) (l : Loose Q) (f : Δ n m) :
    Near x (fun t => Q (t ∘ f)) := by
  induction f using Δ.induction generalizing x with
  | zero =>
    rw [nil, Subsingleton.elim (_ ∘ _) Fin.elim0]
    exact nil.mp h
  | skip f ih =>
    rw [cons]
    simp only [skip_cons]
    exact (h.near l).mono fun _ hy => ih hy l
  | take f ih =>
    rw [cons]
    simp only [take_cons]
    exact (cons.mp h).mono fun _ hy => ih hy (fun _ => l _)

end Near

namespace Often

variable {P Q : Test X n}

lemma mono (h : Often P) (f : ∀ t y, P t y → Q t y) : Often Q :=
  fun x => (h x).mono f

lemma of_all (h : ∀ t y, Q t y) : Often Q :=
  fun _ => .of_all h

lemma and (h : Often P) (k : Often Q) :
    Often (fun t y => P t y ∧ Q t y) :=
  fun x => (h x).and (k x)

lemma cons {Q : Test X (n+1)} :
    Often Q ↔ ∀ x, Near x (fun t => Q (Fin.cons x t)) :=
  ⟨fun h x => (h x).tail, fun h _ => Near.cons.mpr (.of_forall h)⟩

lemma map {f : X → Y} (cf : Continuous f) {R : Test Y n} (h : Often R) :
    Often (fun t y => R (f ∘ t) (f y)) :=
  fun _ => (h _).map cf

lemma face (h : Often Q) (l : Loose Q) (f : Δ n m) :
    Often (fun t => Q (t ∘ f)) :=
  fun x => (h x).face l f

lemma choose {A : Type*} [Nonempty A] (Q : A → Test X (n+1))
    (h : Often (fun t y => ∃ a, Q a t y)) :
    ∃ s : (Fin (n+1) → X) → A, Often (fun t y => Q (s t) t y) := by
  classical
  let s t : A := Classical.epsilon (fun a => Q a t (t (Fin.last n)))
  refine ⟨s, fun x => ((h x).and Near.last).mono ?_⟩
  rintro t y ⟨ha,rfl⟩
  exact Classical.epsilon_spec ha

end Often

end OAI.AlgebraicGeometry.Langlands.Betti.Nest

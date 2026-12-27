module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Quizzes.Quiz
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Sigma
import Mathlib.Order.Filter.Ultrafilter.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Function

namespace BSD.P3.Quizzes
universe u v
variable {V : Type u} {A : V → V → Type v}
  {R : Type} [CommRing R]

section counting

variable {P Q K : Type*} [Finite K] [PartialOrder K]

omit [Finite K] in
lemma partition (p : P → K) [Finite P] (k : K) [Fintype (Set.Ici k)] :
    Nat.card {x // k ≤ p x} = ∑ i : Set.Ici k, Nat.card {x // p x = i} := by
  rw [← Nat.card_sigma]
  refine Nat.card_congr ⟨fun x => ⟨⟨p x.1,x.2⟩,⟨x,rfl⟩⟩,
    fun ⟨i,x⟩ => ⟨x, (show k ≤ i from i.2).trans x.2.ge⟩, fun _ => rfl,?_⟩
  rintro ⟨⟨i,_⟩,⟨x,h⟩⟩
  change p x = i at h
  subst i
  rfl

lemma descend [Finite P] [Finite Q] (p : P → K) (q : Q → K)
    (h : ∀ k, Nat.card {x // k ≤ p x} = Nat.card {x // k ≤ q x}) (k) :
    Nat.card {x // p x = k} = Nat.card {x // q x = k} := by
  classical
  induction k using (wellFounded_gt (α:=K)).induction with | h k ih =>
  let := Fintype.ofFinite (Set.Ici k)
  have mem := Finset.mem_univ (⟨k,le_rfl⟩ : Set.Ici k)
  specialize h k
  rw [partition,partition, ← Finset.sum_erase_add _ _ mem,
    ← Finset.sum_erase_add Finset.univ _ mem] at h
  exact Nat.add_left_cancel (h.trans (congrArg₂ _ (Finset.sum_congr rfl fun i hi =>
    (ih i (lt_of_le_of_ne i.2 fun e =>
      (Finset.mem_erase.mp hi).1 (Subtype.ext e.symm))).symm) rfl))

end counting

abbrev Edge (A : V → V → Type v) := Σ i j, A i j

/-- Finite subgraph of the shape. -/
structure Part (A : V → V → Type v) where
  vertices : Finset V
  edges : Finset (Edge A)
  src_mem : ∀ e ∈ edges, e.1 ∈ vertices
  tgt_mem : ∀ e ∈ edges, e.2.1 ∈ vertices

def FinGroups (X : Graph A (Mod R)) : Prop := ∀ i, Finite (X.obj i)

def Match (X Y : Graph A (Mod R)) : Prop :=
  ∀ q : Quiz A, q.count X = q.count Y

namespace Part

variable (s : Part A) (T : Graph A (Mod R))

abbrev Vtx := {i // i ∈ s.vertices}
abbrev Arr := {e // e ∈ s.edges}

abbrev src (e : s.Arr) : s.Vtx := ⟨_, s.src_mem _ e.2⟩
abbrev tgt (e : s.Arr) : s.Vtx := ⟨_, s.tgt_mem _ e.2⟩
abbrev edge (e : s.Arr) : A (s.src e) (s.tgt e) := e.1.2.2

/-- Variables for testing maps out of T on s: one for each element at each vertex. -/
abbrev Cells := Σ i : s.Vtx, T.obj i
abbrev vertex (p : s.Cells T) : V := p.1
/-- Rows for additivity, for compatibility with arrows. -/
abbrev Row :=
  (Σ i : s.Vtx, T.obj i × T.obj i) ⊕
  (Σ e : s.Arr, T.obj (s.src e))

abbrev cell (i : s.Vtx) (x : T.obj i) : Expr A (s.vertex T) i := .var (x:=s.vertex T) ⟨i,x⟩

def equation : s.Row T → Σ i, Expr A (s.vertex T) i
  | .inl ⟨i,x,y⟩ => ⟨_, .sub (s.cell T i (x-y)) (.sub (s.cell T i x) (s.cell T i y))⟩
  | .inr ⟨e,x⟩ => ⟨_, .sub (s.cell T _ (T.arr (s.edge e) x))
      (.arr (s.edge e) (s.cell T _ x))⟩

abbrev Sheet (X : Graph A (Mod R)) := ∀ p, X.obj (s.vertex T p)
abbrev Solution (X : Graph A (Mod R)) :=
  {t : s.Sheet T X // ∀ j, (s.equation T j).2.read X t = 0}

def ident : s.Solution T T :=
  ⟨fun p => p.2, by
    rintro (⟨i,x,y⟩ | ⟨e,x⟩) <;>
      simp only [equation,cell,Expr.read] <;> exact sub_self _⟩

def ker {X} (f : s.Solution T X) : Set (s.Cells T) :=
  {p | f.1 p = 0}

/-- Quiz counting additive maps killing k. -/
def quiz (fin : FinGroups T) (k : Set (s.Cells T)) : Quiz A where
  I := s.Cells T
  J := s.Row T ⊕ k
  finI := by unfold FinGroups at fin; infer_instance
  finJ := by unfold FinGroups at fin; infer_instance
  x := s.vertex T
  eqn := Sum.elim (s.equation T) fun p => ⟨_,.var p.1⟩

lemma counts (fin : FinGroups T) (X : Graph A (Mod R)) (k : Set (s.Cells T)) :
    Nat.card {f : s.Solution T X // k ≤ s.ker T f} = (s.quiz T fin k).count X := by
  refine Nat.card_congr ⟨fun ⟨f,h⟩ => ⟨f.1,?_⟩,
    fun g => ⟨⟨g.1,fun j => g.2 (.inl j)⟩,fun _ hp => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · rintro (j|p)
    · exact f.2 j
    · exact h p.2
  · exact g.2 (.inr ⟨_,hp⟩)

/-- Same counts: can transplant the identity solution with the same kernel. -/
lemma plant {X : Graph A (Mod R)} (fin : FinGroups T) (finX : FinGroups X)
    (m : Match T X) :
    ∃ f : s.Solution T X, s.ker T f = s.ker T (s.ident T) := by
  unfold FinGroups at *
  let k := s.ker T (s.ident T)
  have : 0 < Nat.card {f : s.Solution T X // s.ker T f = k} := by
    rw [← descend (s.ker T (X:=T)) (s.ker T (X:=X)) _ k]
    · have : Nonempty {f : s.Solution T T // s.ker T f = k} := ⟨⟨_,rfl⟩⟩
      exact Nat.card_pos
    · intro i
      rw [counts _ _ fin,counts _ _ fin, m]
  obtain ⟨⟨f,hf⟩⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨f,hf⟩

lemma embed {X : Graph A (Mod R)} (fin : FinGroups T) (finX : FinGroups X)
    (m : Match T X) :
    ∃ f : ∀ i : s.Vtx, T.obj i →+ X.obj i, (∀ i, Injective (f i)) ∧
      ∀ (e : s.Arr) x,
        f _ (T.arr (s.edge e) x) = X.arr (s.edge e) (f _ x) := by
  obtain ⟨g,hg⟩ := s.plant T fin finX m
  refine ⟨fun i => .ofMapSub (fun x => g.1 ⟨i,x⟩) (fun x y => ?_),?_,?_⟩
  · have h := g.2 (.inl ⟨i,x,y⟩)
    simp only [equation, cell, Expr.read] at h
    exact sub_eq_zero.mp h
  · intro i
    rw [injective_iff_map_eq_zero]
    intro x hx
    have : (⟨i,x⟩ : s.Cells T) ∈ s.ker T g := hx
    rw [hg] at this
    exact this
  · intro e x
    have h := g.2 (.inr ⟨e,x⟩)
    simp only [equation, cell, Expr.read] at h
    exact sub_eq_zero.mp h

lemma align {X : Graph A (Mod R)} (fin : FinGroups T) (finX : FinGroups X)
    (m : Match T X) :
    ∃ f : ∀ i : s.Vtx, T.obj i ≃+ X.obj i, ∀ (e : s.Arr) x,
      f _ (T.arr (s.edge e) x) = X.arr (s.edge e) (f _ x) := by
  obtain ⟨f,hf,h⟩ := s.embed T fin finX m
  obtain ⟨g,hg,_⟩ := s.embed X finX fin fun q => (m q).symm
  unfold FinGroups at *
  refine ⟨fun i => .ofBijective (f i) ?_,h⟩
  rw [Nat.bijective_iff_injective_and_card]
  exact ⟨hf i, le_antisymm (Nat.card_le_card_of_injective _ (hf i))
    (Nat.card_le_card_of_injective _ (hg i))⟩

end Part

open Filter

theorem Match.align {X Y : Graph A (Mod R)} (m : Match X Y)
    (finX : FinGroups X) (finY : FinGroups Y) :
    ∃ f : ∀ i, X.obj i ≃+ Y.obj i, ∀ {i j} (e : A i j) x,
      f _ (X.arr e x) = Y.arr e (f _ x) := by
  classical
  choose f hf using fun s : Part A => s.align X finX finY m
  have solve (E : Finset (Edge A)) :
      ∃ g : ∀ i, X.obj i ≃+ Y.obj i, ∀ e ∈ E, ∀ x,
        g _ (X.arr e.2.2 x) = Y.arr e.2.2 (g _ x) := by
    let point (i : V) : Part A := ⟨{i},∅,by simp,by simp⟩
    let s : Part A := ⟨E.image (·.1) ∪ E.image (·.2.1), E,
      fun _ h => Finset.mem_union_left _ (Finset.mem_image_of_mem _ h),
      fun _ h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
    refine ⟨fun i => if h : i ∈ s.vertices then f s ⟨i,h⟩ else
      f (point i) ⟨i, Finset.mem_singleton_self _⟩, fun e he x => ?_⟩
    dsimp only
    rw [_root_.dite_eq_left (s.tgt_mem _ he), _root_.dite_eq_left (s.src_mem _ he)]
    exact hf s ⟨e,he⟩ x
  choose g hg using solve
  unfold FinGroups at *
  let U : Ultrafilter (Finset (Edge A)) := Ultrafilter.of atTop
  have lim i : ∃ l, ∀ᶠ E in U, g E i = l := by
    simp_rw [← Ultrafilter.frequently_iff_eventually]
    rw [← frequently_exists]
    exact (Eventually.of_forall fun _ => ⟨_,rfl⟩).frequently
  choose l hl using lim
  refine ⟨l,fun {i j} e x => ?_⟩
  let a : Edge A := ⟨i,j,e⟩
  have : ∀ᶠ E in U, ({a} : Finset (Edge A)) ≤ E :=
    Ultrafilter.of_le _ (eventually_ge_atTop _)
  obtain ⟨E,⟨hi,hj⟩,h⟩ := (((hl i).and (hl j)).and this).exists
  rw [← hj, ← hi]
  exact hg E a (h (Finset.mem_singleton_self _)) x

end BSD.P3.Quizzes

end OAI.NumberTheory.BirchSwinnertonDyer

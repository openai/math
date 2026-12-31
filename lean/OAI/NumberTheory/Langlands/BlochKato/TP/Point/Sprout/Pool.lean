module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Assignment

/-!
# Countable ancestry and homogeneity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set

variable {W : Field} {α : Type}

/-- Nonempty countable base, enumerated by variables. -/
structure Pool (W : Field) where
  s : Set (Node W)
  base : Base s
  read : ℕ → Var W
  idx : Var W → ℕ
  mem (i) : read i ∈ vars s
  idx_read (i) : idx (read i) = i
  read_idx : ∀ v ∈ vars s, read (idx v) = v

attribute [simp] Pool.idx_read

private theorem union {ι : Type} [Countable ι] (s : ι → Set (Node W))
    (h : ∀ i, Base (s i) ∧ (s i).Countable) :
    Base (⋃ i, s i) ∧ (⋃ i, s i).Countable :=
  ⟨Base.sUnion _ (by rintro _ ⟨i,rfl⟩; exact (h i).1),countable_iUnion (fun i => (h i).2)⟩

private theorem one (n : Node W) : ∃ s, n ∈ s ∧ Base s ∧ s.Countable := by
  induction n with
  | grow L t a port p ih =>
    choose s hs using ih
    have h := union s (fun i => (hs i).2)
    exact ⟨_,mem_insert ..,h.1.insert (fun i => mem_iUnion.mpr ⟨i,(hs i).1⟩),h.2.insert _⟩

theorem pool [Countable α] (x : α → X W) :
    ∃ p : Pool W, ∀ a, name (x a) ∈ vars p.s := by
  let z (a : Option α) := (a.elim Classical.ofNonempty (fun i => (name (x i)).1))
  choose t ht using fun a => one (z a)
  let s := ⋃ a, t a
  have r (a) : z a ∈ s := mem_iUnion.mpr ⟨a,(ht a).1⟩
  have h := union t (fun a => (ht a).2)
  have : Countable (vars s) :=
    (h.2.prod (countable_univ (α := ℕ))).mono (show vars s ⊆ s ×ˢ univ from fun _ m => ⟨m,trivial⟩)
  have : Infinite (vars s) := Infinite.of_injective (fun k : ℕ => ⟨(z none,k),r none⟩)
    (fun _ _ e => congrArg (Prod.snd ∘ Subtype.val) e)
  obtain ⟨d⟩ := nonempty_denumerable (vars s)
  let f := Denumerable.eqv (vars s)
  classical
  refine ⟨⟨s,h.1,fun i => (f.symm i).val,(fun v => if hv : v ∈ vars s then f ⟨v,hv⟩ else 0),
    fun i => (f.symm i).prop,?_,?_⟩, fun a => r (some a)⟩
  · simp
  · intro v hv; simp [hv]

def theory (Y : Set (α → X W)) : System W α where
  basis := {A | Y ⊆ eval A}
  top := fun _ _ => eval_top
  directed _ a _ b := ⟨_,fun _ y => eval_inf.mpr ⟨a y,b y⟩,le_rfl⟩

theorem Pool.assignment_of_preserves (p : Pool W) (x : Var W → X W)
    (h : ∀ A, var ∘ p.read ∈ eval A → x ∘ p.read ∈ eval A) :
    Assignment p.s x := by
  intro n hn a B b
  have e : p.read ∘ p.idx ∘ n.vars = n.vars := funext (by
    rintro (i|k)
    · exact p.read_idx _ (p.base hn i)
    · exact p.read_idx _ hn)
  have t : var ∘ n.vars ∈ eval B := assignment_var n hn a B b
  have g := eval_sub.mp (h (B.sub (p.idx ∘ n.vars))
    (eval_sub.mpr (by rwa [Function.comp_assoc,e])))
  rwa [Function.comp_assoc,e] at g

/-- A substitution on a tuple preserving its theory extends to an
endomorphism. -/
theorem homogeneous [Countable α] (x y : α → X W)
    (h : ∀ A, x ∈ eval A → y ∈ eval A) :
    ∃ f : Endo W, f • x = y := by
  obtain ⟨p,hp⟩ := pool x
  let old := Sum.elim x (var ∘ p.read)
  obtain ⟨z,k⟩ := solve (theory {old}) y (fun _ hy =>
    h _ (eval_project (hy rfl) _ Sum.inl_injective))
  have a : Assignment p.s (z ∘ p.idx) := by
    apply p.assignment_of_preserves
    intro A ha
    rw [show (z ∘ p.idx) ∘ p.read = z from funext fun i => congrArg z (p.idx_read i)]
    exact k (A.sub Sum.inr) (singleton_subset_iff.mpr ha)
  obtain ⟨f,e⟩ := a.realize p.base
  refine ⟨f,funext fun i => ?_⟩
  let j := p.idx (name (x i))
  have e₀ : old (.inr j) = old (.inl i) :=
    (congrArg var (p.read_idx _ (hp i))).trans (named _)
  have e₁ : z j = y i := (eval_same _ _).mp (k _ (singleton_subset_iff.mpr
      ((eval_same ..).mpr e₀)))
  exact (congrArg f.act (named (x i)).symm).trans ((e (hp i)).trans e₁)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

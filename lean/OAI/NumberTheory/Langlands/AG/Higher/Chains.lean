module

public import OAI.NumberTheory.Langlands.AG.Higher.Tape
public import OAI.NumberTheory.Langlands.AG.Higher.Simplex
public import OAI.NumberTheory.Langlands.AG.Cy.Cycles

/-!
# Bloch complex chain groups

Over a field, rational coefficients. Index i is homological dimension;
degree t (for homology) corresponds to t+1 vertices. Using n vertices,
a cycle must be graded of dimension i+n-1, and each restriction to a
face with m vertices must have dimension at most i+m-1. On points with
finite closure dimension, iDim is exactly the closure dimension.

Define the complex given raw face data (Book). Also include push maps
at chain level for functoriality. See Ordinary for required data axioms
for the ordinary higher Chow theory.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {i : ℤ} {n : ℕ}

abbrev block (X : Space k) (n : ℕ) := Cy (pad X n)

/-- Meets every face properly (with prescribed dimension bound). -/
def Clean (i : ℤ) (s : Set (pad X n).Pt) : Prop :=
  ∀ ⦃m⦄ (e : Fin m → Fin n), Function.Injective e →
    ptMap (rush X e) ⁻¹' s ⊆ dimLE _ (i+m-1)

/-- Admissible (basis) point. -/
def Ready (i : ℤ) (x : (pad X n).Pt) : Prop :=
  iDim x = i+n-1 ∧ Clean i (closure {x})

/-- The subspace spanned by admissible cycles of this dimension. -/
def chain (X : Space k) (i : ℤ) (n : ℕ) : Submodule ℚ (block X n) :=
  Cy.supported {x | Ready i x}

variable (k) in
/-- Raw data of face and push maps. -/
structure Book where
  face (X : Space k) {n : ℕ} (j : Fin (n+1)) : block X (n+1) →ₗ[ℚ] block X n
  send {X Y : Space k} (f : X ⟶ Y) (n : ℕ) : block X n →ₗ[ℚ] block Y n

/-- Bloch complex. -/
def Book.tape (B : Book k) (X : Space k) (i : ℤ) : Tape (block X) where
  chain := chain X i
  d := ∑ j, (-1:ℚ)^j.val • B.face X j

/-- Push along f induces an isomorphism on t-th homology. -/
def Book.Equi (B : Book k) (f : X ⟶ Y) (i : ℤ) (t : ℕ) : Prop :=
  (B.tape X i).Equi (B.tape Y i) (B.send f) t

variable {s u : Set (pad X n).Pt} {x : (pad X n).Pt} {z : block X n}

lemma Clean.sub (h : Clean i s) (he : u ⊆ s) : Clean i u :=
  fun _ _ hi _ hx => h _ hi (he hx)

lemma Clean.dim (h : Clean i s) : s ⊆ dimLE _ (i+n-1) := by
  have := h id Function.injective_id
  rw [rush, simplex.id_arrow, show prod.map (𝟙 X) (𝟙 (simplex k n)) = 𝟙 _ from rfl] at this
  intro x hx; exact this (show ptMap _ x ∈ s by simpa using hx)

lemma Clean.empty : Clean i (∅ : Set (pad X n).Pt) :=
  fun _ _ _ _ h => h.elim

lemma Clean.union (h : Clean i s) (h' : Clean i u) : Clean i (s ∪ u) :=
  fun _ _ hi _ hx => Or.elim hx ((h _ hi) ·) ((h' _ hi) ·)

lemma gen_chain : Cy.gen x ∈ chain X i n ↔ Ready i x := Cy.gen_supported

lemma mem_chain : z ∈ chain X i n ↔
    z ∈ Cy.graded _ (i+n-1) ∧ Clean i (Cy.carrier z) := by
  constructor
  · intro h
    refine ⟨fun _ hx => (h hx).1, ?_⟩
    intro _ _ hi _ hx
    obtain ⟨_, hy, hx⟩ := Set.mem_iUnion₂.mp hx
    exact (h hy).2 _ hi hx
  · rintro ⟨hg, hc⟩ x hx
    exact ⟨hg hx, hc.sub <| fun _ h => Set.mem_iUnion₂.mpr ⟨x,hx,h⟩⟩

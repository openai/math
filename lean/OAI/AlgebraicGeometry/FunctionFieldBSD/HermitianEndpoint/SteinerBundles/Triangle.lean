module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-!
# Triangular Čech data

We work with a cyclic cover with three members. Sections are represented
by raw functions, i.e. stalkwise functions on *all* of X, and regularity
is expressed by predicates on them. Likewise for cocycles. Equations
such as the cocycle law will hold globally, not just on the relevant
overlap; this doesn't cost much mathematically since raw functions can have
arbitrary values outside the open on which regularity is required.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

/-- Matrix with entries regular in a common line bundle. -/
def RMat (L : X.Line) (U : X.Opens) {a b : Type} (A : Matrix a b X.Raw) : Prop :=
  ∀ i j, L.RegOn U (A i j)

namespace RMat

variable {a b c : Type} {L M : X.Line} {U V : X.Opens}
  {A B : Matrix a b X.Raw}

lemma mono (h : RMat L U A) (le : V ≤ U) : RMat L V A :=
  fun i j ↦ (h i j).mono le

lemma add (h : RMat L U A) (h' : RMat L U B) : RMat L U (A + B) :=
  fun i j ↦ (h i j).add (h' i j)

lemma sub (h : RMat L U A) (h' : RMat L U B) : RMat L U (A - B) :=
  fun i j ↦ (h i j).sub (h' i j)

lemma mul [Fintype b] {C : Matrix b c X.Raw} (h : RMat L U A) (h' : RMat M U C) :
    RMat (L * M) U (A * C) :=
  fun _ _ ↦ LineBundle.regOn_sum fun _ _ ↦ (h _ _).mul (h' _ _)

lemma lmul [Fintype b] {C : Matrix b c X.Raw} (h : RMat 1 U A) (h' : RMat L U C) :
    RMat L U (A * C) :=
  by simpa using h.mul h'

lemma rmul [Fintype b] {C : Matrix b c X.Raw} (h : RMat L U A) (h' : RMat 1 U C) :
    RMat L U (A * C) := by simpa using h.mul h'

lemma smul (h : RMat L U A) {t : X.Raw} (ht : M.RegOn U t) :
    RMat (M * L) U (t • A) :=
  fun i j ↦ ht.mul (h i j)

lemma zero : RMat L U (0 : Matrix a b X.Raw) :=
  fun _ _ ↦ L.regOn_zero U

lemma one [DecidableEq a] : RMat 1 U (1 : Matrix a a X.Raw) := by
  intro i j
  rw [one_apply]
  split
  · exact LineBundle.regOn_one _ _
  · exact LineBundle.regOn_zero _ _

lemma single [DecidableEq a] [DecidableEq b] (i : a) (j : b) {t : X.Raw}
    (ht : L.RegOn U t) : RMat L U (Matrix.single i j t) := by
  intro i' j'
  rw [single_apply]
  split
  · exact ht
  · exact L.regOn_zero _

lemma trace [Fintype a] {D : Matrix a a X.Raw} (h : RMat L U D) :
    L.RegOn U D.trace :=
  LineBundle.regOn_sum fun _ _ ↦ h _ _

lemma det [Fintype a] [DecidableEq a] {D : Matrix a a X.Raw} (h : RMat 1 U D) :
    (1 : X.Line).RegOn U D.det := by
  simpa using LineBundle.regOn_det (L := fun _ ↦ 1) (K := fun _ ↦ 1)
    (A := D) (U := U) (fun i j ↦ by simpa using h i j)

end RMat

variable (U : Fin 3 → X.Opens)

abbrev edge (i : Fin 3) := U i ⊓ U (i + 1)
abbrev center := ⨅ i, U i

lemma center_le (i : Fin 3) : center U ≤ U i := iInf_le _ i

lemma center_edge (i : Fin 3) : center U ≤ edge U i :=
  le_inf (center_le U i) (center_le U _)

/-- Vanishing of degree-one Čech cohomology. -/
def OneVanish (L : X.Line) : Prop :=
  ∀ z : Fin 3 → X.Raw, (∀ i, L.RegOn (edge U i) (z i)) → ∑ i, z i = 0 →
    ∃ b : Fin 3 → X.Raw, (∀ i, L.RegOn (U i) (b i)) ∧ ∀ i, z i = b i - b (i + 1)

/-- Čech coboundaries on the triple intersection. -/
def bound (L : X.Line) : AddSubgroup X.Raw where
  carrier := {s | ∃ z : Fin 3 → X.Raw, (∀ i, L.RegOn (edge U i) (z i)) ∧ s = ∑ i, z i}
  zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ L.regOn_zero _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨fun i ↦ z i + w i, fun i ↦ (hz i).add (hw i), Finset.sum_add_distrib.symm⟩
  neg_mem' := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨fun i ↦ -z i, fun i ↦ (hz i).neg, by rw [Finset.sum_neg_distrib]⟩

def triple (L : X.Line) : AddSubgroup X.Raw where
  carrier := {s | L.RegOn (center U) s}
  zero_mem' := L.regOn_zero _
  add_mem' := LineBundle.RegOn.add
  neg_mem' := LineBundle.RegOn.neg

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Regular transition matrices with strict cocycle condition. Invertibility
is implicit. -/
structure Cocycle (g : Fin 3 → Matrix n n X.Raw) : Prop where
  reg (i) : RMat 1 (edge U i) (g i)
  mul : g 0 * g 1 * g 2 = 1

/-- Vanishing in degree two for traceless endomorphisms.

We transport the three edges (written in frames 0, 1, 2 respectively) to
the first frame and sum, using the triangle relation to eliminate inverses. -/
def TrVanish (g : Fin 3 → Matrix n n X.Raw) : Prop :=
  ∀ a : Matrix n n X.Raw, RMat 1 (center U) a → a.trace = 0 →
    ∃ b : Fin 3 → Matrix n n X.Raw, (∀ i, RMat 1 (edge U i) (b i)) ∧
      (∀ i, (b i).trace = 0) ∧
      a = b 0 + g 0 * b 1 * g 1 * g 2 + g 0 * g 1 * b 2 * g 2

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

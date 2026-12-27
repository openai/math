module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso

/-!
# Matrices over subrings

`M.Descends f`: `M` is defined over a subring (or more generally lifts through a ring map).
Both ordinary matrices and invertible matrices (in the latter case we require an invertible
lift).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped Matrix Kronecker

variable {l m n m' n' R S T U : Type*}

section Semiring
variable [Semiring R] [Semiring S] [Semiring T] [Semiring U]

/-- A matrix descends to the subring if it is the image of a matrix over the subring. -/
def Matrix.Descends (M : Matrix m n S) (f : R →+* S) : Prop :=
  ∃ M₀ : Matrix m n R, M₀.map f = M

namespace Matrix.Descends
open _root_.Matrix

variable {f : R →+* S} {M N : Matrix m n S}

lemma of_map (M : Matrix m n R) (f : R →+* S) : (M.map f).Descends f := ⟨M, rfl⟩

lemma entry (h : M.Descends f) (i : m) (j : n) : M i j ∈ Set.range f := by
  obtain ⟨A, rfl⟩ := h
  exact ⟨A i j, rfl⟩

lemma of_entry (h : ∀ i j, M i j ∈ Set.range f) : M.Descends f :=
  ⟨Matrix.of fun i j => (h i j).choose, Matrix.ext fun i j => (h i j).choose_spec⟩

lemma zero (f : R →+* S) : (0 : Matrix m n S).Descends f :=
  ⟨0, Matrix.map_zero f (_root_.map_zero f)⟩

lemma one [DecidableEq m] (f : R →+* S) : (1 : Matrix m m S).Descends f :=
  ⟨1, Matrix.map_one f (_root_.map_zero f) (_root_.map_one f)⟩

lemma add (h : M.Descends f) (k : N.Descends f) : (M + N).Descends f := by
  obtain ⟨A, rfl⟩ := h
  obtain ⟨B, rfl⟩ := k
  exact ⟨A + B, Matrix.map_add f (_root_.map_add f) _ _⟩

lemma sum {ι : Type*} (s : Finset ι) (A : ι → Matrix m n S)
    (h : ∀ i ∈ s, (A i).Descends f) : (∑ i ∈ s, A i).Descends f := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma mul [Fintype m] {L : Matrix l m S} (h : L.Descends f) (k : M.Descends f) :
    (L * M).Descends f := by
  obtain ⟨A, rfl⟩ := h
  obtain ⟨B, rfl⟩ := k
  exact ⟨A * B, Matrix.map_mul⟩

lemma smul {s : S} (h : M.Descends f) (hs : s ∈ Set.range f) : (s • M).Descends f := by
  obtain ⟨A, rfl⟩ := h
  obtain ⟨r, rfl⟩ := hs
  exact ⟨r • A, Matrix.ext fun _ _ => _root_.map_mul f ..⟩

lemma transpose (h : M.Descends f) : Mᵀ.Descends f :=
  of_entry fun _ _ => h.entry _ _

lemma submatrix (h : M.Descends f) (e : m' → m) (d : n' → n) :
    (M.submatrix e d).Descends f :=
  of_entry fun _ _ => h.entry _ _

lemma tensor {M' : Matrix m' n' S} (h : M.Descends f) (k : M'.Descends f) :
    (M ⊗ₖ M').Descends f := by
  obtain ⟨A, rfl⟩ := h
  obtain ⟨A', rfl⟩ := k
  exact ⟨A ⊗ₖ A', Matrix.ext fun _ _ => _root_.map_mul f ..⟩

lemma fromBlocks {B : Matrix m n' S} {C : Matrix m' n S} {D : Matrix m' n' S}
    (h : M.Descends f) (k : B.Descends f) (h' : C.Descends f) (k' : D.Descends f) :
    (M.fromBlocks B C D).Descends f := by
  obtain ⟨M₀, rfl⟩ := h
  obtain ⟨B₀, rfl⟩ := k
  obtain ⟨C₀, rfl⟩ := h'
  obtain ⟨D₀, rfl⟩ := k'
  exact ⟨M₀.fromBlocks B₀ C₀ D₀, Matrix.fromBlocks_map ..⟩

lemma map_of_comm (h : M.Descends f) {f' : T →+* U} (g : R →+* T) (g' : S →+* U)
    (hc : g'.comp f = f'.comp g) : (M.map g').Descends f' := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨A.map g, ?_⟩
  exact (congrArg (fun e : R →+* U => A.map ⇑e) hc).symm

lemma of_map_left {g : S →+* T} (hg : Function.Injective g)
    (h : (M.map g).Descends (g.comp f)) : M.Descends f := by
  obtain ⟨A, h⟩ := h
  exact ⟨A, Matrix.map_injective hg h⟩

end Matrix.Descends

/-- Chosen lift of a matrix, arbitrary if none exists. -/
def Matrix.descend (M : Matrix m n S) (f : R →+* S) : Matrix m n R :=
  Classical.epsilon fun A => A.map f = M

lemma Matrix.Descends.map_descend {M : Matrix m n S} {f : R →+* S}
    (h : M.Descends f) : (M.descend f).map f = M :=
  Classical.epsilon_spec h

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

namespace BSD.MIso

/-- Descent of an invertible matrix through a ring map. -/
def Descends (A : MIso m n S) (f : R →+* S) : Prop :=
  ∃ A₀ : MIso m n R, A₀.map f = A

namespace Descends

variable {A : MIso m n S} {f : R →+* S}

lemma of_map (A : MIso m n R) (f : R →+* S) : (A.map f).Descends f := ⟨A, rfl⟩

lemma val (h : A.Descends f) : A.val.Descends f := by
  obtain ⟨A₀, rfl⟩ := h
  exact ⟨A₀.val, rfl⟩

lemma inv (h : A.Descends f) : A.inv.Descends f := by
  obtain ⟨A₀, rfl⟩ := h
  exact ⟨A₀.inv, rfl⟩

lemma of_injective (hf : Function.Injective f)
    (h : A.val.Descends f) (k : A.inv.Descends f) : A.Descends f := by
  obtain ⟨B, h⟩ := h
  obtain ⟨C, k⟩ := k
  refine ⟨⟨B, C, ?_, ?_⟩, MIso.ext h⟩
  · apply Matrix.map_injective hf
    simp only [Matrix.map_mul, h, k, val_inv, Matrix.map_one f (_root_.map_zero f) (_root_.map_one f)]
  · apply Matrix.map_injective hf
    simp only [Matrix.map_mul, h, k, inv_val, Matrix.map_one f (_root_.map_zero f) (_root_.map_one f)]

lemma symm (h : A.Descends f) : A.symm.Descends f := by
  obtain ⟨A₀, rfl⟩ := h
  exact ⟨A₀.symm, rfl⟩

lemma one (f : R →+* S) : (1 : MIso m m S).Descends f := ⟨1, map_one f⟩

lemma mul [Fintype l] [DecidableEq l] {B : MIso l m S}
    (h : B.Descends f) (k : A.Descends f) : (B * A).Descends f := by
  obtain ⟨B₀, rfl⟩ := h
  obtain ⟨A₀, rfl⟩ := k
  exact ⟨B₀ * A₀, map_mul ..⟩

lemma submatrix (h : A.Descends f) (e : m' ≃ m) (d : n' ≃ n) :
    (A.submatrix e d).Descends f := by
  obtain ⟨A₀, rfl⟩ := h
  exact ⟨A₀.submatrix e d, rfl⟩

lemma sum {B : MIso m' n' S} (h : A.Descends f) (k : B.Descends f) :
    (A.sum B).Descends f := by
  obtain ⟨A₀, rfl⟩ := h
  obtain ⟨B₀, rfl⟩ := k
  exact ⟨A₀.sum B₀, map_sum ..⟩

lemma map_of_comm (h : A.Descends f) {f' : T →+* U} (g : R →+* T) (g' : S →+* U)
    (hc : g'.comp f = f'.comp g) : (A.map g').Descends f' := by
  obtain ⟨A₀, rfl⟩ := h
  refine ⟨A₀.map g, ?_⟩
  rw [map_map, map_map, hc]

lemma of_map_left {g : S →+* T} (hg : Function.Injective g)
    (h : (A.map g).Descends (g.comp f)) : A.Descends f := by
  obtain ⟨A₀, h⟩ := h
  exact ⟨A₀, map_injective hg h⟩

/-- Chosen lift. -/
def lift (h : A.Descends f) : MIso m n R := h.choose

lemma map_lift (h : A.Descends f) : h.lift.map f = A := h.choose_spec

end Descends
end BSD.MIso
end Semiring

section CommSemiring
variable [CommSemiring R] [CommSemiring S]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

namespace BSD.MIso.Descends

variable {A : MIso m n S} {f : R →+* S}

lemma dual (h : A.Descends f) : A.dual.Descends f := by
  obtain ⟨A₀, rfl⟩ := h
  exact ⟨A₀.dual, rfl⟩

lemma tensor {B : MIso m' n' S} (h : A.Descends f) (k : B.Descends f) :
    (A.tensor B).Descends f := by
  obtain ⟨A₀, rfl⟩ := h
  obtain ⟨B₀, rfl⟩ := k
  exact ⟨A₀.tensor B₀, map_tensor ..⟩

end BSD.MIso.Descends
end CommSemiring

namespace BSD.MIso
variable {k l' : Type*}
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype l'] [DecidableEq l'] [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

section Semiring
variable [Semiring R] [Semiring S] [Semiring T] [Semiring U]

/-- The columns of two invertible matrices give the same lattice (for an injective
ring map); expressed by requiring the change of basis to descend. -/
def SameLattice (f : R →+* S) (A : MIso l m S) (B : MIso l n S) : Prop :=
  (A.symm * B).Descends f

namespace SameLattice

lemma refl (f : R →+* S) (A : MIso l m S) : A.SameLattice f A := by
  unfold SameLattice; rw [symm_mul_self]; exact Descends.one _

variable {f : R →+* S} {A : MIso l m S} {B : MIso l n S}

lemma descends (h : A.SameLattice f B) : (A.symm * B).Descends f := h

lemma val (h : A.SameLattice f B) : (A.inv * B.val).Descends f :=
  h.descends.val

lemma symm (h : A.SameLattice f B) : B.SameLattice f A := h.descends.symm

lemma trans {C : MIso l k S} (h : A.SameLattice f B) (k : B.SameLattice f C) :
    A.SameLattice f C := by
  have t := h.descends.mul k.descends
  rw [mul_assoc, mul_symm_mul] at t
  exact t

lemma mul_left (h : A.SameLattice f B) (C : MIso k l S) :
    (C * A).SameLattice f (C * B) := by
  unfold SameLattice
  rw [symm_mul, mul_assoc, symm_mul_mul]
  exact h

lemma of_mul (A : MIso l m S) {C : MIso m n S} (h : C.Descends f) :
    A.SameLattice f (A * C) := by
  unfold SameLattice; rw [symm_mul_mul]; exact h

lemma descends_right (h : A.SameLattice f B) (k : A.Descends f) : B.Descends f := by
  have t := k.mul h.descends
  rwa [mul_symm_mul] at t

lemma of_descends (h : A.Descends f) (k : B.Descends f) : A.SameLattice f B :=
  h.symm.mul k

lemma sum {A' : MIso l' m' S} {B' : MIso l' n' S}
    (h : A.SameLattice f B) (k : A'.SameLattice f B') :
    (A.sum A').SameLattice f (B.sum B') := by
  unfold SameLattice; rw [symm_sum, ← mul_sum_mul]
  exact h.descends.sum k.descends

lemma map_of_comm (h : A.SameLattice f B) {f' : T →+* U}
    (g : R →+* T) (g' : S →+* U) (hc : g'.comp f = f'.comp g) :
    (A.map g').SameLattice f' (B.map g') := by
  have t := h.descends.map_of_comm g g' hc
  rw [map_mul, map_symm] at t
  exact t

lemma replace_left {i : Type*} (h : A.SameLattice f B) {M : Matrix l i S}
    (k : (B.inv * M).Descends f) : (A.inv * M).Descends f := by
  have t := h.val.mul k
  rwa [Matrix.mul_assoc, val_inv_mul] at t

lemma replace_right {i : Type*} (h : A.SameLattice f B) {M : Matrix i l S}
    (k : (M * A.val).Descends f) : (M * B.val).Descends f := by
  have t := k.mul h.val
  rwa [← Matrix.mul_assoc, mul_val_inv] at t

lemma replace {A' : MIso l' m' S} {B' : MIso l' n' S}
    (h : A.SameLattice f B) (k : A'.SameLattice f B') {M : Matrix l l' S}
    (d : (B.inv * M * B'.val).Descends f) : (A.inv * M * A'.val).Descends f := by
  apply k.symm.replace_right
  rw [Matrix.mul_assoc] at d ⊢
  exact h.replace_left d

end SameLattice
end Semiring

namespace SameLattice
variable [CommSemiring R] [CommSemiring S] {f : R →+* S} {A : MIso l m S} {B : MIso l n S}

lemma dual (h : A.SameLattice f B) : A.dual.SameLattice f B.dual := by
  unfold SameLattice; rw [symm_dual, ← dual_mul]
  exact h.descends.dual

lemma tensor {A' : MIso l' m' S} {B' : MIso l' n' S}
    (h : A.SameLattice f B) (k : A'.SameLattice f B') :
    (A.tensor A').SameLattice f (B.tensor B') := by
  unfold SameLattice; rw [symm_tensor, ← mul_tensor_mul]
  exact h.descends.tensor k.descends

end SameLattice
end BSD.MIso

end OAI.NumberTheory.BirchSwinnertonDyer

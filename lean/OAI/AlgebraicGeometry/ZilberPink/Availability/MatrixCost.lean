module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarEstimates
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Cost estimates for matrices
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [CommRing K] [Readout V K]
variable {p q r : V → Prop}
variable {i j k l : Type}

/-- Cost estimate on entries. -/
def MaxEntry (p : V → Prop) (A : Matrix i j K) : Prop :=
  ∀ a b, Holds p (A a b)

/-- Cost estimate in both directions. -/
structure Both (p : V → Prop) [DecidableEq i] [Fintype i] (g : GL i K) : Prop where
  val : MaxEntry p g.val
  back : MaxEntry p g⁻¹.val

namespace MaxEntry

variable {A B : Matrix i j K}

lemma relax (h : MaxEntry p A) (m : BoundLE p q) : MaxEntry q A :=
  fun a b => (h a b).relax m

lemma submatrix (h : MaxEntry p A) (f : k → i) (g : l → j) :
    MaxEntry p (A.submatrix f g) := fun _ _ => h _ _

lemma reindex (h : MaxEntry p A) (f : i ≃ k) (g : j ≃ l) :
    MaxEntry p (A.reindex f g) := fun _ _ => h _ _

lemma transpose (h : MaxEntry p A) : MaxEntry p Aᵀ := fun _ _ => h _ _

lemma zero [AddCut p] : MaxEntry p (0 : Matrix i j K) :=
  fun _ _ => Holds.zero

lemma neg (h : MaxEntry p A) : MaxEntry p (-A) := fun a b => (h a b).neg

lemma add [AddCut p] (h : MaxEntry p A) (g : MaxEntry p B) :
    MaxEntry p (A+B) := fun a b => (h a b).add (g a b)

lemma sub [AddCut p] (h : MaxEntry p A) (g : MaxEntry p B) :
    MaxEntry p (A-B) := fun a b => (h a b).sub (g a b)

lemma sum [AddCut p] {α : Type*} {s : Finset α} {f : α → Matrix i j K}
    (h : ∀ a ∈ s, MaxEntry p (f a)) : MaxEntry p (∑ a ∈ s, f a) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma mul [MulTo p q r] [AddCut r] [Fintype j]
    {B : Matrix j k K} (h : MaxEntry p A) (g : MaxEntry q B) :
    MaxEntry r (A * B) := fun _ _ => Holds.sum (fun _ _ => (h _ _).mul (g _ _))

lemma mul' [MulTo q p r] [AddCut r] [Fintype j]
    {B : Matrix j k K} (h : MaxEntry p A) (g : MaxEntry q B) :
    MaxEntry r (A * B) := fun _ _ => Holds.sum (fun _ _ => (h _ _).mul' (g _ _))

lemma smul [MulTo p q r] {a : K} (ha : Holds p a) (h : MaxEntry q A) :
    MaxEntry r (a • A) := fun _ _ => ha.mul (h _ _)

lemma diagonal [AddCut p] [DecidableEq i] {d : i → K} (h : ∀ a, Holds p (d a)) :
    MaxEntry p (diagonal d) := by
  intro a b
  rw [diagonal_apply]
  split
  · exact h a
  · exact Holds.zero

lemma one [AddCut p] [OneCut p] [Nontrivial K] [DecidableEq i] :
    MaxEntry p (1 : Matrix i i K) := diagonal (fun _ => Holds.one)

lemma fromBlocks {B : Matrix i l K} {C : Matrix k j K} {D : Matrix k l K}
    (ha : MaxEntry p A) (hb : MaxEntry p B) (hc : MaxEntry p C) (hd : MaxEntry p D) :
    MaxEntry p (fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _

lemma fromRows {B : Matrix k j K}
    (ha : MaxEntry p A) (hb : MaxEntry p B) :
    MaxEntry p (fromRows A B) := by
  rintro (_|_) _
  · exact ha _ _
  · exact hb _ _

lemma fromCols {B : Matrix i k K}
    (ha : MaxEntry p A) (hb : MaxEntry p B) :
    MaxEntry p (fromCols A B) := by
  rintro _ (_|_)
  · exact ha _ _
  · exact hb _ _

lemma kron [MulTo p q r] {B : Matrix k l K}
    (ha : MaxEntry p A) (hb : MaxEntry q B) :
    MaxEntry r (A ⊗ₖ B) := fun _ _ => (ha _ _).mul (hb _ _)

lemma pow [Alcove p] [Nontrivial K] [DecidableEq i] [Fintype i]
    {A : Matrix i i K} (h : MaxEntry p A) (n : ℕ) : MaxEntry p (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul h

end MaxEntry

variable [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]

namespace Both

variable {g h : GL i K}

lemma relax (a : Both p g) (m : BoundLE p q) :
    Both q g := ⟨a.val.relax m, a.back.relax m⟩

lemma one [AddCut p] [OneCut p] [Nontrivial K] :
    Both p (1 : GL i K) := ⟨.one, .one⟩

lemma inv (a : Both p g) : Both p g⁻¹ := ⟨a.back,a.val⟩

lemma mul [MulTo p q r] [AddCut r] (a : Both p g) (b : Both q h) :
    Both r (g*h) := ⟨a.val.mul b.val, b.back.mul' a.back⟩

lemma mul' [MulTo q p r] [AddCut r] (a : Both p g) (b : Both q h) :
    Both r (g*h) := ⟨a.val.mul' b.val, b.back.mul a.back⟩

lemma reindex (a : Both p g) (e : i ≃ j) : Both p (glReindex e g) :=
  ⟨a.val.reindex e e,a.back.reindex e e⟩

lemma sum [AddCut p] {h : GL j K} (a : Both p g) (b : Both p h) :
    Both p (glSum (g,h)) :=
  ⟨a.val.fromBlocks .zero .zero b.val,a.back.fromBlocks .zero .zero b.back⟩

lemma tens [MulTo p q r] {h : GL j K} (a : Both p g) (b : Both q h) :
    Both r (glTens (g,h)) := ⟨a.val.kron b.val,a.back.kron b.back⟩

lemma dual (a : Both p g) : Both p (glDual g) :=
  ⟨a.back.transpose,a.val.transpose⟩

end Both
end OAI.AlgebraicGeometry.ZilberPink.Availability

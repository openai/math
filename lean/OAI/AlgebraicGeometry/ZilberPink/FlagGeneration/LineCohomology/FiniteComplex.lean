module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Filtration

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# A finite board

We solve a surjective matrix problem.
This computes enough cycles cheaply to find flag bases.
Here is the board setup. M is chosen to exceed the transition
degree loss between split weight and finite adapted coordinates.
The board is for a requested step p of cohomology:

* Left input: f in [-M,-1] in finite adapted coordinates, projected to step p.
* Right input: b in [-2M,d] in infinity adapted coordinates, projected to step p-1.
* ValuedLattice slots: coefficients in [-M,-1] of b+Df, in finite adapted coordinates.
* Reading: a given by the nonnegative powers.
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

namespace LaurentComplex
variable (U : LaurentComplex R d n)

abbrev Src (n : Type) (d M : ℕ) := Idx n M ⊕ Idx n (2*M+d+1)

abbrev Slots (M : ℕ) (p : ℤ) := {i : Idx n M // p-1 ≤ U.grade i.2}

variable (M : ℕ) (p : ℤ)

def left : (Src n d M → R) →ₗ[R] Col n R :=
  (U.face.symm.restrictScalars R).toLinearMap.comp
    (((shade U.grade p).restrictScalars R).comp
      ((pack (-(M:ℤ))).comp (LinearMap.funLeft R R Sum.inl)))

def right : (Src n d M → R) →ₗ[R] Col n R :=
  (U.tail.symm.restrictScalars R).toLinearMap.comp
    (((shade U.grade (p-1)).restrictScalars R).comp
      ((pack (-2*M)).comp (LinearMap.funLeft R R Sum.inr)))

def slotsRaw : (Src n d M → R) →ₗ[R] Col n R :=
  (U.face.restrictScalars R).toLinearMap.comp (U.right M p + U.D.comp (U.left M p))

def reading : (Src n d M → R) →ₗ[R] Col n R :=
  (U.face.symm.restrictScalars R).toLinearMap.comp ((cut (Set.Ici 0)).comp (U.slotsRaw M p))

def cycleConstraints : (Src n d M → R) →ₗ[R] (U.Slots M p → R) :=
  (LinearMap.funLeft R R Subtype.val).comp ((window (-(M:ℤ)) M).comp (U.slotsRaw M p))

def board : Matrix (U.Slots M p) (Src n d M) R :=
  LinearMap.toMatrix' (U.cycleConstraints M p)

lemma left_eq (x) :
    U.left M p x = U.face.symm (shade U.grade p (pack (-(M:ℤ)) (x ∘ Sum.inl))) := rfl

lemma right_eq (x) :
    U.right M p x = U.tail.symm (shade U.grade (p-1) (pack (-2*M) (x ∘ Sum.inr))) := rfl

lemma slotsRaw_eq (x) :
    U.slotsRaw M p x = U.face (U.right M p x + U.D (U.left M p x)) := rfl

lemma reading_eq (x) :
    U.reading M p x = U.face.symm (cut (Set.Ici 0) (U.slotsRaw M p x)) := rfl

lemma board_mulVec (x) :
    U.board M p *ᵥ x = U.cycleConstraints M p x :=
  LinearMap.toMatrix'_mulVec ..

lemma cycleConstraints_eq (x i) :
    U.cycleConstraints M p x i = window (-(M:ℤ)) M (U.slotsRaw M p x) i.1 := rfl

lemma board_eq (i j) :
    U.board M p i j = U.cycleConstraints M p (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply ..

variable (φ : R →+* S)

@[simp] lemma carry_left (x) :
    carry (lmap φ) (U.left M p x) = (U.map φ).left M p (carry φ x) := by
  rw [left_eq, left_eq, carry_face_symm, carry_shade, carry_pack]; rfl

@[simp] lemma carry_right (x) :
    carry (lmap φ) (U.right M p x) = (U.map φ).right M p (carry φ x) := by
  rw [right_eq, right_eq, carry_tail_symm, carry_shade, carry_pack]; rfl

@[simp] lemma carry_slotsRaw (x) :
    carry (lmap φ) (U.slotsRaw M p x) = (U.map φ).slotsRaw M p (carry φ x) := by
  simp [slotsRaw_eq]

@[simp] lemma carry_reading (x) :
    carry (lmap φ) (U.reading M p x) = (U.map φ).reading M p (carry φ x) := by
  simp [reading_eq]

lemma map_cycleConstraints (x i) :
    φ (U.cycleConstraints M p x i) = (U.map φ).cycleConstraints M p (carry φ x) i := by
  rw [cycleConstraints_eq, ← carry_apply, carry_window, carry_slotsRaw]
  rfl

lemma map_board :
    (U.board M p).map φ = (U.map φ).board M p := by
  ext i j
  erw [map_apply, board_eq, board_eq, map_cycleConstraints]
  have h : carry φ (Pi.single j 1) = Pi.single j 1 := by
    funext; simp [Pi.single_apply, apply_ite φ]
  rw [h]

/-- M bounds degree loss. -/
structure Room : Prop where
  forward {x k} : Wt U.δ x k → UpTo (U.face x) (k+M)
  backward {x k} : UpTo x k → Wt U.δ (U.face.symm x) (k+M)

def ink (A : Matrix n n (LP R)) :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => width (A i j)

/-- A safe board size. -/
def size : ℕ := amp U.δ + ink U.s.val + ink (U.s⁻¹).val

omit [DecidableEq n] in
lemma ink_up (A : Matrix n n (LP R)) (i j) : Up (A i j) (ink A) := by
  suffices width (A i j) ≤ ink A from (width_le.mp this).2
  unfold ink
  exact Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.le_sup (f := fun j => width (A i j)) (Finset.mem_univ j))

lemma room_size : (U.map φ).Room U.size := by
  constructor
  · intro x k hx
    rw [face_eq]
    refine hx.mulVec fun i j => ((ink_up U.s.val i j).lmap φ).mono ?_
    rw [map_δ]; unfold size
    have := amp_bound U.δ j; omega
  · intro x k hx
    rw [face_symm_eq]
    refine hx.mulVec fun i j => ((ink_up (U.s⁻¹).val i j).lmap φ).mono ?_
    rw [map_δ]; unfold size
    have := amp_bound U.δ i; omega

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Paired homotopies

Computation of the boundary of a backward map supported on the paired slots.
Applications:

* Invertible pivots imply contractibility.
* A retract of paired complexes gives a homotopy equivalence if, on the
  complement, the pivot is identity. This works without having to specify
  a complement.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

noncomputable section

namespace BSD.P3.Paired

variable {C : Type*} [Category C] [Preadditive C]
  {I : Type*} [AddCommGroup I] [One I] {R S T : I → C}
  {D : Type*} [Category D] [Preadditive D]

section

variable (x : Blocks R) (y : Blocks S) (h : ∀ i, R i ⟶ S i)

/-- Off-diagonal block of the boundary in degree `i+1`. -/
def off (i : I) : R i ⟶ S (i + 1) :=
  x.a i ≫ h (i + 1) + h i ≫ y.c i

/-- Backward map between paired terms, supported on the lane shared by them. -/
def backward {l i i' j : I} (e : i = i')
    (s : BinSum (R i') (R j)) (t : BinSum (S l) (S i)) : s.pt ⟶ t.pt :=
  s.mat t 0 0 (eqToHom (congrArg R e.symm) ≫ h i) 0

lemma backward_formula {l i i' j j' k : I}
    (hl : l + 1 = i) (e : i = i') (hi : i' + 1 = j) (f : j = j') (hj : j + 1 = k)
    (t₀ : BinSum (S l) (S i)) (s : BinSum (R i') (R j)) (t : BinSum (S i') (S j))
    (s₁ : BinSum (R j') (R k)) :
    x.block' hi f hj s s₁ ≫ backward h f s₁ t +
      backward h e s t₀ ≫ y.block' hl e (by rw [e, hi]) t₀ t =
        s.mat t (h i' ≫ y.p i') 0
          (off x y h i' ≫ eqToHom (congrArg S hi)) (x.p j ≫ h j) := by
  subst j' k j i' i
  simp [backward, Blocks.block, BinSum.mat_mat, ← BinSum.mat_add, off]

end

namespace Pair

variable {X Y : Pair C I} (s : Sums X.R) (t : Sums Y.R)

lemma d_rel {i j : I} (h : i + 1 = j) :
    (X.complex' s).d i j =
      X.blocks.block' (sub_add_cancel i 1)
        (show i = j - 1 by rw [← h, add_sub_cancel_right]) h (s i) (s j) := by
  subst j
  exact complex'_d ..

section

variable (X Y : Pair C I) (s : Sums X.R) (t : Sums Y.R) (h : ∀ i, X.R i ⟶ Y.R i)

def backwardMap (j i : I) (e : i + 1 = j) : (X.complex' s).X j ⟶ (Y.complex' t).X i :=
  backward h (show i = j - 1 by rw [← e, add_sub_cancel_right]) (s j) (t i)

/-- `dh+hd`. -/
def boundary : X.complex' s ⟶ Y.complex' t :=
  Homotopy.nullHomotopicMap' (X.backwardMap Y s t h)

def nullHomotopy : Homotopy (X.boundary Y s t h) 0 :=
  Homotopy.nullHomotopy' _

lemma boundary_f (j : I) :
    (X.boundary Y s t h).f j =
      (s j).mat (t j) (h (j - 1) ≫ Y.blocks.p (j - 1)) 0
        (off X.blocks Y.blocks h (j - 1) ≫ eqToHom (congrArg Y.R (sub_add_cancel j 1)))
        (X.blocks.p j ≫ h j) := by
  rw [boundary, Homotopy.nullHomotopicMap'_f (k₂ := j - 1) (k₀ := j + 1)
        (show (j - 1) + 1 = j from sub_add_cancel j 1) rfl]
  rw [d_rel s rfl, d_rel t (sub_add_cancel j 1)]
  exact backward_formula _ _ _ _ rfl _ _ _ _ _ _ _

end

/-! ### Invertible pivots -/

section

variable (X : Pair C I) (s : Sums X.R) [∀ i, IsIso (X.blocks.p i)]

lemma boundary_inv_p : X.boundary X s s (fun i ↦ inv (X.blocks.p i)) = 𝟙 _ := by
  have ho (i : I) :
      off X.blocks X.blocks (fun i ↦ inv (X.blocks.p i)) i = 0 := by
    rw [off, ← cancel_epi (X.blocks.p i), ← cancel_mono (X.blocks.p (i + 1))]
    simpa using X.isDiff.pa i
  ext
  simp [boundary_f, ho]

/-- Invertible pivots give a contraction. -/
def contraction : Homotopy (𝟙 (X.complex' s)) 0 :=
  (Homotopy.ofEq (X.boundary_inv_p s).symm).trans (X.nullHomotopy ..)

lemma acyclic [∀ i, (X.complex' s).HasHomology i] : (X.complex' s).Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  simpa using (X.contraction s).homologyMap_eq i

end

/-! ### Basic pairs on a complement -/

/-- When an endomorphism is supported where the pivot is identity
(in the sense of the displayed equation), it is its own backward homotopy. -/
lemma boundary_eq (e : X ⟶ X) (hp : ∀ i, e.f i ≫ X.blocks.p i = e.f i) :
    X.boundary X s s e.f = complexMap' s s e := by
  have ho (i : I) : off X.blocks X.blocks e.f i = 0 := by
    have h := e.f i ≫= X.isDiff.pa i
    rw [Preadditive.comp_add, ← Category.assoc, hp, e.comm.a,
        e.comm.c_assoc, hp, ← e.comm.c, comp_zero] at h
    exact h
  ext j
  rw [boundary_f, hp, ho, zero_comp, ← e.comm.p, hp]
  rfl

/-- A retraction to the smaller complex is a homotopy equivalence
if the complementary pivot is the identity. -/
@[simps hom inv]
def retractEquiv (r : Retract Y X)
    (hp : ∀ i, (𝟙 _ - r.r.f i ≫ r.i.f i) ≫ X.blocks.p i = 𝟙 _ - r.r.f i ≫ r.i.f i) :
    HomotopyEquiv (X.complex' s) (Y.complex' t) where
  hom := complexMap' s t r.r
  inv := complexMap' t s r.i
  homotopyHomInvId := by
    apply Homotopy.symm
    refine Homotopy.equivSubZero.symm ?_
    let e : X ⟶ X := 𝟙 X - r.r ≫ r.i
    refine (Homotopy.ofEq ?_).trans (X.nullHomotopy X s s e.f)
    rw [boundary_eq s e hp, complexMap'_comp]
    ext
    simp [e, BinSum.map_sub]
  homotopyInvHomId := Homotopy.ofEq (by simp [complexMap'_comp])

/-- Expansion always preserves homotopy type. -/
def expandEquiv (X : Pair C I) (ρ : ∀ i, Retract (X.R i) (S i))
    (t : Sums S) (s : Sums X.R) :
    HomotopyEquiv ((X.expand ρ).complex' t) (X.complex' s) :=
  retractEquiv _ _ (X.expandRetract ρ) <| by
    intro i
    simp [Blocks.expand]

/-- Compression preserves homotopy type if the complementary pivot
is identity. -/
def compressEquiv (X : Pair C I) (ρ : ∀ i, Retract (S i) (X.R i))
    (h : Inter X.blocks X.blocks (fun i ↦ (ρ i).r ≫ (ρ i).i))
    (hp : ∀ i, (𝟙 _ - (ρ i).r ≫ (ρ i).i) ≫ X.blocks.p i =
      𝟙 _ - (ρ i).r ≫ (ρ i).i)
    (s : Sums X.R) (t : Sums S) :
    HomotopyEquiv (X.complex' s) ((X.compress ρ h).complex' t) :=
  retractEquiv _ _ (X.compressRetract ρ h) hp

end Pair

end BSD.P3.Paired

end
end OAI.NumberTheory.BirchSwinnertonDyer

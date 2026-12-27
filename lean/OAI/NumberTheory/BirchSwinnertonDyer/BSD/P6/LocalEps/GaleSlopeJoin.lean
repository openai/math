module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction

/-! # Crystalline matrix hypotheses for the Join slope relation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common Common.Hodge
open scoped TensorProduct

variable {p : Nat.Primes}

/-- Scalar extension on the **coefficient** side. -/
abbrev JoinRing (K : Base p) := K ⊗[ℚ_[p]] BCris p


structure Word (K : Base p) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  V : ι → CRep ℚ_[p] (Gp p)
  [mt (i : ι) : IsModuleTopology ℚ_[p] (V i)]
  b : ∀ i, Coord (V i)
  c : ι → Kˣ

attribute [instance] Word.fin Word.dec Word.mt

variable {K : Base p}

instance (X : Word K) (i : X.ι) : Module.Finite ℚ_[p] (X.V i) :=
  (X.b i).finiteDimensional

abbrev Word.IX (X : Word K) := Σ i, (X.b i).ι

abbrev Word.Mat (X Y : Word K) := Matrix X.IX Y.IX (JoinRing K)

def JoinRing.gal (K : Base p) (g : Gp p) : JoinRing K →ₐ[K] JoinRing K :=
  Algebra.TensorProduct.map (.id K K) (MulSemiringAction.toAlgHom ℚ_[p] (BCris p) g)

def JoinRing.phi (K : Base p) : JoinRing K →ₐ[K] JoinRing K :=
  Algebra.TensorProduct.map (.id K K) BCris.phi

@[simp] lemma JoinRing.gal_tmul (g : Gp p) (x : K) (y : BCris p) :
    gal K g (x ⊗ₜ y) = x ⊗ₜ (g • y) :=
  Algebra.TensorProduct.map_tmul ..

@[simp] lemma JoinRing.phi_tmul (x : K) (y : BCris p) :
    phi K (x ⊗ₜ y) = x ⊗ₜ BCris.phi y :=
  Algebra.TensorProduct.map_tmul ..

structure IsJoin {X Y : Word K} (M : X.Mat Y) : Prop where
  gal (g : Gp p) (i : X.ι) (j : Y.ι) (a : (X.b i).ι) (b : (Y.b j).ι) :
    (∑ k, (X.b i).ρ g a k • JoinRing.gal K g (M ⟨i,k⟩ ⟨j,b⟩)) =
    ∑ k, (Y.b j).ρ g k b • M ⟨i,a⟩ ⟨j,k⟩
  phi (i : X.IX) (j : Y.IX) :
    (X.c i.1 : K) • JoinRing.phi K (M i j) = (Y.c j.1 : K) • M i j

/-- An isomorphism from word `Y` to word `X` over `K ⊗ BCris`, intertwining
Galois and scaled Frobenius (scalars given by the `.c` decorations). -/
structure JoinMat (X Y : Word K) where
  mat : X.Mat Y
  inv : Y.Mat X
  mat_mul_inv : mat * inv = 1
  inv_mul_mat : inv * mat = 1
  mat_join : IsJoin mat
  inv_join : IsJoin inv

def JoinMat.symm {X Y : Word K} (m : JoinMat X Y) : JoinMat Y X where
  mat := m.inv
  inv := m.mat
  mat_mul_inv := m.inv_mul_mat
  inv_mul_mat := m.mat_mul_inv
  mat_join := m.inv_join
  inv_join := m.mat_join

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

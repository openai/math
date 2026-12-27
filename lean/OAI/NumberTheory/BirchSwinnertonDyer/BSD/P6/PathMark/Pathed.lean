module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Symbol

/-!
# Path presentations

Common input interface for the Motion result and SampleIV symbols.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common TruncPath Plate P4
open scoped TensorProduct Analytic _root_.Matrix

variable (U : Cord meshQ)

variable {X : Type} [TopologicalSpace X] {d : ℕ} {y z : X}

/-- Scalar extension for path module maps into a rational vector space. -/
def grow (K : Type) [Field K] [CharZero K] {V : Type} [AddCommGroup V] [Module ℚ V]
    (t : P ℚ d y z →ₗ[ℚ] V) :
    P K d y z →ₗ[K] K ⊗[ℚ] V :=
  t.baseChange K ∘ₗ (isBaseChange ℚ d K y z).equiv.symm.toLinearMap

/-- A path presentation of an augmented object. -/
structure Presentation (a : U.space →ₗ[ℚ] ℚ) where
  X : Sch ℚ
  curve : X.IsAffineCurve
  d : ℕ
  y : X.pts ℚ
  z : X.pts ℚ
  F : Flag d (cx X y)
  good : GoodFil (X.bc incQ) d _ F
  t : RatP X ℚ d y z →ₗ[ℚ] U.space
  lift (x) : a (t x) = aug x
  fil : ∀ x ∈ F (cx X z), grow ℂ t x ∈ U.hodge.F 0
  gal (ℓ : Nat.Primes) (g x) : grow ℚ_[ℓ] t (galQ X d y z ℓ g x) =
    U.gal ℓ g (grow ℚ_[ℓ] t x)

/-- For honest objects, says there is a rational path presentation
compatible with good holomorphic filtration and Galois at all primes. -/
def Pathed (a : U.space →ₗ[ℚ] ℚ) : Prop :=
  Nonempty (Presentation U a)

variable {U} {a : U.space →ₗ[ℚ] ℚ}

variable {K : Type} [Field K] [CharZero K] {V : Type} [AddCommGroup V] [Module ℚ V]

theorem grow_apply (t : P ℚ d y z →ₗ[ℚ] V) (x : P K d y z) :
    grow K t x = t.baseChange K ((isBaseChange ℚ d K y z).equiv.symm x) := rfl

@[simp] theorem grow_extend (t : P ℚ d y z →ₗ[ℚ] V) (x : P ℚ d y z) :
    grow K t (extend K x) = ExtQ.emb K (t x) := by
  rw [grow_apply, IsBaseChange.equiv_symm_apply]
  exact LinearMap.baseChange_tmul ..

@[simp] theorem grow_cls (t : P ℚ d y z →ₗ[ℚ] V) (p : Arc y z) :
    grow K t (cls K d p) = ExtQ.emb K (t (cls ℚ d p)) := by
  rw [← grow_extend, extend_cls]

theorem Presentation.row (P : Presentation U a) (x : RatP P.X K P.d P.y P.z) :
    BC.row a (grow K P.t x) = aug x := by
  induction x using TruncPath.P.inductionOn <;> simp [P.lift, *]

private theorem prolong_eq {ι : Type} [Finite ι]
    (r : V →ₗ[ℚ] ι → ℚ) (t : P ℚ d y z →ₗ[ℚ] V) (x : P K d y z) :
    Symbol.prolong K (r ∘ₗ t) x = BC.col ℚ K ι (r.baseChange K (grow K t x)) := by
  induction x with
  | cls p =>
    ext i
    rw [Symbol.prolong_cls,grow_cls,ExtQ.baseChange_emb,BC.col_apply, ExtQ.row_emb]
    rfl
  | _ => simp [*]

/-- Reading a simultaneous archimedean/Galois symbol via
an augmented object with a path presentation. -/
theorem Pathed.backed (h : Pathed U a)
    {V : Coeff} (s : Symbol V) (r : U.space →ₗ[ℚ] V.ι → ℚ)
    (arch_real : V.conj.castInt ℂ *ᵥ s.arch = star s.arch)
    (z_conj : ∀ ℓ : Nat.Primes, s.z ℓ qbarConj = 0)
    (fil : ∀ x ∈ U.hodge.F 0,
      BC.col ℚ ℂ V.ι (r.baseChange ℂ x) + BC.row a x • s.arch = 0)
    (gal : ∀ (ℓ : Nat.Primes) (g x),
      BC.col ℚ ℚ_[ℓ] V.ι (r.baseChange ℚ_[ℓ] (U.gal ℓ g x)) =
        V.actQ ℓ g *ᵥ BC.col ℚ ℚ_[ℓ] V.ι (r.baseChange ℚ_[ℓ] x) +
        BC.row a x • s.z ℓ g) :
    s.Backed := by
  obtain ⟨P⟩ := h
  refine ⟨arch_real,z_conj,⟨@Symbol.Backing.mk V s P.X P.curve P.d P.y P.z P.F P.good
    (r ∘ₗ P.t) ?_ ?_⟩⟩
  · intro x hx
    rw [prolong_eq, ← P.row]
    exact fil _ (P.fil _ hx)
  · intro ℓ g x
    rw [prolong_eq,prolong_eq, ← P.row, P.gal]
    exact gal ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark

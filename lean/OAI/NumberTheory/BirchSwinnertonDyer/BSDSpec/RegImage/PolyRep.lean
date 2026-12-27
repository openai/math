module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.BirchSwinnertonDyer.Nesbitt

/-!
# Polynomial representations

We use polynomial representations of matrix monoids, with compatible
transpose. Thus semisimple over ℚ by the transpose trick; Brauer–Nesbitt
gives a conjugacy criterion, just character equality at rational points.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

open Matrix

structure PolyRep (n m : ℕ) where
  run {A : Type} [CommRing A] : Mat A n →* Mat A m
  natural {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : Mat A n) :
    run (g.map f) = (run g).map f
  transpose (g : Mat ℚ n) : run (gᵀ) = (run g)ᵀ

namespace PolyRep

variable {n m k : ℕ}

abbrev Fun (n : ℕ) := Mat ℚ n → ℚ

def char (ρ : PolyRep n m) : Fun n :=
  fun g => (ρ.run g).trace

theorem char_one (ρ : PolyRep n m) :
    ρ.char 1 = m := by simp [char]

def gl (ρ : PolyRep n m) (A : Type) [CommRing A] :
    SquareGL A n →* SquareGL A m :=
  Units.map ρ.run

section

open _root_.Representation Representation

private def rep (ρ : PolyRep n m) : Representation ℚ (Mat ℚ n) (Fin m → ℚ) :=
  toLinAlgEquiv'.toAlgHom.toMonoidHom.comp ρ.run

private theorem ss (ρ : PolyRep n m) : IsSemisimpleRepresentation ρ.rep := by
  let B : LinearMap.BilinForm ℚ (Fin m → ℚ) := dotProductBilin ℚ ℚ
  have hB : B.IsRefl := fun x y h => (dotProduct_comm y x).trans h
  refine ⟨fun V => ?_⟩
  let W : Subrepresentation ρ.rep :=
    { toSubmodule := B.orthogonal V.toSubmodule
      apply_mem_toSubmodule := fun g x hx y hy => by
        change y ⬝ᵥ ρ.run g *ᵥ x = 0
        rw [dotProduct_mulVec, ← mulVec_transpose, ← ρ.transpose]
        exact hx _ (V.apply_mem_toSubmodule gᵀ hy) }
  have h : IsCompl V.toSubmodule W.toSubmodule :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hB).mpr
      (Submodule.disjoint_def.mpr fun x hv hw => dotProduct_self_eq_zero.mp (hw x hv))
  exact ⟨W, fun _ v w => h.disjoint v w, fun _ v w => h.codisjoint v w⟩

variable {ρ σ : PolyRep n m}

private theorem intertwines (e : ρ.char = σ.char) :
    ∃ b : SquareGL ℚ m, ∀ g, b.val * ρ.run g = σ.run g * b.val := by
  have := ρ.ss
  have := σ.ss
  obtain ⟨u⟩ : Nonempty (ρ.rep.Equiv σ.rep) := equiv_of_trace_eq fun g =>
    (trace_toLin'_eq _).trans ((congrFun e g).trans (trace_toLin'_eq _).symm)
  let w : (Module.End ℚ (Fin m → ℚ))ˣ :=
    ⟨u.toLinearMap, u.toLinearEquiv.symm.toLinearMap, LinearMap.ext (u.right_inv),
      LinearMap.ext (u.left_inv)⟩
  refine ⟨Units.map toLinAlgEquiv'.symm.toAlgHom.toMonoidHom w, fun g => ?_⟩
  change toLinAlgEquiv'.symm w.val * _ = _ * toLinAlgEquiv'.symm w.val
  apply toLinAlgEquiv'.injective
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
  exact u.isIntertwining' g

open MvPolynomial

theorem conjugate (A : Type) [CommRing A] [Algebra ℚ A] (e : ρ.char = σ.char) :
    ∃ b : SquareGL A m, ∀ g, b * ρ.gl A g = σ.gl A g * b := by
  obtain ⟨b, hb⟩ := intertwines e
  refine ⟨SquareGL.map (algebraMap ℚ A) _ b, fun g => Units.ext ?_⟩
  let X : Mat (MvPolynomial (Fin n × Fin n) ℚ) n :=
    Matrix.of fun i j => MvPolynomial.X (i, j)
  let B := b.val.map (C (σ := Fin n × Fin n))
  have h : B * ρ.run X = σ.run X * B := by
    ext i j : 1
    refine MvPolynomial.funext fun x => ?_
    have hB : B.map (eval x) = b.val := by ext; simp [B]
    suffices (B * ρ.run X).map (eval x) = (σ.run X * B).map (eval x) from
      congrArg (fun t => t i j) this
    rw [Matrix.map_mul, Matrix.map_mul, hB, ← ρ.natural, ← σ.natural, hb]
  let φ := eval₂Hom (algebraMap ℚ A) (fun p : Fin n × Fin n => g.val p.1 p.2)
  have hB : B.map φ = b.val.map (algebraMap ℚ A) := by ext; simp [B, φ]
  have hX : X.map φ = g.val := by ext; simp [X, φ]
  have he : (B * ρ.run X).map φ = _ := congrArg (Matrix.map · φ) h
  rw [Matrix.map_mul, Matrix.map_mul, hB, ← ρ.natural, ← σ.natural, hX] at he
  exact he

end

def std (n : ℕ) : PolyRep n n where
  run := .id _
  natural _ _ := rfl
  transpose _ := rfl

def const (n m : ℕ) : PolyRep n m where
  run := 1
  natural := by simp
  transpose := by simp

theorem char_const (n m : ℕ) :
    (const n m).char = fun _ => (m:ℚ) := by
  funext
  exact char_one (const n m)

def comp (σ : PolyRep m k) (ρ : PolyRep n m) : PolyRep n k where
  run := σ.run.comp ρ.run
  natural := by intros; simp only [MonoidHom.comp_apply, ρ.natural, σ.natural]
  transpose := by intros; simp only [MonoidHom.comp_apply, ρ.transpose, σ.transpose]

theorem char_comp (σ : PolyRep m k) (ρ : PolyRep n m) (g) :
    (σ.comp ρ).char g = σ.char (ρ.run g) := rfl

def sum (ρ : PolyRep n m) (σ : PolyRep n k) : PolyRep n (m+k) where
  run := (Mat.block _ m k).comp (ρ.run.prod σ.run)
  natural := by intros; simp [ρ.natural, σ.natural, Mat.block_map]
  transpose := by intros; simp [ρ.transpose, σ.transpose, Mat.block_transpose]

theorem char_sum (ρ : PolyRep n m) (σ : PolyRep n k) :
    (ρ.sum σ).char = ρ.char + σ.char := by
  funext g
  simp [sum, char, trace, Fin.sum_univ_add, Mat.block_LL, Mat.block_RR]

def pad (h : m ≤ k) : PolyRep m k where
  run := Mat.pad _ h
  natural _ _ := Mat.pad_map ..
  transpose _ := Mat.pad_transpose ..

theorem char_pad (h : m ≤ k) (g) :
    (pad h).char g = g.trace + ((k:ℚ)-m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [char, pad, Mat.pad_add g k, sum, std, const] using
    congrFun (char_sum (std m) (const m k)) g

theorem gl_sum (ρ : PolyRep n m) (σ : PolyRep n k)
    {A : Type} [CommRing A] (g : SquareGL A n) :
    (ρ.sum σ).gl A g = SquareGL.block A m k (ρ.gl A g, σ.gl A g) :=
  Units.ext rfl

theorem gl_const {A : Type} [CommRing A] (g : SquareGL A n) :
    (const n m).gl A g = 1 := Units.ext rfl

theorem gl_std {A : Type} [CommRing A] :
    (std n).gl A = MonoidHom.id _ :=
  MonoidHom.ext fun _ => Units.ext rfl

theorem gl_pad {A : Type} [CommRing A] (h : m ≤ k) :
    (pad h).gl A = SquareGL.pad A h := rfl

theorem gl_comp (σ : PolyRep m k) (ρ : PolyRep n m) (A : Type) [CommRing A] :
    (σ.comp ρ).gl A = (σ.gl A).comp (ρ.gl A) :=
  MonoidHom.ext fun _ => Units.ext rfl

theorem right (A : Type) [CommRing A] [Algebra ℚ A] (m k : ℕ) :
    ∃ b : SquareGL A (m+k), ∀ g : SquareGL A k,
      b * SquareGL.pad A (Nat.le_add_left k m) g = SquareGL.block A m k (1,g) * b := by
  have e : (pad (Nat.le_add_left k m)).char = ((const k m).sum (std k)).char := by
    rw [char_sum, char_const]
    funext g
    rw [char_pad, Pi.add_apply, Nat.cast_add, add_sub_cancel_right, add_comm]
    rfl
  simpa only [gl_sum, gl_const, gl_std, gl_pad, MonoidHom.id_apply] using conjugate A e

open scoped Kronecker

def kron (A : Type) [CommRing A] (m k : ℕ) :
    Mat A m × Mat A k →* Mat A (m*k) where
  toFun p := (p.1 ⊗ₖ p.2).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  map_one' := by
    rw [Prod.fst_one, Prod.snd_one, one_kronecker_one, submatrix_one_equiv]
  map_mul' := by
    intro p q
    rw [Prod.fst_mul, Prod.snd_mul, mul_kronecker_mul, submatrix_mul_equiv]

def kronGL (A : Type) [CommRing A] (m k : ℕ) :
    SquareGL A m × SquareGL A k →* SquareGL A (m*k) :=
  ((kron A m k).comp ((Units.coeHom _).prodMap (Units.coeHom _))).toHomUnits

def prod (ρ : PolyRep n m) (σ : PolyRep n k) : PolyRep n (m*k) where
  run := (kron _ m k).comp (ρ.run.prod σ.run)
  natural := by
    intros
    ext i j
    simp [ρ.natural, σ.natural, kron, kroneckerMap_apply]
  transpose := by
    intro
    rw [MonoidHom.comp_apply, MonoidHom.prod_apply, ρ.transpose, σ.transpose]
    rfl

theorem trace_sub {A I J : Type} [AddCommMonoid A] [Fintype I] [Fintype J]
    (g : Matrix J J A) (e : I ≃ J) :
    (g.submatrix e e).trace = g.trace := e.sum_comp g.diag

theorem char_prod (ρ : PolyRep n m) (σ : PolyRep n k) :
    (ρ.prod σ).char = ρ.char * σ.char := by
  funext g
  simp [prod, char, kron, trace_sub, trace_kronecker]

theorem gl_prod (ρ : PolyRep n m) (σ : PolyRep n k)
    {A : Type} [CommRing A] (g : SquareGL A n) :
    (ρ.prod σ).gl A g = kronGL A m k (ρ.gl A g, σ.gl A g) :=
  Units.ext rfl

def tensor (n : ℕ) := (std n).prod (std n)

theorem char_tensor (g) : (tensor n).char g = g.trace * g.trace :=
  congrFun (char_prod _ _) g

theorem tensor_entry {A : Type} [CommRing A] (g : Mat A n) (i j : Fin n × Fin n) :
    (tensor n).run g (finProdFinEquiv i) (finProdFinEquiv j) =
      g i.1 j.1 * g i.2 j.2 := by
  simp [tensor, prod, std, kron, kroneckerMap_apply]

end PolyRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

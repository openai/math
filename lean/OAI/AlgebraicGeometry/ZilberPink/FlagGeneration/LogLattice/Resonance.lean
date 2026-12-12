module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Regular
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Spectra

/-!
# Common eigenvalue via Sylvester equation
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

lemma resonance {A : Type} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {a b x : A} {c : ℂ} (ne : x ≠ 0) (e : a * x = c • x + x * b) :
    ∃ r ∈ spectrum ℂ a, ∃ s ∈ spectrum ℂ b, r - s = c := by
  let M := LinearMap.eqLocus (LinearMap.mulLeft ℂ a)
    (c • LinearMap.id + LinearMap.mulRight ℂ b)
  have mem (z) : z ∈ M ↔ a*z = c • z + z*b := .rfl
  let L : Module.End ℂ M := (LinearMap.mulLeft ℂ a).restrict (by
    intro z hz
    apply (mem _).mpr
    change a * (a*z) = _
    conv_lhs => rw [(mem _).mp hz, mul_add,mul_smul_comm,← mul_assoc]
    rfl)
  have : Nontrivial M := ⟨⟨⟨x,e⟩,0,fun h => ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨r,hr⟩ := L.exists_eigenvalue
  obtain ⟨y,hy⟩ := hr.exists_hasEigenvector
  have ny : y.val ≠ 0 := fun h => hy.2 (Subtype.ext h)
  have eq : a * y.val = r • y.val := congrArg Subtype.val hy.apply_eq_smul
  refine ⟨r,spectrum.mem_iff.mpr (fun u => ny (u.mul_right_inj.mp ?_)),
    r-c,spectrum.mem_iff.mpr (fun u => ny (u.mul_left_inj.mp ?_)),by abel⟩
  · rw [sub_mul,mul_zero,eq,Algebra.smul_def,sub_self]
  · rw [mul_sub, ← (Algebra.commutes _ _), ← Algebra.smul_def, sub_smul,
      ← eq,(mem _).mp y.prop,add_sub_cancel_left,sub_self,zero_mul]

variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n]
  {g h : A[X]} {M : Matrix n n A[X]} {P : A[X] →+* ℂ}

lemma Spect.zero (s : Spect g h M) (pg : P g = 0) (ne : P h ≠ 0) {x}
    (hx : x ∈ spectrum ℂ (M.map P)) : x = 0 := by
  obtain ⟨k,e⟩ := s.other P pg ne
  have z := root (f := X ^ k) (by rw [map_pow,aeval_X]; exact e) hx
  rw [map_pow,aeval_X] at z
  exact eq_zero_of_pow_eq_zero z

lemma Spect.bound (s : Spect g h M) (pg : P g = 0) {x}
    (hx : x ∈ spectrum ℂ (M.map P)) : 0 ≤ x.re ∧ x.re < 1 := by
  by_cases ne : P h = 0
  · obtain ⟨-,u,v⟩ := s.clean P pg ne x hx; exact ⟨u.le,v⟩
  · rw [s.zero pg ne hx]; simp

lemma Spect.rigid (s : Spect g h M) (pg : P g = 0)
    {Z : Matrix n n ℂ} {k : ℕ} (hk : k ≠ 0)
    (e : M.map P * Z = (k : ℂ) • Z + Z * M.map P) : Z = 0 := by
  by_contra ne
  obtain ⟨x,hx,y,hy,d⟩ := resonance ne e
  have := congrArg Complex.re d
  simp only [Complex.sub_re,Complex.natCast_re] at this
  have one : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  linarith [(s.bound pg hx).2,(s.bound pg hy).1]

lemma resonance_sum {A : Type} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {a b x : A} {c : ℂ} (ne : x ≠ 0) (e : a * x + x * b = c • x) :
    ∃ r ∈ spectrum ℂ a, ∃ s ∈ spectrum ℂ b, r + s = c := by
  obtain ⟨r,hr,u,hu,d⟩ := resonance ne (show a * x = c • x + x * (-b) by
    rw [← e,mul_neg]; abel)
  rw [← spectrum.neg_eq] at hu
  exact ⟨r,hr,-u,hu,d⟩

lemma spectrum_trans {Z : Matrix n n ℂ} {x} (h : x ∈ spectrum ℂ Zᵀ) :
    x ∈ spectrum ℂ Z := by
  rw [spectrum.mem_iff] at *
  refine fun u => h ?_
  simpa only [Algebra.algebraMap_eq_smul_one, transpose_sub, transpose_smul, transpose_one] using (isUnit_transpose _).mpr u

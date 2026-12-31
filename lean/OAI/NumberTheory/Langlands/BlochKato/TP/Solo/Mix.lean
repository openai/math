module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Setup
public import OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare.Realify

/-!
# Setup from a repeated compact action

Real coordinates for packed coefficients. The coordinate basis on ℂⁿ
needn't split the individual slots. Insert and test via the chosen
coordinates, obtaining rectangular matrices. Here we make both halves
of this identification explicit—including real and imaginary entries
for an individual slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Capstone Fanfare Filter TimeGroup _root_.Matrix Module

variable {D : Type} [DecidableEq D]

omit [DecidableEq D] in
theorem entries (M : Matrix D D ℂ) (i j : D) :
    let A := Pack.mat reIm (fun _ => M)
    A (i, 0) (j, 0) = (M i j).re ∧ A (i, 0) (j, 1) = -(M i j).im ∧
    A (i, 1) (j, 0) = (M i j).im ∧ A (i, 1) (j, 1) = (M i j).re := by
  simp [Pack.mat_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, reIm]

variable [Fintype D] {n : ℕ} {J : Type} [DecidableEq J] [Fintype J]
  (a : Basis J ℝ (Fin n → ℂ))

private lemma full :
    (∑ i, ins (D := D) a i * test a i) = 1 := by
  refine ext_of_mulVec_single fun j => ?_
  obtain ⟨v,h⟩ := (Pack.vec a).surjective (Pi.single j 1)
  rw [← h, sum_mulVec]
  simp [← mulVec_mulVec, ins, test, LinearMap.toMatrix'_mulVec]
  rw [← map_sum]
  congr 1
  funext i
  simp [Pi.single_apply]

private lemma test_mat (i : Fin n) (A : Fin n → Matrix D D ℂ) :
    Pack.mat reIm (fun _ => A i) * test a i = test a i * Pack.mat a A := by
  refine ext_of_mulVec_single fun j => ?_
  obtain ⟨v,h⟩ := (Pack.vec a).surjective (Pi.single j 1)
  rw [← h, ← mulVec_mulVec, ← mulVec_mulVec, Pack.mulVec]
  simpa [test, LinearMap.toMatrix'_mulVec] using!
    (Pack.mulVec reIm (fun _ => A i) (fun _ => v i))

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {V : FRep (QpBar p) (AbsGal ℚ)}
    {U : K → Matrix D D ℂ} {R : Rotor K p (D × J)}

theorem mix [NeZero n]
    (dim : Fintype.card D = V.dim)
    (width : Fintype.card J = 2 * n)
    (lit : Lit U)
    (trace : ∀ᶠ q : Nat.Primes in cofinite,
      let v := FinPlace.ratEquiv.symm q
      ∀ y : PlacePt K, y.rational = v.toPlace →
        ∀ z ∈ y.D, ∀ j : ℕ, scale z = (q.val : ℝ) ^ j →
          (Real.sqrt (scale z) : ℂ) * (U z.2).trace = ι (V.char (v.aFrob ^ j)))
    (hx : ∀ g, R.U g = Pack.mat a (fun _ => U g))
    (hs : R.Sound)
    (hr : R.rate = 1/2)
    (model : Model V (pRep ⟨⟨R.P, hs.P_one⟩, hs.P_mul⟩) (2 * n)) :
    Setup ι V U (realify p U).U R.U R.P (ins a) (test a) where
  dim := dim
  positive := Nat.pos_of_ne_zero (NeZero.ne _)
  width := width
  lit := lit
  trace := trace
  realify g i j := by rw [realify_U]; exact entries _ _ _
  Y_continuous := (sound p lit).U_continuous
  Y_one := (sound p lit).U_one
  Y_mul := (sound p lit).U_mul
  PX_continuous := hs.U_continuous
  PX_one := hs.U_one
  PX_mul := hs.U_mul
  split := split a
  full := full a
  ins_eq i g := weave (U := fun _ => U) i hx hs hr (1, g)
  test_eq i g := by rw [realify_U, hx]; exact test_mat a i (fun _ => U g)
  P_continuous := hs.P_continuous
  P_one := hs.P_one
  P_mul := hs.P_mul
  model := model

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo

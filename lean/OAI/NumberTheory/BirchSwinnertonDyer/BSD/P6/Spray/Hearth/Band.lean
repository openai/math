module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Crystal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Torus
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Vertical coordinates

Determinant and the model top cube. Also vertical division-loop lifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function Matrix

namespace BSD.P6.Spray

open Esis Polar Edge

namespace Hearth

/-- Indexing the vertical coordinates, grouped by the two elliptic axes. -/
def slots (t : ℕ) : Fin 2 × Fin t ≃ Fin (t+t) := by
  exact finProdFinEquiv.trans (finCongr (two_mul t))

variable {t : ℕ}

lemma slots_zero (i : Fin t) : slots t (0,i) = Fin.castAdd t i := by
  ext
  simp [slots]

lemma slots_one (i : Fin t) : slots t (1,i) = Fin.natAdd t i := by
  ext
  simp [slots, Nat.add_comm]

lemma slots_append {α : Type*} (x y : Fin t → α) (e : Fin 2) (i : Fin t) :
    Fin.append x y (slots t (e,i)) = ![x,y] e i := by
  fin_cases e
  · erw [slots_zero,Fin.append_left]
    rfl
  · erw [slots_one,Fin.append_right]
    rfl

/-- Integer vector along the given axis. -/
def peg (a : Fin (t+t)) (i : Fin t) : Row ℤ :=
  fun j => if slots t (j,i) = a then 1 else 0

lemma peg_slots (f : Fin 2) (i j : Fin t) :
    peg (slots t (f,j)) i = if i = j then Pi.single f 1 else 0 := by
  ext x
  simp [peg]
  split_ifs <;> simp_all

/-- Block determinant. Assume entries of A are periods of
the brackets, packed P first then Q. -/
lemma band_det {R : Type} [CommRing R] (p q : Row R)
    (A : Matrix (Fin (t+t)) (Fin (t+t)) R)
    (hp : ∀ i a, A (Fin.castAdd t i) a = box p (rowCast R (peg a i)))
    (hq : ∀ i a, A (Fin.natAdd t i) a = box q (rowCast R (peg a i))) :
    A.det = box p q ^ t := by
  let B : Mat R := of fun e f => box (![p,q] e) (rowCast R (Pi.single f 1))
  have hB : B.det = box p q := by
    simp [B,det_fin_two,box,Pi.single_apply]
    ring
  have h e i a : A (slots t (e,i)) a = box (![p,q] e) (rowCast R (peg a i)) := by
    fin_cases e
    · exact (congrArg (fun j => A j a) (slots_zero i)).trans (hp i a)
    · exact (congrArg (fun j => A j a) (slots_one i)).trans (hq i a)
  have hA : reindex (slots t).symm (slots t).symm A =
      kroneckerMap (fun x y => x*y) B (1 : Matrix (Fin t) (Fin t) R) := by
    apply Matrix.ext
    rintro ⟨e,i⟩ ⟨f,j⟩
    rw [kronecker_apply]
    change A (slots t (e,i)) (slots t (f,j)) = _
    rw [h,peg_slots,Matrix.one_apply]
    split_ifs
    · rw [mul_one]; rfl
    · simp
  rw [← Matrix.det_reindex_self (slots t).symm A, hA, Matrix.det_kronecker, hB]
  simp

/-- Universal cover coordinates for a loop of prescribed integer increment.
Starting point arbitrary, and loop itself any continuous choice. -/
theorem orbit_div (N : ℕ) [NeZero N] (f : unitInterval → Fin t → Row ℝ)
    (hf : Continuous f) (a : Fin t → Row ℤ)
    (h : ∀ i, f 1 i = f 0 i + rowCast ℝ (a i)) :
    ∃ g : unitInterval → Fin t → Tor,
      Continuous g ∧
      (∀ s, N • g s = fun i => proj (f s i)) ∧
      ∀ i, g 1 i - g 0 i = mark N (tile N (a i)) := by
  refine ⟨fun s i => proj ((N:ℝ)⁻¹ • f s i), ?_, ?_, ?_⟩
  · fun_prop
  · intro s
    funext i
    rw [Pi.smul_apply, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast NeZero.ne N), one_smul]
  · intro i
    dsimp only
    rw [mark_cast, h, smul_add, map_add, add_sub_cancel_left]
    congr 1
    ext
    simp [div_eq_inv_mul]

/-- Hence division surjective. -/
theorem jars_div (N : ℕ) [NeZero N] (x : Fin t → Tor) : ∃ y, N • y = x := by
  choose u hu using fun i => proj_surjective (x i)
  obtain ⟨g,_,h,_⟩ := orbit_div N (fun _ => u) continuous_const 0 (by simp)
  exact ⟨g 0, (h 0).trans (funext hu)⟩

def jarBox (t : ℕ) (x : Fin (t+t) → unitInterval) (i : Fin t) : Tor :=
  proj fun j => x (slots t (j,i))

theorem continuous_jarBox : Continuous (jarBox t) := by
  unfold jarBox
  fun_prop

lemma jarBox_periodic (a : Fin (t+t)) {x y : Fin (t+t) → unitInterval}
    (hx : x a = 1) (hy : y a = 0) (he : ∀ b, b ≠ a → x b = y b) :
    jarBox t x = jarBox t y := by
  funext i j
  rw [jarBox,proj_apply,jarBox,proj_apply]
  by_cases h : slots t (j,i) = a
  · simp [h,hx,hy]
  · rw [he _ h]

lemma jarBox_edge (a : Fin (t+t)) (x : unitInterval → Fin (t+t) → unitInterval)
    (c : Continuous x) (ha : ∀ s, x s a = s) (he : ∀ b, b ≠ a → x 1 b = x 0 b) :
    ∃ f : unitInterval → Fin t → Row ℝ, Continuous f ∧
      (∀ s i, jarBox t (x s) i = proj (f s i)) ∧
      ∀ i, f 1 i = f 0 i + rowCast ℝ (peg a i) := by
  refine ⟨fun s i j => x s (slots t (j,i)), by fun_prop, fun _ _ => rfl, ?_⟩
  intro i; ext j
  by_cases h : slots t (j,i) = a
  · simp [h,ha,peg]
  · simp [peg,h,he _ h]
end Hearth

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer

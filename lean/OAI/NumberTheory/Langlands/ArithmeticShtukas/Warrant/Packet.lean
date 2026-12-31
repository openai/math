module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant.Through
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist
import OAI.NumberTheory.Langlands.StepRegular

/-!
# Split-compatible paths of chips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant

open Pulse LatticeModifications Fr Digit FieldSetup

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P : PlaceTower} {E : GField} {p : Nat.Primes} {v : AbovePrime E p}
  (l : P.Lens E v)

structure Packet (ι : Type) [Fintype ι] [DecidableEq ι] (E : GField) where
  C : ℝ → GL ι E
  power : ℝ → ι → ℕ

namespace Packet

variable (B : Packet ι E) (lo hi : ℝ)

open Classical in
def frame (u : ℝ) : Fr p.val ι :=
  if u ∈ Set.Ioc lo hi then chip l (B.C u) (B.power u) else 1

def path (u : ℝ) : Fr p.val ι :=
  let n := after p.val lo u
  Coil.twist p n (frame l B lo hi (u + n * logP p.val))

private lemma step_frame (c : StepOn B.C (Set.Ioc lo hi))
    (pw : StepOn B.power (Set.Ioc lo hi)) : Step (frame l B lo hi) := by
  classical
  have st := c.map₂ pw (chip l)
  exact (Step.mem_Ioc lo hi).piecewise (st.mono Set.inter_subset_right) (.const 1)

private lemma step_shift {α : Type*} {f : ℝ → α} (h : Step f) (n : ℝ → ℤ) (a : ℝ)
    (S : Set ℝ) (t : StepOn n S) : StepOn (fun u => f (u + n u * a)) S := by
  have := t.finite_image.fintype
  have shift : StepOn (fun u => fun j : n '' S => f (u + (j.val : ℝ) * a)) S :=
    .pi fun _ => h.comp_add_const _ (fun _ _ => trivial)
  refine (t.pair shift).of_fiber ?_
  intro x hx y _ eq
  obtain ⟨e,r⟩ := Prod.mk.inj eq
  rw [← e]
  exact congrFun r ⟨_,x,hx,rfl⟩

lemma twist_le (n : ℤ) (x y : Fr p.val ι) (le : ∀ d, SubAt d x y) (d : ℝ) :
    SubAt d (Coil.twist p n x) (Coil.twist p n y) := by
  have h : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [← mul_div_cancel₀ d (zpow_ne_zero n h), Coil.twist_subAt]
  exact le _

lemma inside (c : StepOn B.C (Set.Ioc lo hi)) (pw : StepOn B.power (Set.Ioc lo hi))
    (s : ∀ u ∈ Set.Ioc lo hi, Sound v.val (B.C u))
    {g : GL ι ℚ_[p.val]} (lat : Period.lat g = Period.lat 1) :
    Fr.Inside g (path l B lo hi) := by
  constructor
  · exact (step_after _ _).map₂
      (step_shift (step_frame l B lo hi c pw) _ _ _ (step_after _ _)) (fun n => Coil.twist p n)
  · intro t u _
    refine SubAt.trans ?_ (subAt_rat lat.ge)
    dsimp [path]
    rw [map_one, ← map_one (Coil.twist p (after p.val lo u) (ι := ι))]
    refine twist_le _ _ _ (fun d => ?_) _
    unfold frame
    split
    · next h => exact chip_le l (s _ h) _ d
    · exact .refl 1

lemma path_le (A : Packet ι E) (h : ∀ u ∈ Set.Ioc lo hi, ∀ d,
    SubAt d (chip l (B.C u) (B.power u)) (chip l (A.C u) (A.power u))) (u d : ℝ) :
    SubAt d (path l B lo hi u) (path l A lo hi u) := by
  refine twist_le _ _ _ (fun d => ?_) d
  unfold frame
  split
  · next e => exact h _ e d
  · exact .refl 1

def sum (Y : Packet κ E) : Packet (ι ⊕ κ) E where
  C u := blockGL (B.C u) (Y.C u)
  power u := Sum.elim (B.power u) (Y.power u)

private lemma map_block {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : GL ι R) (y : GL κ R) :
    Matrix.GeneralLinearGroup.map f (blockGL x y) =
      blockGL (Matrix.GeneralLinearGroup.map f x) (Matrix.GeneralLinearGroup.map f y) := by
  apply Units.ext
  ext (i|i) (j|j)
  · rfl
  · exact map_zero f
  · exact map_zero f
  · rfl

private lemma block_mul {R : Type} [CommRing R] (x x' : GL ι R) (y y' : GL κ R) :
    blockGL x y * blockGL x' y' = blockGL (x*x') (y*y') := by
  exact Units.ext (by simp [blockGL, Matrix.fromBlocks_multiply])

private lemma block_inv {R : Type} [CommRing R] (x : GL ι R) (y : GL κ R) :
    (blockGL x y)⁻¹ = blockGL x⁻¹ y⁻¹ := Units.ext rfl

private lemma rise_sum (a : ι → ℕ) (b : κ → ℕ) :
    rise p (Sum.elim a b) = blockGL (rise p a) (rise p b) := by
  apply Units.ext
  ext (i|i) (j|j) <;> simp [rise,blockGL,val_gdiag, Matrix.diagonal_apply]

lemma path_sum (Y : Packet κ E) (u : ℝ) :
    path l (B.sum Y) lo hi u = blockGL (path l B lo hi u) (path l Y lo hi u) := by
  have fr (u) : frame l (B.sum Y) lo hi u =
      blockGL (frame l B lo hi u) (frame l Y lo hi u) := by
    unfold frame
    split
    · simp only [sum, chip, rise_sum, flash, MonoidHom.comp_apply, loc, map_block,
        block_inv, block_mul]
    · exact Units.ext (by simp [blockGL])
  simp only [path, fr, Coil.twist, map_block]

end Packet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant

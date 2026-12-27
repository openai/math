module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Basic

/-!
Flag cycle at a cusp.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis

namespace SmoothPage
variable {D : ℕ}

/-- Upper shear. -/
def up (k : ℤ) : Mob :=
  ⟨!![1,k;0,1], by simp [det_fin_two]⟩

lemma inv_up (k) : (up k)⁻¹ = up (-k) := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up, Matrix.mul_apply, Fin.sum_univ_two]

lemma mz_up (k) (z) : mz (up k) z = z + k := by
  simp [mz,md,up]

lemma tag_up (M : Label D) : tag (up D) M = M := by
  have e : red D (up D) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up]
  simp [tag,e]

end SmoothPage

namespace Book

open SmoothPage

variable {D t : ℕ}

def flagChart (D : ℕ) (x : Fin (t+1) → ℝ) : Plane t :=
  (Complex.I + (D:ℂ) * x 0, 0, fun i => x i.succ)

lemma flagChart_high (D : ℕ) (x : Fin (t+1) → ℝ) :
    0 < (flagChart D x).1.im := by simp [flagChart]

def flagDir (D t : ℕ) : (Fin (t+1) → ℝ) →ₗ[ℝ] Plane t where
  toFun x := ((D:ℂ) * x 0, 0, fun i => x i.succ)
  map_add' x y := by simp [mul_add]; rfl
  map_smul' r x := by simp; ring_nf; exact ⟨trivial,rfl⟩

lemma flagChart_add (D) (x y : Fin (t+1) → ℝ) :
    flagChart D (x+y) = flagChart D x + flagDir D t y := by
  simp [flagChart, flagDir, mul_add, add_assoc]; rfl

lemma flagDir_zero (D t) :
    flagDir D t (Pi.single 0 1) = ((D:ℂ),0,0) := by
  ext <;> simp [flagDir]

lemma flagDir_succ (D) (i : Fin t) :
    flagDir D t (Pi.single i.succ 1) = (0,0,Pi.single i 1) := by
  ext <;> simp [flagDir, Pi.single_apply]

lemma flagChart_aff (D t) :
    flagChart D = fun y => flagChart D (0 : Fin (t+1) → ℝ) +
      (flagDir D t).toContinuousLinearMap y :=
    funext fun y => by simpa using flagChart_add D 0 y

lemma flagChart_smooth (D t) :
    (Room _).Smooth (flat t) (flagChart D) :=
  Stage.smooth_room_iff.mpr (by rw [flagChart_aff]; fun_prop)

lemma flagChart_D (D) (x : Fin (t+1) → ℝ) :
    (Room _).D (flat t) (flagChart D) x = flagDir D t := by
  rw [flagChart_aff, Stage.D_room, ((flagDir D t).toContinuousLinearMap.hasFDerivAt.const_add _).fderiv]
  rfl

lemma flagChart_step (D) (x : Fin (t+1) → ℝ) :
    flagChart D (x + Pi.single 0 1) = move (up D) (flagChart D x) := by
  rw [flagChart_add, flagDir_zero]
  ext <;> simp [move, mz_up, flagChart, act_fst, act_snd, inv_up]
  all_goals simp [up]

lemma flagChart_lateral (D) (x : Fin (t+1) → ℝ) (i : Fin t) :
    flagChart D (x + Pi.single i.succ 1) = addL (0,Pi.single i 1) (flagChart D x) := by
  rw [flagChart_add, flagDir_succ, addLTranslate]
  congr 2
  ext <;> simp [latt_fst, latt_snd, Pi.single_apply]

variable {X : Type} [TopologicalSpace X] {B : Scene X} (b : Book D t B)

def flag (M : Label D) (x : Fin (t+1) → ℝ) : X :=
  b.ch M (flagChart D x)

lemma smooth_flag (M) : (Room _).Smooth B.toStage (b.flag M) :=
  fun x => (flagChart_smooth D t x).trans (b.smoothAt M (flagChart_high D x))

lemma periodic_flag (M) (i : Fin (t+1)) :
    Function.Periodic (b.flag M) (Pi.single i 1) := by
  intro x
  unfold flag
  cases i using Fin.cases with
  | zero =>
    rw [flagChart_step]
    simpa [tag_up] using b.switch (up D) M _ (flagChart_high D x)
  | succ i =>
    rw [flagChart_lateral]
    exact b.periodic M _ _ (flagChart_high D x)

end Book
end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer

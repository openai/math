module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Shell
public import OAI.NumberTheory.Langlands.Price.MapBounded
import OAI.NumberTheory.Langlands.MassBasic

/-! # Preserving decay -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac


open Topology
variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D}

lemma Fades.upper {X : ℕ → C} (h : Fades P X) (q : ℝ) :
    Fades P fun n => P.upper q (X n) :=
  fun p => squeeze_zero (fun _ => P.r_nonneg ..)
    (fun n => (le_add_of_nonneg_right (P.r_nonneg ..)).trans
      (P.r_split p (P.cut q (X n))).symm.le) (h p)

lemma wash_of_mapBounded (e : TriCat.Exact F) (b : P.MapBounded Q F) :
    Wash P Q F := by
  obtain ⟨d,s⟩ := b.phase
  obtain ⟨k,c⟩ := b.mass
  intro errors h p
  let Ok (X : ℕ → C) := Tendsto (fun n => Q.r p (F.obj (X n))) atTop (𝓝 0)
  have van (X : ℕ → C) (z : ∀ n, Q.r p (F.obj (X n)) = 0) : Ok X := by
    unfold Ok
    simp only [z]
    exact tendsto_const_nhds
  have cut (X : ℕ → C) (q : ℝ) (a : Ok fun n => P.upper q (X n))
      (b : Ok fun n => P.lower q (X n)) : Ok X :=
    squeeze_zero (fun _ => Q.r_nonneg ..)
      (fun n => Q.r_triangle p ((P.cut q (X n)).ext.map e))
      (by simpa using Tendsto.add a b)
  have main (N : ℕ) (X : ℕ → C) (h : Fades P X) (q : ℝ)
      (hi : ∀ n, P.Ge q (X n)) (l : p+1+d ≤ q + N/2) : Ok X := by
    induction N generalizing X q with
    | zero =>
      simp only [Nat.cast_zero] at l
      exact van X fun n => Q.r_ge ((s.ge (hi n)).weaken (by linarith))
    | succ N ih =>
      push_cast at l
      refine cut X (q + 1/2) (ih _ (h.upper _) _ (fun n =>
        P.high_ge (P.upper_high _ _)) (by linarith)) ?_
      let L n := P.lower (q + 1/2) (X n)
      let a := q - 1/16
      have bd n : Q.r p (F.obj (L n)) ≤ |k| * (16 * P.r a (X n)) := by
        have t := P.cut (q + 1/2) (X n)
        have band : P.Icc (a+1/16) (a+1-1/16) (L n) :=
          ⟨P.ge_right t.ext ((hi n).weaken (by unfold a; linarith))
            (P.high_ge t.high) (by unfold a; linarith),
            P.low_mono t.low (by unfold a; linarith)⟩
        have m : P.mass (L n) ≤ 16 * P.r a (X n) :=
          (P.mass_le_r16 band).trans (by
            rw [P.r_split _ t]; gcongr
            exact le_add_of_nonneg_left (P.r_nonneg ..))
        exact (Q.r_le_mass_any ..).trans ((c _).trans
          (mul_le_mul (le_abs_self _) m (P.mass_nonneg _) (abs_nonneg _)))
      exact squeeze_zero (fun _ => Q.r_nonneg ..) bd
        (by simpa using ((h a).const_mul 16).const_mul |k|)
  obtain ⟨N,l⟩ := exists_nat_gt (2+4*d)
  exact cut errors (p-d)
    (main N _ (h.upper _) _ (fun _ => P.high_ge (P.upper_high ..)) (by linarith))
    (van _ fun _ => Q.r_low (Q.low_mono (s.low (P.lower_low ..)) (by linarith)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

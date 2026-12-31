module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.WickMate

/-!
# Heat budget
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MPoly ID _root_.NumberField Filter
open scoped Finset

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a : μ → ℝ}

variable {F : GField} {N : ℕ}

open Classical in
structure Stock (v : InfinitePlace F) (s δ r : ℝ) (N : ℕ) (η : ℝ) (D : F) : Prop where
  pos : 0 < δ
  nonneg : 0 ≤ s
  fine : η * (2*N+6) ≤ (1/2)*(δ/8)
  ne : D ≠ 0
  integral : IsIntegral ℤ D
  large (w : InfinitePlace F) : 100 ≤ Real.log (w D)
  holds (w : InfinitePlace F) :
    δ/8 + (r+1/2) * (η * Real.log (w D)) + η * (2*N+4)
      ≤ (if w = v then s else 0) + δ

variable {v : InfinitePlace F} {s δ r : ℝ}

open scoped Topology

theorem stock (hs : 0 ≤ s) (hd : 0 < δ) (hr : r * (2*s+δ) < δ/4)
    {η : ℕ → ℝ} (thin : Tendsto η atTop (𝓝 0))
    {D} (jets : Jets v (2*s+δ) η D) :
    ∀ᶠ n in atTop, Stock v s δ r N (η n) (D n) := by
  classical
  have arch (w : InfinitePlace F) :
      ∀ᶠ n in atTop, δ/8 + (r+1/2) * (η n * Real.log (w (D n))) + η n * (2*N+4)
        ≤ (if w = v then s else 0) + δ := by
    have t : Tendsto (fun n => η n * Real.log (w (D n))) atTop
        (𝓝 (if w = v then 2*s+δ else 0)) := by
      split
      · subst w; exact jets.centre
      exact jets.sides _ ‹_›
    exact (((t.const_mul _).const_add _).add (thin.mul_const _)).eventually
      (ge_mem_nhds (by split <;> linarith))
  have f : ∀ᶠ n in atTop, η n * (2*N+6) ≤ (1/2)*(δ/8) :=
    (thin.mul_const _).eventually (ge_mem_nhds (by linarith))
  filter_upwards [f,jets.good,jets.large,eventually_all.mpr arch] with n f g l h using
    ⟨hd,hs,f,g.1,g.2,l,h⟩

namespace Stock

variable {P : Plank a} {D : F} (H : Stock v s δ r N P.η D)
include H

theorem sky_pos : 0 < sky (δ/8) := by
  have d : 0 < δ/8 := by linarith [H.pos]
  refine lt_of_le_not_ge (fun x => mul_nonneg d.le (H_nonneg x)) (fun h => ?_)
  have := Pin.width_mono h
  rw [sky_width,map_zero] at this
  exact d.not_ge this

theorem shield : sky (δ/8) ≤ markHot v s δ := fun x =>
  le_add_of_nonneg_of_le (mul_nonneg H.nonneg (Pin.stud_nonneg _ _ x))
    (mul_le_mul_of_nonneg_right (by linarith [H.pos]) (H_nonneg x))

theorem cover : P.Guard N (sky (δ/8)) := fun x =>
  (mul_le_mul_of_nonneg_right H.fine (H_nonneg x)).trans_eq (mul_assoc ..)

theorem oil (i : Fin N) : P.Oil i (mate D i) (sky (δ/8)) (markHot v s δ) r := by
  intro x
  rw [mate_price]
  cases hx : x.place F with
  | infinite w =>
    have hx' : Pin.H x = 1 := by
      rw [H_eq,← x.rational_place F,hx,Place.restrict_infinite,ite_eq_left]
      exact congrArg Place.infinite (Subsingleton.elim ..)
    refine ⟨Real.log (w D),le_trans (by norm_num) (H.large w),Real.le_exp_log _,?_⟩
    rw [markHot,Voice.add_apply,Voice.smul_apply,Pin.stud_apply,hx,Place.infinite.injEq]
    simpa [sky,hx',mul_ite] using H.holds w
  | finite z =>
    refine ⟨0,le_rfl,?_,?_⟩
    · rw [Real.exp_zero]
      exact FinPlace.abv_int_le_one z ⟨D,H.integral⟩
    · have f : δ/8 + P.η * (2*N+4) ≤ δ := by linarith [P.thin,H.pos,H.fine]
      rw [mul_zero,mul_zero,add_zero]
      exact le_add_of_nonneg_of_le (mul_nonneg H.nonneg (Pin.stud_nonneg _ _ x))
        ((add_mul ..).ge.trans (mul_le_mul_of_nonneg_right f (H_nonneg x)))

end Stock

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

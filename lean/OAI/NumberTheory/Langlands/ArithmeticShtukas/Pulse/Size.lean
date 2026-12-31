module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Watch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Parts

/-!
# Size estimates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications

variable {ι κ E : Type} [Fintype ι] [DecidableEq ι]
  {Λ : Period ι} {A : Lab finiteKit}
  [Field E] [NumberField E]

namespace Lines

variable (L : Lines ι E)

lemma avg_add (f g : ι → ℝ) (i : ι) : L.avg (fun j => f j + g j) i = L.avg f i + L.avg g i := by
  rw [avg, Finset.sum_add_distrib, add_div]
  rfl

lemma avg_const (c : ℝ) (i : ι) : L.avg (fun _ => c) i = c := by
  simp [avg, mul_div_cancel_left₀, Fintype.card_ne_zero]

lemma avg_mono {f g : ι → ℝ} (h : f ≤ g) : L.avg f ≤ L.avg g :=
  fun _ => div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (by positivity)

lemma avg_perm (σ : Gal(E/ℚ)) (f : ι → ℝ) (i : ι) :
    L.avg f (L.perm σ i) = L.avg f i := by
  apply congrArg (· / (Fintype.card Gal(E/ℚ) : ℝ))
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => by simp

end Lines

namespace Scene

variable [Fintype κ] {s : Scene ι E κ} {z : Watch s.Λ A} {D D' M : ℝ}

lemma Size.mono (h : s.Size z D) (le : D ≤ D') : s.Size z D' := by
  obtain ⟨d,B,hb,h⟩ := h
  exact ⟨d.trans le,B,hb,fun _ => (h _).trans (by gcongr)⟩

lemma Size.translate (h : s.Size z D) (x : κ → ℝ) :
    (s.translate x).Size z D := by simpa [Scene.translate, Size, change] using h

lemma Fit.size [IsGalois ℚ E] (h : s.Fit M) {t : ℝ} (ht : 0 ≤ t)
    (hz : z.Bound (Real.exp t)) : s.Size z (M + t) := by
  obtain ⟨e,B,he,hB⟩ := h.arch
  refine ⟨by linarith [h.one_le],fun i => B i + t,⟨e,fun a i => ?_⟩,fun i => ?_⟩
  · rw [Real.exp_add]
    exact (he _ _).trans (mul_le_mul_of_nonneg_left (hz a) (Real.exp_pos _).le)
  · rw [Lines.avg_add, Lines.avg_const]
    linarith [hB i]

lemma size (s : Scene ι E κ) (z : Watch s.Λ A) : ∃ D, s.Size z D := by
  let e := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨C,hC⟩ := (Set.finite_range (fun a : A × ι => ‖e (s.L.coord (z.read a.1) a.2)‖)).bddAbove
  refine ⟨max 1 C, le_max_left .., fun _ => C, ⟨e,fun a i => ?_⟩,fun i => ?_⟩
  · exact (hC ⟨(a,i),rfl⟩).trans (Real.add_one_le_exp C |>.trans' (by linarith))
  · rw [Lines.avg_const]
    refine (le_max_right ..).trans (le_add_of_nonneg_right ?_)
    rw [← s.L.avg_const 0 i]
    exact s.L.avg_mono s.S.mass_nonneg i

end Scene
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

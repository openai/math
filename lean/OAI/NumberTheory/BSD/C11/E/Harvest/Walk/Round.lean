module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Sequence
import OAI.NumberTheory.BSD.C05.Wdot
import OAI.NumberTheory.RankCircuits.Cash

/-! Mean-square rounding, completion of the numeric lemma. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.E.Walk

open Filter Topology
open scoped Matrix

namespace Terminal

/-- Bounded second moment. -/
def Tight (P : ℕ → Pack) (f : Mark → ℝ) : Prop :=
  ∃ b, ∀ n, (P n).av (fun z => f z ^ 2) ≤ b

variable {β a : ℝ} {P : ℕ → Pack} {f g : Mark → ℝ}

lemma Tight.const (x : ℝ) : Tight P (fun _ => x) :=
  ⟨x^2, fun n => ((P n).av_const _).le⟩

lemma Tight.mul (hf : Tight P f) (x : ℝ) : Tight P (fun z => f z * x) := by
  obtain ⟨b,hb⟩ := hf
  refine ⟨b*x^2, fun n => ?_⟩
  simp only [mul_pow, Pack.av_mul']
  exact mul_le_mul_of_nonneg_right (hb n) (sq_nonneg _)

lemma Tight.add (hf : Tight P f) (hg : Tight P g) : Tight P (fun z => f z + g z) := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨c,hc⟩ := hg
  refine ⟨2*(b+c), fun n => ?_⟩
  calc
    _ ≤ (P n).av (fun z => 2*(f z ^ 2 + g z ^ 2)) :=
      (P n).mono fun z _ => by cash only [sq_nonneg (f z - g z)]
    _ ≤ _ := by
      rw [Pack.av_mul, Pack.av_add]
      gcongr
      · exact hb n
      · exact hc n

lemma Tight.sub (hf : Tight P f) (hg : Tight P g) : Tight P (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add (hg.mul (-1))

lemma eval_eq (l : Mat →ₗ[ℝ] ℝ) (t : Mat) :
    l t = ∑ i, coef t i * l (Herm.outer (axis i)) := by
  conv => lhs; rw [← axial t]
  simp only [map_sum, map_smul, smul_eq_mul]

lemma Tight.eval {F : Mark → Mat} (h : ∀ i, Tight P (fun z => coef (F z) i))
    (l : Mat →ₗ[ℝ] ℝ) : Tight P (fun z => l (F z)) := by
  simp only [eval_eq l (F _), Fin.sum_univ_three]
  exact (((h _).mul _).add ((h _).mul _)).add ((h _).mul _)

lemma rTight (l : Mat →ₗ[ℝ] ℝ) : Tight P (fun z => l (nearest z.2)) := by
  refine Tight.eval (F := fun z => nearest z.2)
    (fun i => ⟨1, fun n => (P n).bound fun z _ => ?_⟩) l
  simp only [coef_nearest]
  split <;> norm_num

private lemma cs (Q : Pack) (f g : Mark → ℝ) :
    |Q.av (fun z => f z * g z)| ≤
      √(Q.av fun z => f z ^ 2) * √(Q.av fun z => g z ^ 2) := by
  simpa only [Pack.av, wnorm, wdot, mul_assoc, sq] using
    abs_wdot_le Q.nonneg (fun i => f (Q.z i)) (fun i => g (Q.z i))

variable (h : Terminal β a P)
include h

lemma gTight (l : Mat →ₗ[ℝ] ℝ) : Tight P (fun z => l z.1) := by
  obtain ⟨b,hb⟩ := h.fourth
  have he (i j) : Tight P (fun z => z.1 i j) := by
    refine ⟨b+1, fun n => ?_⟩
    calc
      _ ≤ (P n).av (fun z => z.1 i j ^ 4 + 1) :=
        (P n).mono fun z _ => by cash only [sq_nonneg (z.1 i j ^ 2 - 1)]
      _ ≤ _ := by rw [Pack.av_add, Pack.av_const]; gcongr; exact hb ..
  refine Tight.eval (F := Prod.fst) ?_ l
  intro i
  fin_cases i
  · exact (he 0 0).sub (he 0 1)
  · exact (he 1 1).sub (he 0 1)
  · exact he 0 1

lemma tTight (l : Mat →ₗ[ℝ] ℝ) : Tight P (fun z => l z.2) :=
  Tight.eval (F := Prod.snd) (fun i => ⟨1, fun n =>
    (P n).bound fun z hz => by cash only [h.cube n z hz i]⟩) l

lemma close_prod (hf : Tight P f) (l : Mat →ₗ[ℝ] ℝ) :
    Tendsto (fun n => (P n).av (fun z => f z * (l (nearest z.2) - l z.2)))
      atTop (𝓝 0) := by
  let err (i : Fin 3) (z : Mark) := coef (nearest z.2) i - coef z.2 i
  obtain ⟨b,hb⟩ := hf
  have hterm (i) :
      Tendsto (fun n => (P n).av (fun z => f z * err i z)) atTop (𝓝 0) := by
    have hs : Tendsto (fun n => √b * √(Kit.cost (P n) i)) atTop (𝓝 0) := by
      simpa using (h.close i).sqrt.const_mul (√b)
    refine squeeze_zero_norm (fun n => ?_) hs
    rw [Real.norm_eq_abs]
    exact (cs _ _ _).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hb n)) (Real.sqrt_nonneg _))
  have he (z : Mark) :
      f z * (l (nearest z.2) - l z.2) =
      ∑ i, (f z * err i z) * l (Herm.outer (axis i)) := by
    rw [eval_eq l (nearest z.2), eval_eq l z.2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [← sub_mul, mul_assoc, err]
  simp only [he, Pack.av_sum, Pack.av_mul']
  simpa using tendsto_finsetSum Finset.univ
    (fun i _ => (hterm i).mul_const (l (Herm.outer (axis i))))

set_option backward.isDefEq.respectTransparency false in
lemma success : Success β a P := by
  have swap (l m : Mat →ₗ[ℝ] ℝ) :
      Tendsto (fun n => (P n).av (fun z =>
        l (nearest z.2)*m (nearest z.2) - l z.2*m z.2)) atTop (𝓝 0) := by
    have hlim := (h.close_prod (rTight l) m).add (h.close_prod (h.tTight m) l)
    rw [add_zero] at hlim
    refine hlim.congr fun n => ?_
    rw [← Pack.av_add]
    exact Pack.congr _ fun z _ => by ring
  refine ⟨h.center, h.fourth, h.limit, ?_, ?_, ?_, ?_⟩
  · intro w
    refine (h.close_prod ((rTight (quad w)).sub (h.tTight (quad w))) (quad w)).congr fun n => ?_
    exact Pack.congr _ fun z _ => by rw [← sq, ← neg_sq, neg_sub]; rfl
  · intro i j
    refine (h.close_prod (Tight.const 1) (entry i j)).congr fun n => ?_
    have hz : (P n).av (fun z => entry i j z.2) = 0 :=
      (P n).centered_iff.mp (h.center n) (tSide (entry i j))
    rw [Pack.av_mul, one_mul, Pack.av_sub, hz, sub_zero]
    rfl
  · have hlim := (h.limit .det).add
      ((swap (entry 0 0) (entry 1 1)).sub (swap (entry 0 1) (entry 1 0)))
    rw [sub_zero, add_zero] at hlim
    refine hlim.congr fun n => ?_
    rw [Pack.test, ← Pack.av_sub, ← Pack.av_add]
    refine Pack.congr _ fun z _ => ?_
    simp only [Herm.det_eq, Matrix.det_fin_two, entry, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  · intro x w
    have hlim := (h.limit (.mix x w)).add (h.close_prod (h.gTight (quad x)) (quad w))
    rw [add_zero] at hlim
    refine hlim.congr fun n => ?_
    rw [Pack.test, ← Pack.av_add]
    refine Pack.congr _ fun z _ => ?_
    rw [mul_sub]
    exact add_sub_cancel ..

end Terminal

theorem stopping : Stopping where
  run h := by
    obtain ⟨P,hP,hterm⟩ := h.terminal
    exact ⟨P,hP,hterm.success⟩

end OAI.NumberTheory.BSD.C11.E.Walk

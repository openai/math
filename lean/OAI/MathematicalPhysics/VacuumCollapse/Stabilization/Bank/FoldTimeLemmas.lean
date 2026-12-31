module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.FoldTime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-! # Properties of `foldTime` -/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open Set _root_.Filter
open scoped Topology ContDiff
open Real

theorem sp_shift (P : ℝ) (k : ℤ) (x : V 4) :
    sp (shift P k x) = sp x := by
  funext i
  simp [shift, sp]

section
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

theorem foldTime_apply (P : ℝ) (g : V 4 → E) (x) :
    foldTime P g x = pair P ⌊x 0 / P⌋ x g := rfl

variable {P : ℝ}

theorem foldTime_congr {f g : V 4 → E} (x : V 4)
    (h : ∀ y : V 4, sp y = sp x → f y = g y) :
    foldTime P f x = foldTime P g x := by
  simp only [foldTime_apply, pair, h _ (sp_shift ..)]

theorem foldTime_eq {f : V 4 → E} (h : Function.Periodic f (tx P 0)) : foldTime P f = f := by
  funext x
  have e k : f (shift P k x) = f x := by
    have eq : k • tx P (0 : V 3) = tx (k * P) 0 := by
      funext i; cases i using Fin.cases <;> simp
    rw [shift, ← eq, (h.zsmul k).sub_eq]
  rw [foldTime_apply, pair, e, e, ← add_smul, sub_add_cancel, one_smul]

theorem periodic_foldTime (hp : 0 < P) (f : V 4 → E) :
    Function.Periodic (foldTime P f) (tx P 0) := by
  intro x
  have t : (x + tx P 0 : V 4) 0 / P = x 0 / P + 1 := by simp [add_div, hp.ne']
  have w k : weight P (k+1) (x + tx P 0) = weight P k x := by
    simp only [weight, clock, t, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]
  have s k : shift P (k+1) (x + tx P 0) = shift P k x := by
    funext i
    cases i using Fin.cases <;> simp [shift, add_mul]
  rw [foldTime_apply, foldTime_apply, t, Int.floor_add_one, pair, pair, w, s, s]

theorem event_pair (x : V 4) (P : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ g : V 4 → E, pair P ⌊x 0 / P⌋ y g = foldTime P g y := by
  let k := ⌊x 0 / P⌋
  obtain ⟨l,h⟩ := Int.floor_eq_iff.mp (show ⌊x 0 / P⌋ = k from rfl)
  have c : ContinuousAt (fun z : V 4 => z 0 / P) x :=
    (continuous_apply _).continuousAt.div_const _
  filter_upwards [c.eventually (Ioo_mem_nhds
    (show (k:ℝ) - 1/3 < x 0 / P from (sub_lt_self _ (by norm_num)).trans_le l) h)]
    with y ⟨l',h'⟩ g
  rw [foldTime_apply]
  rcases le_or_gt (k:ℝ) (y 0 / P) with m|m
  · rw [Int.floor_eq_iff.mpr ⟨m,h'⟩]
  · have eq : ⌊y 0 / P⌋ = k-1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    have w : weight P k y = 0 := smoothTransition.zero_of_nonpos (by unfold clock; linarith)
    have w' : weight P (k-1) y = 1 :=
      smoothTransition.one_of_one_le (by unfold clock; push_cast; linarith)
    change pair P k y g = _
    simp [eq, pair, w, w']

end

theorem foldTime_plot {E X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {f : ι → X → V 4 → E} {f₀ : X → V 4 → E}
    {x : X} {y : V 4} {n : ℕ} (P : ℝ)
    (ht : ∀ z : V 4, sp z = sp y → TendsCAt n l
      (fun i w => f i w.1 w.2) (fun w => f₀ w.1 w.2) (x,z)) :
    TendsCAt n l (fun i w => foldTime P (f i w.1) w.2)
      (fun w => foldTime P (f₀ w.1) w.2) (x,y) := by
  let k := ⌊y 0 / P⌋
  have w : ContDiffAt ℝ n (fun z => weight P k z.2) (x,y) :=
    (smoothTransition.contDiffAt (n := n)).comp _ <| by
      unfold clock; fun_prop
  have s m := (show ContDiffAt ℝ n (fun z => (z.1, shift P m z.2)) (x,y) from
    contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)).tendsCAt.andThen
      (ht _ (sp_shift ..))
  have e := continuousAt_snd (p := (x,y)) |>.eventually (event_pair (E := E) y P)
  exact (((contDiffAt_const (c := (1:ℝ))).sub w).tendsCAt.smul (s k)).add
    (w.tendsCAt.smul (s (k+1))) |>.congr
      ((tendsto_snd.eventually e).mono fun _ h => h _)
      (e.mono fun _ h => h _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank

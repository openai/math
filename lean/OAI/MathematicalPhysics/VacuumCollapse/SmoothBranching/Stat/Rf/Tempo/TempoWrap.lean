module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Wrapping around a slab

Apply the Seeley extension at both endpoints. A global extension
with joint jets of controlled size certifies such bounds for this
canonical extension. Similarly for plain C^k regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Tempo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Ultra

section
variable {F G : Type} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  {n t : ℝ}

def wrap (n : ℝ) (f : ℝ → F) (t : ℝ) : F :=
  Seeley.line (fun x => Seeley.line f (n-x)) (n-t)

theorem wrap_inside (f : ℝ → F) : EqOn (wrap n f) f (Icc 0 n) := by
  intro t ht
  unfold wrap
  rw [Seeley.line, ite_eq_left (sub_nonneg.mpr ht.2), sub_sub_cancel,
      Seeley.line, ite_eq_left ht.1]

theorem wrap_congr (hn : 1 ≤ n) {f g : ℝ → F} (h : EqOn f g (Icc 0 n)) :
    wrap n f = wrap n g := by
  funext t
  refine Seeley.line_congr fun x hx => Seeley.line_congr fun y hy =>
    h ⟨Seeley.nonneg_of_mem hy, ?_⟩
  rcases lt_or_ge (n-x) 0 with p|p
  · exact (Seeley.touch_bounds p hy).2.1.trans ((by norm_num : (1:ℝ)/8 ≤ 1).trans hn)
  · rw [Seeley.touch_nonneg p, mem_singleton_iff] at hy
    rw [hy]
    exact sub_le_self _ (Seeley.nonneg_of_mem hx)

private theorem map_line (L : F →ₗ[ℝ] G) (f : ℝ → F) (t : ℝ) :
    L (Seeley.line f t) = Seeley.line (fun x => L (f x)) t :=
  (Seeley.extend_map L (fun x => f x.2) ((), t)).symm

theorem map_wrap (L : F →ₗ[ℝ] G) (f : ℝ → F) (t : ℝ) :
    L (wrap n f t) = wrap n (fun x => L (f x)) t := by
  simp only [wrap, map_line]

private theorem line_far (f : ℝ → F) (ht : t < -(1/8)) :
    Seeley.line f t = 0 :=
  Seeley.extend_far (f := fun x => f x.2) (p := ((), t)) ht

theorem wrap_far (hn : 1 ≤ n) (f : ℝ → F) (ht : n+1 < |t|) :
    wrap n f t = 0 := by
  unfold wrap
  rcases lt_abs.mp ht with l|l
  · exact line_far _ (by linarith)
  · rw [Seeley.line, ite_eq_left (by linarith), sub_sub_cancel]
    exact line_far _ (by linarith)

end

variable [Seeley.Theory] {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

private theorem cd_extend {f : X × ℝ → F} (h : ContDiff ℝ k f) :
    ContDiff ℝ k (Seeley.extend f) :=
  contDiff_iff_contDiffAt.mpr fun _ => Seeley.contDiffAt_extend (WithTop.coe_le_coe.mpr le_top)
    fun _ _ => h.contDiffAt.contDiffWithinAt

theorem cd_wrap {f : ℝ × X → F} (h : ContDiff ℝ k f) (n : ℝ) :
    ContDiff ℝ k (fun z : ℝ × X => wrap n (fun t => f (t, z.2)) z.1) :=
  (cd_extend ((cd_extend (h.comp (contDiff_snd.prodMk contDiff_fst))).comp
    (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)))).comp
      (contDiff_snd.prodMk (contDiff_const.sub contDiff_fst))

variable {b : Budget} {A : Hy ℝ}

private theorem jet_extend {f : Hy (X × ℝ → F)}
    (h : ∀ z : Hy (X × ℝ), JetAt b k A f z) (z : Hy (X × ℝ)) :
    JetAt b k A (Seeley.extend f) z := by
  have cd : Ev (∀ p, ContDiffAt ℝ k f p) := ev_forall.mpr fun p => (h p).cd
  refine ⟨cd.mono (fun c => (cd_extend (contDiff_iff_contDiffAt.mpr c)).contDiffAt), ?_⟩
  obtain ⟨C, hC, pos, h⟩ := Micro.Testable.uniformOn_const (fun _ => True) (jnorm k f) A
    (fun p _ => (h p).bound)
  refine (Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
    ((Budget.Bound.const (Seeley.cost k)).mul hC)).trans ?_
  · filter_upwards [cd, h, pos] with _ cd h pos
    exact Seeley.jnorm_extend_le (fun _ _ => (cd _).contDiffWithinAt) pos fun t ht => by
      rw [jnormWithin_eq_jnorm (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _))
        (show (z.1, t) ∈ univ ×ˢ Ici 0 from ⟨trivial, Seeley.nonneg_of_mem ht⟩) (cd _)]
      exact (le_abs_self _).trans (h _ trivial)
  · simp only [one_mul]
    exact .refl _

omit [Seeley.Theory] in
private theorem centered_id (z : Hy X) :
    JetAt b k 1 (fun w => w - z) z := by
  simp only [sub_eq_neg_add]
  refine JetAt.comp_add_left _ (JetAt.id ?_)
  simp only [neg_add_cancel, norm_zero]
  exact .zero

theorem jet_wrap {f : Hy (ℝ × X → F)}
    (h : ∀ z : Hy (ℝ × X), JetAt b k A f z) (n : Hy ℝ) (z : Hy (ℝ × X)) :
    JetAt b k A (fun z => wrap n (fun t => f (t, z.2)) z.1) z := by
  have s (z : Hy (X × ℝ)) : JetAt b k A (fun z => f (z.2, z.1)) z :=
    (h (z.2, z.1)).comp_centered (x := z) (f := fun z => (z.2, z.1))
      ((centered_id z).snd.prodMk (centered_id z).fst) (.const _)
  have u (z : Hy (X × ℝ)) : JetAt b k A (fun z =>
      Seeley.extend (fun y => f (y.2, y.1)) (z.1, n-z.2)) z := by
    refine (jet_extend s (z.1, n-z.2)).comp_centered (x := z)
      (f := fun z => (z.1, n-z.2)) ?_ (.const _)
    refine ((centered_id z).fst.prodMk (centered_id z).snd.neg).congr ?_
    exact .of_forall (.of_forall fun _ => Prod.ext rfl (by simp))
  refine (jet_extend u (z.2, n-z.1)).comp_centered (x := z)
    (f := fun z => (z.2, n-z.1)) ?_ (.const _)
  refine ((centered_id z).snd.prodMk (centered_id z).fst.neg).congr ?_
  exact .of_forall (.of_forall fun _ => Prod.ext rfl (by simp))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Tempo

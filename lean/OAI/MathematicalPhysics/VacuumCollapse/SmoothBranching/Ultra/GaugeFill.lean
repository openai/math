module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox

/-! # The graded filling argument

An implicit mixed-difference estimate allowing a loss of regularity
at each application of the residual stability estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

noncomputable section

open scoped FilterAll

variable {E : Type} [AddCommGroup E]

/-- Fill in the missing corner and extend constantly in all other axes. -/
def complete (s : Finset ℕ) (x : Cu E) : Cu E :=
  (Face.full s).pull (cfill s x)

theorem missing (s : Finset ℕ) (x : Cu E) :
    ExceptTop s (x = complete s x) :=
  fun _ ht => (exceptTop_cfill s x ht).trans (Face.pull_full _ ht.1).symm

theorem top {s t : Finset ℕ} (x : Cu E) (h : ¬ t ⊂ s) :
    cdif t (complete s x) = 0 := by
  by_cases ht : t ⊆ s
  · have : t = s := by_contra fun hn => h (Finset.ssubset_iff_subset_ne.mpr ⟨ht, hn⟩)
    subst t
    exact (cdif_congr (fun _ ht => Face.pull_full (cfill s x) ht)).trans (cdif_cfill ..)
  exact Face.cdif_pull_zero (f := Face.full s) ht _

variable [Module ℝ E] {F : Type} [AddCommGroup F] [Module ℝ F]

public theorem implicit_box
    {B : Hy Box} {d : ℕ} {b : Budget} {a : Hy ℝ}
    (hd : Ev (B.dim ≤ d))
    (p : ℕ → Gauge E) (q : ℕ → Gauge F)
    (hp : ∀ i, (p i).Valid) (hq : ∀ i, (q i).Valid)
    (g : HC (E → F))
    {x : HC E} (hg : Ev (B.At (g x = 0)))
    (hv : vertex ∅ x ≲g[b, p 0] a)
    (hres : ∀ i, i < d → ∀ {y : HC E}, y ≲g[b, (p i).box B] a →
      g y ≲g[b, (q i).box B] a)
    (hinv : ∀ i, i < d → ∀ (s : Hy (Finset ℕ)), Ev (s ⊆ B.axes) →
      ∀ {z : Hy E} {r : Hy ℝ}, Ev ((p i).mem z) →
        vertex s g z ≲g[b, q i] r → z - vertex s x ≲g[b, p (i + 1)] r) :
    x ≲g[b, (p d).box B] a := by
  have pow := (Budget.PowClosed.const (b := b) d).of_le hd
  suffices ∀ i, i ≤ d → ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Ev (s.card ≤ i) →
      cdif s x ≲g[b, p i] (a * B.step s) from
    (hp d).evValid.box_of_cdif pow fun s hs => this d le_rfl s hs
      (filter_all _ => (Finset.card_le_card ¡hs).trans ¡hd)
  intro i
  induction i with
  | zero =>
    intro _ s _ h
    obtain ⟨r, e, c⟩ := hv
    simp only [Nat.le_zero, Finset.card_eq_zero] at h
    exact ⟨r, filter_all _ => by beta_reduce; rw [¡h, cdif_empty]; exact ¡e,
      c.trans (.of_ev_eq (filter_all _ => by rw [¡h, Box.step_empty, mul_one]))⟩
  | succ i ih =>
    intro hi s hs h
    let y : HC E := complete s x
    have hy : y ≲g[b, (p i).box B] a := by
      refine (hp i).evValid.box_of_cdif pow fun t ht => ?_
      by_cases m : Ev (t ⊂ s)
      · exact (ih (Nat.le_of_succ_le hi) t ht (filter_all _ =>
          Nat.le_of_lt_succ ((Finset.card_lt_card ¡m).trans_le ¡h))).congr
          (filter_all _ => cdif_congr ((missing s x).subset ¡m))
      · exact (hp i).evValid.zero.congr ((ev_not.mpr m).mono fun m => (top x m).symm)
    have e : Ev (ExceptTop s (g y = 0)) := by
      filter_upwards [hg, hs] with _ hg hs _ ht
      exact (congrArg _ (missing s x ht)).symm.trans (hg (ht.1.trans hs))
    have u := (hres i hi hy).cdif (hq i).evValid hs
    have r := hinv i hi s hs (hy.vertex hs).mem (u.congr (e.mono fun e => e.cdif_eq))
    refine ((hp (i + 1)).evValid.neg r).congr (.of_forall ?_)
    intro _
    rw [neg_sub, ← (missing s x).cdif_sub, top x (by simp), sub_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

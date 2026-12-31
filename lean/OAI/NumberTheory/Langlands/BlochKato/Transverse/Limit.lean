module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Step
public import OAI.NumberTheory.Langlands.BinStep
public import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Gesture simulation limit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Langlands

open scoped RealInnerProductSpace

variable {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
variable {W T K J : Type} [Fintype W] [Fintype T] [Fintype K] [Fintype J]
variable {a : J → Curve m} {g : Gesture m (Score2 E) J}

open _root_.Filter Topology

lemma report (hg : g.Valid a) :
    echoGram (script a) g.h (Sum.elim (fun s => g.front (g.aim s)) g.base)
      (g.back g.echo) = g.cost a := by
  let u := Sum.elim g.aim g.start
  have share (j) (hj : ⟪script a j,g.h⟫ ≠ 0) : g.Agree (u j) := by
    cases j with
    | inl s => exact hg.aim s (.inr (by simpa [script,inner_pick] using hj))
    | inr j => exact hg.start j (by simpa [script] using hj)
  have eq : Sum.elim (fun s => g.front (g.aim s)) g.base = fun j => g.front (u j) := by
    funext j; cases j <;> rfl
  rw [eq, echoGram_eval g.weight _ _ _ _ u g.echo _ _ (hg.back.pair _ _)]
  · unfold bill Gesture.cost
    apply Finset.sum_congr rfl; intro i _
    dsimp only
    rw [show u = Sum.elim (viewRay g.goal) g.start from rfl, mix_script, sub_add_eq_add_sub]
    rfl
  · exact fun j k => hg.front.pair _ _
  · intro j hj
    rw [(share j hj).1]
    exact hg.back.pair _ _

@[fun_prop]
lemma continuous_hit {X : Type*} [TopologicalSpace X] (h : Curve m)
    {goal : X → m.Index → Score2 E} {echo : X → Score2 E}
    (hg : Continuous goal) (he : Continuous echo) :
    Continuous (fun x => hit h (goal x) (echo x)) := by
  refine continuous_pi fun s => ?_
  simp only [hit, ← Score2.coneAdd_eq, ← Score2.dilate_eq]
  by_cases hz : h.eval s.val = 0
  · simp only [ite_eq_left hz]; fun_prop
  · simp only [ite_eq_right hz]
    exact ((continuous_apply s).comp hg).coneAdd (continuous_const.dilate he)

omit [Fintype J] in
lemma hit_real (hg : g.Valid a) :
    hit g.h (fun s => g.front (g.aim s)) (g.back g.echo) = g.final := by
  funext s
  rw [hit,Gesture.final]
  split
  · rfl
  · rename_i h
    rw [(hg.aim s (.inl h)).1, hg.back.add, hg.back.smul _ (hg.nonneg s)]

private lemma bin (x : Score2 E) (n) : Trim x (x.binApprox n) :=
  ⟨x.finiteStep_binStep n, by rw [Score2.toScore_binApprox, Score.binStep]; exact ⟨_,_,rfl⟩⟩

lemma Pays.gesture {f} {base : J → Score2 E} (pay : Pays a base f) (cont : Continuous f)
    (hg : g.Valid a) (hb : ∀ j, Trim (g.base j) (base j)) :
    f g.final ≤ (√(g.cost a) + ∑ j, ‖a j‖ * dist (g.base j) (base j))^2 := by
  let V := (m.Index → Score2 E) × (J → Score2 E) × Score2 E
  let lhs (v : V) := f (hit g.h v.1 v.2.2)
  let rhs (v : V) :=
    (√(echoGram (script a) g.h (Sum.elim v.1 v.2.1) v.2.2) +
      ∑ j, ‖a j‖ * dist (v.2.1 j) (base j))^2
  have lc : Continuous lhs := by unfold lhs V; fun_prop
  have rc : Continuous rhs := by
    have u : Continuous (fun v : V => Sum.elim v.1 v.2.1) := by
      apply continuous_pi
      rintro (_|_) <;> simp <;> unfold V <;> fun_prop
    unfold V at u
    unfold rhs V
    fun_prop
  let b : V := (fun s => g.front (g.aim s), g.base, g.back g.echo)
  let x (n : ℕ) : V := (fun s => (b.1 s).binApprox n, fun j => (b.2.1 j).binApprox n,
    b.2.2.binApprox n)
  have hx : Tendsto x atTop (𝓝 b) :=
    (tendsto_pi_nhds.mpr (fun s => (b.1 s).tendsto_binApprox)).prodMk_nhds
      ((tendsto_pi_nhds.mpr (fun j => (b.2.1 j).tendsto_binApprox)).prodMk_nhds
        b.2.2.tendsto_binApprox)
  rw [← report hg, ← hit_real hg]
  exact le_of_tendsto_of_tendsto' ((lc.tendsto b).comp hx) ((rc.tendsto b).comp hx)
    fun n => simulate pay hg hb (fun _ => bin _ n) (fun _ => bin _ n) (bin _ n)

theorem Pays.allows {f} {x y : J → Score2 E} (pay : Pays a y f) (cont : Continuous f)
    (hy : ∀ j, Trim (x j) (y j)) {goal twice} (h : Gesture.Allows a x goal twice) :
    f goal ≤ (√twice + ∑ j, ‖a j‖ * dist (x j) (y j))^2 := by
  obtain ⟨g,hg,rfl,rfl,h⟩ := h
  refine (pay.gesture cont hg hy).trans (pow_le_pow_left₀ ?_
    (add_le_add (Real.sqrt_le_sqrt h) le_rfl) _)
  exact add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) dist_nonneg)

end OAI.NumberTheory.Langlands.BlochKato.Transverse

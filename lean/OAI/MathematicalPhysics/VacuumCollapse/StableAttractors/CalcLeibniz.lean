module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

/-!
# Higher Leibniz and chain rules

We split off the innermost derivative, then use induction or
Leibniz to distribute the rest. This makes it easy to isolate the
highest-order term in the inner function of a composition; no
explicit partitions into arbitrary numbers of blocks.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι κ : Type} [Axes E ι]
  {x : E} {f g : E → F}

/-- List of ordered unshuffles (including multiplicity). -/
def splits (w : List ι) : List (List ι × List ι) :=
  List.reverseRecOn (motive := fun _ => List (List ι × List ι)) w [([], [])] fun _ i rest =>
    rest.map (fun p => (p.1 ++ [i], p.2)) ++ rest.map (fun p => (p.1, p.2 ++ [i]))

theorem splits_nil : splits ([] : List ι) = [([], [])] := by simp [splits]

theorem splits_snoc (w : List ι) (i : ι) :
    splits (w ++ [i]) =
      (splits w).map (fun p => (p.1 ++ [i], p.2)) ++
      (splits w).map (fun p => (p.1, p.2 ++ [i])) := by
  simp [splits]

theorem splits_perm {w : List ι} {p} (hp : p ∈ splits w) : (p.1 ++ p.2).Perm w := by
  induction w using List.reverseRecOn generalizing p with
  | nil =>
    rw [splits_nil, List.mem_singleton] at hp
    subst p
    rfl
  | append_singleton w i ih =>
    rw [splits_snoc, List.mem_append, List.mem_map, List.mem_map] at hp
    rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · change (p.1 ++ _ ++ p.2).Perm _
      rw [List.append_assoc]
      refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
      rw [← List.append_assoc]
      exact (ih hp).append_right _
    · change (p.1 ++ (p.2 ++ _)).Perm _
      rw [← List.append_assoc]
      exact (ih hp).append_right _

theorem splits_head (w : List ι) : splits w = (w, []) :: (splits w).tail := by
  induction w using List.reverseRecOn with
  | nil => simp [splits_nil]
  | append_singleton w i ih => rw [splits_snoc, ih]; rfl

theorem splits_tail {w : List ι} {p} (hp : p ∈ (splits w).tail) :
    (p.1 ++ p.2).Perm w ∧ p.2 ≠ [] := by
  refine ⟨splits_perm (List.mem_of_mem_tail hp), ?_⟩
  induction w using List.reverseRecOn generalizing p with
  | nil => simp [splits_nil] at hp
  | append_singleton w i ih =>
    rw [splits_snoc] at hp
    rw [splits_head w] at hp
    rw [List.map_cons, List.cons_append, List.tail_cons, List.mem_append, List.mem_map,
      List.mem_map] at hp
    rcases hp with ⟨p, hp, rfl⟩ | ⟨p, _, rfl⟩
    · exact ih (p := p) hp
    · simp

theorem pd_bilinear {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) (i : ι) {g : E → G}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => B (f y) (g y)) x =
      B (pd i f x) (g x) + B (f x) (pd i g x) := by
  rw [add_comm]
  exact pd_of i (B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt)

/-- Higher Leibniz rule. -/
theorem pds_bilinear {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) (w : List ι) {g : E → G}
    (hf : CAt w.length f x) (hg : CAt w.length g x) :
    pds w (fun y => B (f y) (g y)) x =
      ((splits w).map (fun p => B (pds p.1 f x) (pds p.2 g x))).sum := by
  induction w using List.reverseRecOn generalizing f g with
  | nil => simp [splits_nil]
  | append_singleton w i ih =>
    have he : pd i (fun y => B (f y) (g y)) =ᶠ[𝓝 x]
        fun y => B (pd i f y) (g y) + B (f y) (pd i g y) := by
      filter_upwards [hf.ev_nat, hg.ev_nat] with y hy hy'
      exact pd_bilinear B i (hy.diff (by simp)) (hy'.diff (by simp))
    have hf₀ := hf.lower (l := w.length) (by simp)
    have hg₀ := hg.lower (l := w.length) (by simp)
    have hf₁ := hf.pd (l := w.length) i (by simp)
    have hg₁ := hg.pd (l := w.length) i (by simp)
    rw [pds_snoc, pds_congr w he,
      pds_add w ((hf₁.clm B).clm_apply hg₀) ((hf₀.clm B).clm_apply hg₁),
      ih hf₁ hg₀, ih hf₀ hg₁, splits_snoc]
    simp [Function.comp_def, pds_snoc]

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

theorem pds_mul (w : List ι) {f g : E → A}
    (hf : CAt w.length f x) (hg : CAt w.length g x) :
    pds w (fun y => f y * g y) x =
      ((splits w).map (fun p => pds p.1 f x * pds p.2 g x)).sum :=
  pds_bilinear (.mul ℝ A) w hf hg

theorem pds_smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (w : List ι) {f : E → A}
    (hf : CAt w.length f x) (hg : CAt w.length g x) :
    pds w (fun y => f y • g y) x =
      ((splits w).map (fun p => pds p.1 f x • pds p.2 g x)).sum :=
  pds_bilinear (.lsmul ℝ A) w hf hg
end

section Chain
variable [Axes F κ] [Fintype κ] {g : F → G}

/-- Recursive chain rule. -/
theorem pds_comp_snoc (w : List ι) (i : ι) (hg : CAt (w ++ [i]).length g (f x))
    (hf : CAt (w ++ [i]).length f x) :
    pds (w ++ [i]) (g ∘ f) x =
      ∑ j : κ, ((splits w).map fun p =>
        Axes.coord j (pds (p.1 ++ [i]) f x) • pds p.2 (pd j g ∘ f) x).sum := by
  have he : pd i (g ∘ f) =ᶠ[𝓝 x]
      fun y => ∑ j : κ, Axes.coord j (pd i f y) • pd j g (f y) := by
    filter_upwards [hf.ev_nat, hf.continuousAt.eventually hg.ev_nat] with y h₁ h₂
    exact pd_comp (f := f) (g := g) i (h₂.diff (by simp)) (h₁.diff (by simp))
  have hf' := hf.pd (l := w.length) i (by simp)
  have hg' (j : κ) : CAt w.length (fun y => pd j g (f y)) x :=
    CAt.chain (hg.pd j (by simp)) (hf.lower (by simp))
  rw [pds_snoc, pds_congr w he, pds_sum w
    (f := fun (j : κ) y => Axes.coord j (pd i f y) • pd j g (f y))
    (fun j _ => (hf'.clm (Axes.coord j)).smul (hg' j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [pds_snoc]
  exact pds_bilinear ((ContinuousLinearMap.lsmul ℝ ℝ).comp (Axes.coord j)) w hf' (hg' j)

/-- Chain rule: remainder after the top-order derivative of `f`. See `splits_tail`. -/
theorem pds_comp_tail (w : List ι) (i : ι) (hg : CAt (w ++ [i]).length g (f x))
    (hf : CAt (w ++ [i]).length f x) :
    pds (w ++ [i]) (g ∘ f) x - fderiv ℝ g (f x) (pds (w ++ [i]) f x) =
      ∑ j : κ, ((splits w).tail.map fun p =>
        Axes.coord j (pds (p.1 ++ [i]) f x) • pds p.2 (pd j g ∘ f) x).sum := by
  rw [pds_comp_snoc w i hg hf, fderiv_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [splits_head w, List.map_cons, List.sum_cons]
  exact add_sub_cancel_left ..

end Chain

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

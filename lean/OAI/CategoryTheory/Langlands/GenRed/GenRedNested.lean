module

public import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Reduction discrepancy for nested PP

The condition `Mirrors S s` says that for a generic cut S and a family s
of integral window cuts, their length discrepancy is little-oh of width.
It's enough to show closure under top, bottom, intersection, sum,
and pushforward and pullback along integral arrows. Tensor in companion file.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands.GenRed

open NumberTheory.Langlands

open Filter
open scoped Ac Topology

universe u

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {A B : FB C} {S T : Sb (gen C A)} {s t : ∀ d, Sb (win d A)}

def Mirrors (S : Sb (gen C A)) (s : ∀ d, Sb (win d A)) : Prop :=
  Tendsto (fun d => rdist (genRed d S) (s d) / d) atTop (𝓝 0)

theorem mirrors (S : Sb (gen C A)) : Mirrors S (genRed · S) := by
  simp [Mirrors]

theorem mirrors_top : Mirrors (A := A) ⊤ fun _ => ⊤ := by
  simpa only [genRed_top] using mirrors (A := A) ⊤

theorem mirrors_bot : Mirrors (A := A) ⊥ fun _ => ⊥ := by
  simpa only [genRed_bot] using mirrors (A := A) ⊥

/-- Transport along a small perturbation. -/
theorem Mirrors.perturb (h : Mirrors S s) {e : ℝ → ℝ}
    (he : Tendsto (fun d => e d / d) atTop (𝓝 0))
    (ht : ∀ d, 0 < d → rdist (s d) (t d) ≤ e d) :
    Mirrors S t := by
  unfold Mirrors at h
  have k := h.add he
  rw [add_zero] at k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with d hd
    exact div_nonneg (rdist_nonneg ..) hd
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  exact (rdist_triangle _ (s d) _).trans (by gcongr; exact ht d hd)

private theorem normalized_rank (S : Sb (gen C A)) :
    Tendsto (fun d => rk (genRed d S) / d) atTop (𝓝 (rk S)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [rk_genRed,max_eq_left hd.le,mul_div_cancel_left₀ _ hd.ne']

private theorem mirrors_comparable
    (h : Tendsto (fun d => rk (s d) / d) atTop (𝓝 (rk S)))
    (le : (∀ d, genRed d S ≤ s d) ∨ ∀ d, s d ≤ genRed d S) :
    Mirrors S s := by
  rcases le with le|le
  · simpa only [Mirrors, rdist_of_le (le _), sub_div, sub_self] using h.sub (normalized_rank S)
  unfold Mirrors
  simp_rw [rdist_comm (genRed ..),rdist_of_le (le _),sub_div]
  simpa only [sub_self] using (normalized_rank S).sub h

theorem Mirrors.push (h : Mirrors S s) (f : Mor A B) :
    Mirrors (((gen C).map f).push S) (fun d => ((win d).map f).push (s d)) := by
  have k : Mirrors (((gen C).map f).push S)
      (fun d => ((win d).map f).push (genRed d S)) := by
    refine mirrors_comparable ?_ (.inr fun d => push_genRed_le d S f)
    simpa only [genRed_bot,gap,inf_bot_eq,Sb.rk_bot,sub_zero] using tendsto_gap_push_genRed f S ⊥
  exact k.perturb h fun _ _ => Mor.dist_push_le ..

theorem Mirrors.pull (h : Mirrors S s) (f : Mor B A) :
    Mirrors (((gen C).map f).pull S) (fun d => ((win d).map f).pull (s d)) := by
  have k : Mirrors (((gen C).map f).pull S)
      (fun d => ((win d).map f).pull (genRed d S)) := by
    refine mirrors_comparable ?_ (.inl fun d => genRed_le_pull d S f)
    have g := (normalized_rank (A := B) ⊤).sub (tendsto_gap_push_genRed f ⊤ S)
    simp_rw [Mor.gap_gc] at g
    simpa only [genRed_top, gap, top_inf_eq, ← sub_div, sub_sub_cancel] using g
  exact k.perturb h fun _ _ => Mor.dist_pull_le ..

private theorem err (h : Mirrors S s) (k : Mirrors T t) :
    Tendsto (fun d => (rdist (genRed d S) (s d) + rdist (genRed d T) (t d)) / d) atTop (𝓝 0) := by
  unfold Mirrors at h k
  simpa only [add_div,add_zero] using h.add k

theorem Mirrors.sup (h : Mirrors S s) (k : Mirrors T t) :
    Mirrors (S ⊔ T) (fun d => s d ⊔ t d) := by
  have m : Mirrors (S ⊔ T) (fun d => genRed d S ⊔ genRed d T) := by
    refine mirrors_comparable ?_ (.inr fun d =>
      sup_le (genRed_mono d le_sup_left) (genRed_mono d le_sup_right))
    have g := (tendsto_gap_genRed S T).add (normalized_rank T)
    simpa only [gap_eq,← add_div,sub_add_cancel] using g
  refine m.perturb (err h k) fun d _ => ?_
  exact (le_add_of_nonneg_right (rdist_nonneg ..)).trans (rdist_sup_add_rdist_inf ..)

theorem Mirrors.inf (h : Mirrors S s) (k : Mirrors T t) :
    Mirrors (S ⊓ T) (fun d => s d ⊓ t d) := by
  have m : Mirrors (S ⊓ T) (fun d => genRed d S ⊓ genRed d T) := by
    refine mirrors_comparable ?_ (.inl fun d =>
      le_inf (genRed_mono d inf_le_left) (genRed_mono d inf_le_right))
    have g := (normalized_rank S).sub (tendsto_gap_genRed S T)
    simpa only [gap,← sub_div,sub_sub_cancel] using g
  refine m.perturb (err h k) fun d _ => ?_
  exact (le_add_of_nonneg_left (rdist_nonneg ..)).trans (rdist_sup_add_rdist_inf ..)

end OAI.CategoryTheory.Langlands.GenRed

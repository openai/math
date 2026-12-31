module

public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Total

/-!
# Recursive construction of the next family, excluding swap
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup.Recipe
open Space GD

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O X Y T : Space k} {G : GD O} {H : GD X} {I : GD Y} {J : GD T}
  {f : X ⟶ O} {g : Y ⟶ X} {F : Map I H g} {ls : List H.lineR}
variable {d m n : ℤ} {μ ν : Degree G d} {v w : Values O}
attribute [local instance]
  Kit.toChartDimAPI Kit.toECyAPI Kit.toCycleAPI Kit.toFlatAPI Kit.toEulerAPI
  Kit.toCarrierAPI Kit.toChernAPI Kit.toTotalChowAPI Kit.toEulerOnAPI Kit.toECyEulerAPI
  Kit.toSplitAPI

/-- Refined positivity. -/
structure Strong (G : GD O) (v : Values O) : Prop where
  first {X : Space k} {H : GD X} {f : X ⟶ O} {m : ℤ}
    (hx : Visit G H f m)
    {ls : List H.lineR} {x : H.lineR} (pl : Ports (x :: ls))
    (hl : Weaks ls) (wx : ∀ p : X.Pt, HasDim p m → x ∈ H.weakAt p)
    {z : ECy X m} (hz : z.Effective) :
    0 ≤ v.app H f (x :: ls) z

namespace State

section

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]

lemma proj_exists (H : GD X) :
    ∃ p : H.lineR →ₗ[ℝ] H.lineR, (∀ x, p x ∈ port H) ∧ ∀ x ∈ port H, p x = x := by
  let i := (port H).subtype
  obtain ⟨r,e⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨i.comp r,fun x ↦ (r x).property, fun x hx ↦ ?_⟩
  exact congrArg i (LinearMap.congr_fun e ⟨x,hx⟩)

def proj (H : GD X) := (proj_exists H).choose

lemma proj_mem (x : H.lineR) : proj H x ∈ port H :=
  (proj_exists H).choose_spec.1 x

lemma proj_ports (ls : List H.lineR) : Ports (ls.map (proj H)) := by
  intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; exact proj_mem _

end

open scoped Classical in
def slot (G : GD O) (v : Values O) (f : X ⟶ O) :
    List H.lineR → ECy X m →ₗ[ℚ] ℝ
  | [] => v.app H f []
  | x :: ls =>
    if Visit G H f m then total v f (ls.map (proj H)) (proj H x) else 0

variable [Kit k]

/-- The next sequence. -/
def step (h : State μ ν v) : Values O where
  app _ := slot G v
  add := by
    intros; simp only [slot]; split <;> simp
  smul := by
    intros; simp only [slot]; split <;> simp
  perm := by
    intro _ _ H f _ _ p z
    induction p with
    | nil => rfl
    | cons _ p _ =>
      simp only [slot]
      split
      · rename_i hx
        exact h.total_perm hx (proj_mem _) (proj_ports _) (p.map _) z
      · rfl
    | swap =>
      simp only [slot,List.map_cons]
      split
      · rename_i hx
        exact h.total_swap hx (proj_mem _) (proj_mem _) (proj_ports _) z
      · rfl
    | trans _ _ i j => exact i.trans j

variable (h : State μ ν v)

lemma step_app (hx : Visit G H f m) {x} (pl : Ports (x :: ls)) :
    h.step.app (n := m) H f (x :: ls) = total v f ls x := by
  obtain ⟨px,hl⟩ := List.forall_mem_cons.mp pl
  have eq : ∀ x ∈ port H, proj H x = x := (proj_exists H).choose_spec.2
  have e := List.map_congr_left (f := proj H) (l := ls) (g := id) (fun _ hy ↦ eq _ (hl _ hy))
  simp [step,slot,hx,e,eq x px]

lemma step_covar : Covariant G h.step where
  push := by
    intro X Y f g H I m hx dx hy dy hg F c ls pl z
    have hx' : Visit G H f m := ⟨hx,hx.fresh h.fresh,dx⟩
    have l : Leg F m := ⟨hy,dy,hg,c⟩
    cases ls with
    | nil => exact h.app_push hx' l pl z
    | cons x ls =>
      obtain ⟨px,hl⟩ := List.forall_mem_cons.mp pl
      rw [List.map_cons,h.step_app hx' pl,h.step_app (hx'.next l) (Ports.pull pl _)]
      exact h.total_push hx' px hl l z
  nonneg := by
    intro X f H m hx dx ls pl hl z hz
    have hx' : Visit G H f m := ⟨hx,hx.fresh h.fresh,dx⟩
    cases ls with
    | nil => exact h.nonneg hx dx pl hl hz
    | cons x ls =>
      obtain ⟨wx,hw⟩ := List.forall_mem_cons.mp hl
      rw [h.step_app hx' pl]
      exact h.total_nonneg hx' (fun p _ ↦ mem_weak_iff.mp wx p)
        (List.forall_mem_cons.mp pl).2 hw hz

lemma step_strong : Strong G h.step where
  first hx _ _ pl hl wx _ hz := by
    rw [h.step_app hx pl]
    exact h.total_nonneg hx wx (List.forall_mem_cons.mp pl).2 hl hz

lemma step_cuts : Cuts G h.step v where
  cut := by
    intro X Y H I f j m n hx dx hy dy hm hj F c D hD pd ls pl z
    have hx' : Visit G H f m := ⟨hx,hx.fresh h.fresh,dx⟩
    have l : Leg F n := ⟨hy,dy,.of_closedImm hy hx.charted hj,c⟩
    have sm : Slim D.zeros (m-1) := by
      rw [hm,add_sub_cancel_right]
      exact (Slim.range hy hx.charted dy _).subset hD
    rw [h.step_app hx' (Ports.cons pd pl),h.total_stroke hx' pl sm]
    exact h.price_at hx' pl l hm ⟨hj,hD⟩ z

lemma step_state (s : Swap G h.step) : State μ ν h.step where
  toCovariant := h.step_covar
  toSwap := s
  fresh := h.fresh
  extendsDegree := h.extendsDegree
  nil := h.nil
  mass := h.mass
  off := h.off

end State

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG

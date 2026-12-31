module

public import OAI.GroupTheory.Langlands.GC.GMod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Separation.Basic

/-!
# Descending coefficients along a quotient
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.GMod

variable {G J : Type} [Group G] [TopologicalSpace G] [Group J] [TopologicalSpace J]
  (A : GMod G)

def actionHom : G →* AddMonoid.End A where
  toFun := A.ρ
  map_one' := AddMonoidHom.ext A.act_one
  map_mul' g h := AddMonoidHom.ext (A.act_mul g h)

theorem mem_ker (g) :
    g ∈ A.actionHom.ker ↔ ∀ x, A.ρ g x = x :=
  AddMonoidHom.ext_iff

theorem isClosed_ker [T1Space A] : IsClosed (A.actionHom.ker : Set G) := by
  have h : (A.actionHom.ker : Set G) = ⋂ x, (fun g ↦ A.ρ g x) ⁻¹' {x} :=
    Set.ext fun g ↦ (A.mem_ker g).trans (by rw [Set.mem_iInter]; rfl)
  rw [h]
  exact isClosed_iInter fun _ ↦ isClosed_singleton.preimage
    (A.continuous_act_comp continuous_id continuous_const)

variable (q : G →ₜ* J)

theorem down_aux (h : ∀ g, q g = 1 → ∀ x, A.ρ g x = x) (g x) :
    A.ρ (Function.invFun q (q g)) x = A.ρ g x := by
  have he : q (g⁻¹ * Function.invFun q (q g)) = 1 := by
    rw [map_mul,map_inv,Function.invFun_eq (show ∃ u, q u = q g from ⟨g,rfl⟩),inv_mul_cancel]
  have := congrArg (A.ρ g) (h _ he x)
  rwa [← A.act_mul, mul_inv_cancel_left] at this

/-- Descent, with unchanged carrier. -/
abbrev down (hq : IsOpenQuotientMap q) (h : ∀ g, q g = 1 → ∀ x, A.ρ g x = x) :
    GMod J where
  carrier := A
  ρ j := A.ρ (Function.invFun q j)
  act_one x := by rw [← map_one q, down_aux _ _ h, act_one]
  act_mul j k x := by
    obtain ⟨j,rfl⟩ := hq.surjective j
    obtain ⟨k,rfl⟩ := hq.surjective k
    rw [← map_mul, down_aux _ _ h, down_aux _ _ h, down_aux _ _ h, act_mul]
  continuous_act :=
    (hq.prodMap IsOpenQuotientMap.id).continuous_comp_iff.mp <|
      A.continuous_act.congr fun _ ↦ (down_aux A q h _ _).symm

theorem down_act (hq : IsOpenQuotientMap q) (h) (g x) :
    (A.down q hq h).ρ (q g) x = A.ρ g x :=
  down_aux A q h g x

end OAI.GroupTheory.Langlands.GC.GMod

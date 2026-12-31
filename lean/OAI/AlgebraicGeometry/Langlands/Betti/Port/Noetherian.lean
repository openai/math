module

public import OAI.AlgebraicGeometry.Langlands.Betti.Port
public import Mathlib.Topology.NoetherianSpace

/-! Local criterion on Noetherian spaces. -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Port

open EtaleTheory TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] {P Q : Port X}

lemma acyclic_noetherian (g : P.Good) (h : ∀ x, P.ZeroNear {x}) (U) :
    (P.obj U).Acyclic := by
  intro n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  generalize x - y = z
  obtain ⟨V,v,u,e⟩ : P.DiesNear U n z := by
    apply (NoetherianSpace.isCompact (U : Set X)).induction_on (p := fun K => P.DiesNear K n z)
    · refine ⟨⊥,bot_le,Set.empty_subset _,?_⟩
      generalize (P.res (bot_le (a := U))).H n z = w
      induction w using Cx.induction
      exact (Cx.cls_congr _ ((g.empty n).allEq _ 0)).trans (Cx.cls_zero _)
    · rintro _ _ i ⟨V,v,u,e⟩
      exact ⟨V,v,i.trans u,e⟩
    · rintro _ _ ⟨V,v,u,e⟩ ⟨W,w,p,q⟩
      refine ⟨_,sup_le v w,Set.union_subset_union u p,?_⟩
      have a := (P.compH (sup_le v w) le_sup_left n z).trans e
      have b := (P.compH (sup_le v w) le_sup_right n z).trans q
      cases n with
      | zero => exact (g.mv V W).injective (by rwa [map_zero]) (by rwa [map_zero])
      | succ n =>
        obtain ⟨t,eq⟩ := ((g.mv V W).exact_left n _).mp ⟨a,b⟩
        rw [← eq,(ih n (Nat.lt_succ_self _) _).allEq t 0,map_zero]
    · intro p hp
      obtain ⟨V,v,r,e⟩ := h p n (Set.singleton_subset_iff.mpr hp) z
      exact ⟨V,mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds (r rfl)),V,v,subset_rfl,e⟩
  obtain rfl : V = U := v.antisymm u
  rwa [idH] at e

lemma Hom.qi_noetherian (f : P.Hom Q) (p : P.Good) (q : Q.Good)
    (h : ∀ x, f.QINear {x}) (U) : (f.app U).QI :=
  (f.app U).qi_fiber.mpr
    (acyclic_noetherian (f.good_fiber p q) (fun x => (f.qiNear_iff _).mp (h x)) U)

end OAI.AlgebraicGeometry.Langlands.Betti.Port

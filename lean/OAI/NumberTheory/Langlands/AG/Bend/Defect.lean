module

public import OAI.NumberTheory.Langlands.AG.EO.CutCharge
public import OAI.NumberTheory.Langlands.AG.Enlarge

/-!
# The defect in cut compatibility
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space EO locus

variable {k : Type} [Field k]
variable {X Y : Space k} {G : GD X} {H : GD Y}
variable {u v : Set X.Pt} {u' : Set Y.Pt}
variable (s : EStamp G)
variable [ChowBM k] [Biv (Space k)] [ChowCharge k]

abbrev Coeff (u : Set X.Pt) := WK (s.trace u) s.cutGD.steps

def liftCoeff (x : Coeff s u) :=
  Classical.epsilon fun y => restrictLocus s.cut_mem u y = EO.charge x

def defect (x : Coeff s u) : EO G u :=
  EO.charge (WK.cPush s u x) -
    EO.bind Set.Subset.rfl (EO.charge (WK.koszE s Set.Subset.rfl)) (liftCoeff s x)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable [BMLaws (Space k)] [CycleAPI k] [ChowModelAPI k]

include p

lemma lift_spec (hu : Support G u) (x : Coeff s u) :
    restrictLocus s.cut_mem u (liftCoeff s x) = EO.charge x :=
  Classical.epsilon_spec
    ((restrictLocus_bijective p s.closedImm_inc s.range_inc s.cut_mem hu).2 _)

lemma lift_eq (hu : Support G u) (x : Coeff s u) {y}
    (e : restrictLocus s.cut_mem u y = EO.charge x) : liftCoeff s x = y :=
  (restrictLocus_bijective p s.closedImm_inc s.range_inc s.cut_mem hu).1
    ((lift_spec s p hu x).trans e.symm)

omit p [ChowCharge k] [BMLaws (Space k)] [CycleAPI k] [ChowModelAPI k] in
private lemma mul_eq {t : Set X.Pt} (h : t ∩ v ⊆ u)
    {w} (e : ptMap (incl t) ⁻¹' v = w) (g : w ⊆ ptMap (incl t) ⁻¹' u)
    (x : EO G t) (y) :
    EO.mul h x y = EO.bind g x (EO.pull (G.restrictMap _) e y) := by
  subst w
  rfl

variable [ChargeAPI k] [WK.StackAPI k] [WK.CAPI k]

/-- Vanishing for an ambient extension. -/
lemma defect_extends (g : G.CanNet) (sharp : s.Sharp) (hu : Support G u)
    (hv : Support G v) (e : u ⊆ v) (h : s.supp ∩ v ⊆ u)
    (tr : s.trace v ⊆ s.trace u)
    (x : WK v G.steps) : defect s (WK.pullG s.incGD tr x) = 0 := by
  have b : ptMap (incl s.supp) ⁻¹' v = ptMap (incl s.supp) ⁻¹' u :=
    Set.Subset.antisymm (inter_pre h) (Set.preimage_mono e)
  have c : s.trace v = s.trace u := tr.antisymm (Set.preimage_mono e)
  have l : liftCoeff s (WK.pullG s.incGD tr x) =
      EO.pull (G.restrictMap _) b (EO.charge x) :=
    lift_eq s p hu _ (pull_charge hv.closed s.incGD c x)
  rw [defect, WK.CAPI.projection g sharp tr h, EO.charge_mul s.support hv hu,
    mul_eq h b Set.Subset.rfl, l, sub_self]

variable {f : Y ⟶ X}

/-- Functoriality, allowing enlargement of the output support provided
on the stamp locus the support remains the same. -/
lemma pull_defect (m : H.Map G f) (g : G.CanNet) (i : H.CanNet)
    (sharp : s.Sharp) (sharp' : (s.pull m).Sharp)
    (hu : Support G u) (hu' : Support H u')
    (h : ptMap f ⁻¹' u ⊆ u') (r : (s.pull m).supp ∩ u' ⊆ ptMap f ⁻¹' u)
    (tr : ptMap (s.cutBase m) ⁻¹' s.trace u ⊆ (s.pull m).trace u')
    (x : Coeff s u) :
    EO.pullLE m h (defect s x) = defect (s.pull m) (WK.pullG (s.cutBaseGD m) tr x) := by
  have c : ptMap (s.cutBase m) ⁻¹' s.trace u = (s.pull m).trace u' := by
    refine tr.antisymm fun y hy => ?_
    change ptMap s.inc (ptMap (s.cutBase m) y) ∈ u
    rw [← ptMap_comp, (s.pb m).w, ptMap_comp]
    exact r ⟨(s.pull m).cut_mem y, hy⟩
  have e := (s.pull_supp m).symm
  have b : ptMap (change_map f e) ⁻¹' (ptMap (incl s.supp) ⁻¹' u) =
      ptMap (incl (s.pull m).supp) ⁻¹' u' := by
    ext y
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, ← ptMap_comp,
      (EO.change f e).w, ptMap_comp]
    exact ⟨fun hy => h hy, fun hy => r ⟨locus.mem y, hy⟩⟩
  have l : liftCoeff (s.pull m) (WK.pullG (s.cutBaseGD m) tr x) =
      EO.pull (subMap m e) b (liftCoeff s x) := by
    apply lift_eq _ p hu'
    change EO.pull (s.cutBaseGD m) c (restrictLocus s.cut_mem u (liftCoeff s x)) = _
    rw [lift_spec s p hu, pull_charge (hu.preimage s.incGD).closed]
  unfold defect
  rw [map_sub, pullLE_charge hu hu', WK.pull_cPush m g i sharp sharp' h tr, l,
    pullLE_apply,
    pull_bind hu s.support (hu.preimage (G.restrictMap _)) _ m rfl e b (inter_pre r),
    EO.enlarge_bind (s.pull m).support (hu'.preimage (H.restrictMap _)) (hu.preimage m) hu',
    pull_charge s.closed_supp, WK.pull_koszE]

end Bend
end OAI.NumberTheory.Langlands.AG

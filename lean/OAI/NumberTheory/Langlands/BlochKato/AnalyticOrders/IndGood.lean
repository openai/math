module

public import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.Mixed
public import OAI.NumberTheory.Langlands.FrobAPI
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.Expansion
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Induction outside omitted sets
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders

open Extensions

open FRep

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {w : ℤ}


open MerUnits

variable [IndFrobAPI] {K : Type} [Field K] [NumberField K]
  (r : Rules ι F) (r' : Rules ι K) (g : X.Geometric) {f : ClosureHom K F}
  (gi : (X.galInd f).Geometric)
include r r' g gi

lemma ind_good {v : FinPlace K} (h : (X.galInd f).Good v) :
    ((X.galInd f).eulerData ι).localFinite v =
      ∏ w ∈ v.over f.base, (X.eulerData ι).localFinite w := by
  unfold EulerData.localFinite
  rw [r'.good gi h, X.gFrobRoots_galInd h.2, ← Multiset.mapAddMonoidHom_apply, map_sum,
    ofRoots_sum]
  refine Finset.prod_congr rfl fun w hw => ?_
  have over := (w.mem_over _ _).mp hw
  rw [r.good g (h.of_galInd over), Multiset.mapAddMonoidHom_apply]
  change ofRoots _ (Multiset.map ι.toRingHom _) = _
  rw [Multiset.map_expandRoots,
    ofRoots_expand (w.inertiaDegOf_pos _) _ v.one_lt_q, FinPlace.q_pow_inertiaDegOf over]
  rfl

lemma ind_omit :
    ∃ (S : Finset (FinPlace K)) (T : Finset (FinPlace F)), ∀ v,
      (((X.galInd f).eulerData ι).omit S).localFinite v =
        ∏ w ∈ v.over f.base, ((X.eulerData ι).omit T).localFinite w := by
  classical
  obtain ⟨S,h⟩ := good_omit gi
  let T := S.biUnion fun v => v.over f.base
  refine ⟨S,T,fun v => ?_⟩
  have mem {w} (hw : w ∈ v.over f.base) : w ∈ T ↔ v ∈ S := by
    simp [T, (w.mem_over _ _).mp hw]
  rw [EulerData.localFinite_omit]
  split
  · exact (Finset.prod_eq_one fun w hw => by rw [EulerData.localFinite_omit, ite_eq_left ((mem hw).mpr ‹_›)]).symm
  · rw [ind_good r r' g gi (h v ‹_›)]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [EulerData.localFinite_omit, ite_eq_right (mt (mem hw).mp ‹_›)]


end OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders

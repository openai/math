module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.BMLibrary
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Closed
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Symbol

/-!
# Calibrating Chow homology on cycles
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k] [ChowField k]
local notation "p" => ringChar k

variable {X Y Z S T U : Space k}

variable {f : X ⟶ Y} {s : Set X.Pt} {t : Set Y.Pt}

/-- Point on its closure. -/
def closedPt (x : X.Pt) : (locus (closure {x})).Pt :=
  Classical.choose (show x ∈ Set.range (ptMap (locus.incl (closure {x}))) by
    rw [range_ptMap_onSet]
    exact subset_closure rfl)

omit [ChowField k] in
lemma closedPt_map (x : X.Pt) :
    ptMap (locus.incl _) (closedPt x) = x :=
  Classical.choose_spec (show x ∈ Set.range (ptMap (locus.incl (closure {x}))) by
    rw [range_ptMap_onSet]
    exact subset_closure rfl)

omit [ChowField k] in
lemma closedPt_ofPt (f : X ⟶ Y) (x : X.Pt) :
    ptMap (locus.ofPt f x) (closedPt x) = closedPt (ptMap f x) := by
  apply injective_ptMap (locus.incl _)
  rw [closedPt_map, ← ptMap_comp]
  change ptMap (locus.incl _ ≫ f) _ = _
  rw [ptMap_comp, closedPt_map]

/-- Restrict to reduced closed subsets. -/
def onRed (f : X ⟶ Y) (h : Set.MapsTo (ptMap f) s t) :
    (X.red s).space ⟶ (Y.red t).space :=
  (X.red s).restrict (Y.red t) f (map_mem_red f h)

variable [RedAPI k]

/-- Model of the locus. -/
def redModel [QP X] (hs : IsClosed s) : Model (locus s) :=
  ⟨_,RedAPI.qp hs, _, (PerfectEquiv.proj p _).comp (locus.perfect_redMap p s)⟩

lemma redModel_incl [QP X] (hs : IsClosed s) :
    ModelArrow (redModel hs) (.self X) (locus.incl s) (X.red s).ι := rfl

lemma redModel_map [QP X] [QP Y] (hs : IsClosed s) (ht : IsClosed t)
    (h : Set.MapsTo (ptMap f) s t) :
    ModelArrow (redModel hs) (redModel ht) (locus.map f h) (onRed f h) := rfl

section

variable [b : BM (Space k)] [ModelBM k]

def Normalized (x : X.Pt) (z : CH (locus (closure {x}))) : Prop :=
  (∃ M : Model (locus (closure {x})), z = M.symb (closedPt x)) ∧
    ∀ [QP X], z = (redModel isClosed_closure).symb (closedPt x)

variable (k) in
@[instance_reducible]
def calibrated : ChowBM k where
  toBM := b
  germ x := Classical.epsilon (Normalized x)

lemma calibrated_spec [ChowModelAPI k] [BMLaws (Space k)] [Good X] (x : X.Pt) :
    Normalized x ((calibrated k).germ x) := by
  apply Classical.epsilon_spec
  by_cases h : QP X
  · exact ⟨_,⟨redModel isClosed_closure,rfl⟩,fun [_] => rfl⟩
  · have := good_closed (isClosed_closure (s := {x}))
    obtain ⟨M⟩ := exists_model (locus (closure {x}))
    exact ⟨_,⟨M,rfl⟩,fun [t : QP X] => (h t).elim⟩

end

section
variable [ChowBM k] [ChowModelAPI k] [BMLaws (Space k)]

omit [ChowField k] [RedAPI k] in
lemma closedMap [Good Y] (hf : BProper f) : IsClosedMap (ptMap f) := by
  have := hf.rep.source
  exact hf.uc.isClosedMap

lemma incl_dim [Good X] (hs : IsClosed s) (x : (locus s).Pt) :
    iDim (ptMap (locus.incl s) x) = iDim x :=
  iDim_eq_of_dimCl (dimCl_of_closedEmbedding
    (.of_continuous_injective_isClosedMap (continuous_ptMap _) (injective_ptMap _)
      (closedMap (proper_closed hs))) x)

lemma closedPt_dim [Good X] (x : X.Pt) : iDim (closedPt x) = iDim x := by
  rw [← incl_dim isClosed_closure (closedPt x), closedPt_map]

variable [ModelBM k]

variable (k) in
class Calibrated : Prop where
  normal {X : Space k} [Good X] (x : X.Pt) : Normalized x (ChowBM.germ x)

variable [Calibrated k] [GSplitAPI k] [GLengthAPI k] [GPushAPI k] [GLengthPushAPI k]

section
variable [Refinement k]

lemma reps [Good X] (hs : IsClosed s) (i : ℤ) :
    (∀ w ∈ grade (locus s) i, ∃ z ∈ Cy.supported s, z ∈ Cy.graded X i ∧ Cy.rep s z = w) ∧
    (s ⊆ dimLE X i → ∀ z ∈ Cy.supported s, z ∈ Cy.graded X i → Cy.rep s z = 0 → z = 0) := by
  have := good_closed hs
  obtain ⟨M⟩ := exists_model (locus s)
  refine M.presentation _ (ptMap (locus.incl _)) s (range_ptMap_onSet s) (incl_dim hs) ?_ i
  intro y
  let x := ptMap (locus.incl _) y
  have h : closure {x} ⊆ s := closure_minimal (Set.singleton_subset_iff.mpr (locus.mem y)) hs
  have := good_closed (isClosed_closure (s := {x}))
  have e : ptMap (locus.sub h) (closedPt x) = y := by
    apply injective_ptMap (locus.incl _)
    rw [← ptMap_comp, locus.sub_incl, closedPt_map]
  obtain ⟨N,r⟩ := (Calibrated.normal x).1
  rw [Cy.rep_gen h, r]
  have b : BProper (locus.sub h) :=
    proper_locus_map (.id _) isClosed_closure _
  obtain ⟨a,p',g⟩ := N.push_pos M b (x := closedPt x)
    (by rw [e, closedPt_dim]; exact (incl_dim hs y).symm)
  rw [e] at g
  exact ⟨a,p',g⟩

lemma cycles [ProperCancel (Space k)] : CycleAPI k where
  bproper_locus := proper_closed
  closedMap := closedMap
  proper_of_test := proper_of_test
  t0 := t0
  dim_finite := dim_finite
  ptMap_le := ptMap_le
  split := ModelBM.split
  germ_grade := by
    intro X _ x
    have := good_closed (isClosed_closure (s := {x}))
    obtain ⟨M,e⟩ := (Calibrated.normal x).1
    simpa only [e, closedPt_dim] using M.symb_grade (closedPt x)
  rep_surj := fun hs _ _ hz => (reps hs _).1 _ hz
  rep_eq_zero := fun hs _ h _ hz hi => (reps hs _).2 h _ hz hi
  pos := by
    intro X Y _ _ f h x e
    obtain ⟨M,g⟩ := (Calibrated.normal x).1
    obtain ⟨N,j⟩ := (Calibrated.normal (ptMap f x)).1
    have := good_closed (isClosed_closure (s := {x}))
    have := good_closed (isClosed_closure (s := {ptMap f x}))
    have b : BProper (locus.ofPt f x) := proper_locus_map h isClosed_closure _
    rw [g,j, ← closedPt_ofPt]
    exact M.push_pos N b (by rw [closedPt_ofPt, closedPt_dim, closedPt_dim,e])

end

lemma qpPush [CycleAPI k] : QPPushAPI k := by
  constructor
  intro X Y _ _ f hf x
  have sx := isClosed_closure (s := {x})
  have sy := isClosed_closure (s := {ptMap f x})
  have := good_closed sx
  have := good_closed sy
  have := RedAPI.qp sx
  have := RedAPI.qp sy
  let h := locus.maps_closure f x
  let a := onRed f h
  have e : a ≫ (Y.red _).ι = (X.red _).ι ≫ f := rfl
  let z := (redModel sx).center (closedPt x)
  have u : ptMap (X.red _).ι z = x :=
    ((redModel_incl sx).center _).trans (by rw [closedPt_map, Model.center_self])
  have d := ptDegree_comp a (Y.red _).ι z
  erw [e, ptDegree_comp, u, ptDegree_mono, ptDegree_mono (Y.red _).ι, mul_one, one_mul] at d
  apply pushWeight_eq hf
  rw [(Calibrated.normal x).2, (Calibrated.normal (ptMap f x)).2, d, ← closedPt_ofPt]
  exact (redModel_map sx sy h).symb (proper_locus_map hf sx _) _

lemma τ_realize (X : Space k) [QP X] (c : Cy X) :
    τ (.self X) (G.realize X c) = Cy.classMap X c := by
  suffices (τ (.self X)).comp (G.realize X) = Cy.classMap X from
    LinearMap.congr_fun this c
  refine Cy.ext fun x => ?_
  · erw [LinearMap.comp_apply]
    have sx := isClosed_closure (s := {x})
    have := good_closed sx
    have := RedAPI.qp sx
    have e := (redModel_incl sx).symb (proper_closed sx) (closedPt x)
    change push _ _ = (ptDegree (X.red _).ι _ : ℚ) • _ at e
    erw [ptDegree_mono, Nat.cast_one, one_smul, closedPt_map,
      Model.symb, Model.symb, Model.center_self] at e
    rw [Cy.classMap_gen, cl, (Calibrated.normal x).2]
    exact e.symm

lemma self_rr (X : Space k) [QP X] : τ (.self X) = G.rr X :=
  (G.rr_eq _ (τ_realize X)).symm

lemma comparison : GComparison k where
  rr_realize X _ c := by rw [← self_rr]; exact τ_realize X c
  rr_bijective X _ := by rw [← self_rr]; exact ModelBM.bijective _
  rr_grade_iff := by
    intro X _ _ _
    rw [← self_rr]
    exact ModelBM.mem _

lemma nonempty_library [Refinement k] [ProperCancel (Space k)] : Nonempty (BMLibrary k) := by
  let : CycleAPI k := cycles
  exact ⟨{ laws := inferInstance
           model := inferInstance
           carrier := carrierAPI
           cycles := cycles
           qpPush := qpPush
           comparison := comparison
           self_τ := self_rr }⟩

end

variable (k)

lemma exists_library [Refinement k] [GSplitAPI k] [GLengthAPI k] [GPushAPI k] [GLengthPushAPI k]
    [b : BM (Space k)] [l : BMLaws (Space k)] [m : ModelBM k] [r : ChowModelAPI k]
    [c : ProperCancel (Space k)] :
    ∃ (_ : ChowBM k), Nonempty (BMLibrary k) := by
  refine ⟨calibrated k, ?_⟩
  let := calibrated k
  let : Calibrated k := ⟨calibrated_spec⟩
  exact nonempty_library

end ChowBuild
end OAI.NumberTheory.Langlands.AG

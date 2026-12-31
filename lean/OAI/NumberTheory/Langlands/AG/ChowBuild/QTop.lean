module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.BMLibrary
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Closed
public import OAI.NumberTheory.Langlands.AG.Rep

/-!
# Top degree generators
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

def Bounded (X : Space k) (i : ℤ) := ∀ x : X.Pt, iDim x ≤ i

structure Whole (X : Space k) (i : ℤ) : Prop where
  reduced : Reduced X
  generic : ∃ x : X.Pt, iDim x = i ∧ ∀ y, x ≤ y

lemma unit_coh (X : Space k) : (QC.unit X).CohOn Set.univ :=
  ⟨fun A _ => inferInstanceAs (Module.Finite A A), Set.subset_univ _⟩

lemma unit_mem (x : X.Pt) : x ∈ (QC.unit X).smallSupport := by
  induction x with
  | point _ x p =>
    obtain ⟨K,_,_,φ,_,e,_⟩ := (point_eq_iff_field x p x p).mp rfl
    exact ⟨K,inferInstance,inferInstance,X.map φ x,by rw [point_map,e],
      inferInstanceAs (Nontrivial K)⟩

variable {i : ℤ}

lemma Bounded.unit (h : Bounded X i) : (QC.unit X).CohOn (dimLE X i) :=
  (unit_coh X).mono (fun _ _ => h _)

variable [ChowBM k]

def topClass (X : Space k) (i : ℤ) : CH X := gradeProj (grade X) i (rrClass X)

variable [ChowField k] [BMLibrary k] [QP X] [QP Y]

lemma top_grade (X : Space k) [QP X] (i : ℤ) : topClass X i ∈ grade X i :=
  (CycleAPI.split X).proj_mem _ _

section
variable [GLengthAPI k]

omit [ChowField k] [ChowBM k] [BMLibrary k] in
lemma Whole.bound (h : Whole X i) : Bounded X i :=
  let ⟨_,e,g⟩ := h.generic
  fun _ => (iDim_le (GLengthAPI.dim_finite X) (g _)).trans_eq e

lemma Bounded.top_ne (h : Bounded X i) (he : ∃ x : X.Pt, iDim x = i) :
    topClass X i ≠ 0 := by
  obtain ⟨x,hx⟩ := he
  rw [topClass, rrClass, G.proj_rr_cl h.unit]
  intro e
  have z := Cy.classMap_inj (fun _ _ => h _) ((QC.unit X).cycle_graded i) (Submodule.zero_mem _)
    (e.trans (map_zero _).symm)
  have g := (h.unit.cycle_support x).mpr ⟨unit_mem x, hx⟩
  simp [z] at g

lemma Whole.top_ne (h : Whole X i) : topClass X i ≠ 0 :=
  h.bound.top_ne (h.generic.imp fun _ => And.left)

lemma Whole.span (h : Whole X i) {z : CH X} (hz : z ∈ grade X i) :
    ∃ a : ℚ, z = a • topClass X i := by
  obtain ⟨x,hx,g⟩ := h.generic
  have := CycleAPI.t0 X
  have gen {z : CH X} (hz : z ∈ grade X i) : ∃ a : ℚ, a • cl X x = z := by
    rw [ch_grade_span] at hz
    rw [← Submodule.mem_span_singleton]
    exact Submodule.span_mono (by
      rintro _ ⟨y,hy,rfl⟩
      have e : x = y := by
        by_contra ne
        exact (iDim_lt (CycleAPI.dim_finite X) ((g y).lt_of_ne ne)).ne (hy.trans hx.symm)
      subst y; exact rfl) hz
  obtain ⟨a,e⟩ := gen (top_grade X i)
  have ha : a ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at e
    exact h.top_ne e.symm
  obtain ⟨b,rfl⟩ := gen hz
  exact ⟨b * a⁻¹,by rw [← e, ← mul_smul,mul_assoc,inv_mul_cancel₀ ha,mul_one]⟩

end

variable [RedAPI k]

lemma from_whole [GPushAPI k] (x : X.Pt) :
    ∃ (T : Space k) (_ : QP T) (f : T ⟶ X), Proper f ∧ Whole T (iDim x) ∧
      push f (topClass T (iDim x)) = cl X x := by
  let T := (redPt x).space
  let f := (redPt x).ι
  have : QP T := RedAPI.qp isClosed_closure
  have hf : ClosedImm f := RedAPI.closed isClosed_closure
  have e : Set.range (ptMap f) = closure {x} := range_red _
  obtain ⟨y,hy⟩ := e.symm.subset (subset_closure (Set.mem_singleton x))
  have dy : iDim y = iDim x := by
    rw [← iDim_eq_of_dimCl (dimCl_of_closedEmbedding hf.pt y),hy]
  have hT : Whole T (iDim x) :=
    ⟨reduced_red _, y, dy, fun z => hf.pt.isInducing.specializes_iff.mp (by
      rw [hy, specializes_iff_mem_closure]
      exact e.subset ⟨z,rfl⟩)⟩
  have pf := hf.bproper.proper
  refine ⟨T,inferInstance,f,pf,hT,?_⟩
  have eg := G.rr_realize X (Cy.gen x)
  rw [G.realize_gen,← G.proj_rr,Cy.classMap_gen] at eg
  rw [topClass, (CycleAPI.split T).map_proj (CycleAPI.split X) (push f)
    (fun _ _ => push_grade hf.bproper), rrClass, ← rr_fwd pf, fwd,
    G.push_affine pf hf.affine (Set.mapsTo_univ ..) (unit_coh T)]
  exact eg

end ChowBuild
end OAI.NumberTheory.Langlands.AG

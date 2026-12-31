module

public import OAI.NumberTheory.Langlands.AG.FlatCycles
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.ChowSquare
public import OAI.NumberTheory.Langlands.AG.Cohomology
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.AG.QC.LocalFree

/-!
# Local detection after trivializing a line
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable [FlatCyclesAPI k]
variable {X Y : Space k}

lemma Cy.pull_cut_zero_degree [Good X] [Good Y] {d} {f : Y ⟶ X}
    (hf : BFlat f d) {α : A X} (ha : α.HasDegree 0) (z : Cy X) :
    pull f (cut α z) = cut (A.pull f α) (pull f z) := by
  induction z using Cy.inductionOn with
  | gen x =>
    have h := cut_interchange (IsPullback.id_vert f) ha hf.degree
      (gen_mem_graded.mpr (rfl : iDim x = _)) (by
        rw [carrier_gen, show ptMap (𝟙 X) ⁻¹' closure {x} = closure {x} by
          ext; simp only [Set.mem_preimage,ptMap_id],sub_zero]
        exact hf.dimLE_pre (dimLE_closurePt (CycleAPI.dim_finite X) x))
    rw [Op.base_id] at h
    exact h.symm
  | _ => simp [*]

lemma A.eval_zero_of_cover [Good X] {α : A X} (ha : α.HasDegree 0)
    (cover : ∀ x : X.Pt, ∃ (T : Space k) (f : T ⟶ X) (d : ℕ), BFlat f d ∧
      x ∈ Set.range (ptMap f) ∧ pull f α = 0) :
    α.eval = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨c,rfl⟩ := Cy.classMap_surjective X z
  have : Cy.cut α c = 0 := by
    ext x
    rw [Finsupp.zero_apply]
    by_contra hx
    obtain ⟨T,f,d,hf,⟨t,rfl⟩,e⟩ := cover x
    have := hf.rep.source
    have : t ∈ Cy.carrier (Cy.pull f (Cy.cut α c)) := by
      rw [Cy.carrier_pull hf]
      exact Cy.supported_carrier _ (Finsupp.mem_support_iff.mpr hx)
    rw [Cy.pull_cut_zero_degree hf ha,e,Cy.cut_zero] at this
    simp [Cy.carrier] at this
  rw [← Cy.classMap_cut, this,map_zero]
  rfl

lemma A.zero_line_test (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [ChowModelAPI k] (L : QC.Line X) {α : A X} (ha : α.HasDegree 0)
    (test : ∀ (T : Space k) (f : T ⟶ X), ((L.pull f).sheaf ≅ QC.unit T) → A.pull f α = 0) :
    α = 0 := by
  apply Op.ext_perf p
  intro S U _ u v g sq z
  have l : (pull u α).eval = 0 := by
    apply eval_zero_of_cover (ha.pull u)
    intro x
    obtain ⟨R,y,hy,e,⟨b⟩⟩ := (L.pull u).isLine.exists_chart_basis x
    rw [← range_ptMap_ofPoint] at e
    refine ⟨_,_,_,(show OpenImm (ofPoint y) from hy).bsmooth.flat,e,?_⟩
    rw [← pull_comp]
    apply test
    exact (QC.free_of_basis b).some ≪≫
      (QC.free_of_basis (E := QC.unit _) (x := y) (Module.Basis.singleton (Fin 1) R)).some.symm
  obtain ⟨_,a,b⟩ := sq.exists_lift u (𝟙 _) (by simp)
  rw [α.act_transport (.id_vert u) sq a b, ← Op.base_eval, Op.zero_act]
  change push _ ((pull u α).eval z) = _
  rw [l,LinearMap.zero_apply,map_zero]
  rfl

end OAI.NumberTheory.Langlands.AG

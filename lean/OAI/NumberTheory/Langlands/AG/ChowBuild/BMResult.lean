module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.BMLibrary
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Closed
public import OAI.NumberTheory.Langlands.AG.ChowBuild.RootTower
public import OAI.NumberTheory.Langlands.AG.FrCompare
public import OAI.NumberTheory.Langlands.AG.LengthPush
public import OAI.NumberTheory.Langlands.AG.GLocalization
import OAI.NumberTheory.Langlands.AG.ChowBuild.Cycles
import OAI.NumberTheory.Langlands.AG.ChowBuild.BM
import OAI.NumberTheory.Langlands.AG.G.Split
import OAI.NumberTheory.Langlands.AG.Exact

/-!
# Chow homology: composing the proofs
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

variable [RootGeoAPI k] [OrdinaryAPI k] [AffineLimitLaw]

lemma geometry [RedAPI k] : Geometry k where
  toRefinement := RT.refinement
  proper := OrdinaryAPI.proper
  closed := Nice.closed

variable [GPushAPI k]
section
variable [GSplitAPI k] [GRootAPI k] [GBasic k]

open Function

omit [OrdinaryAPI k] [AffineLimitLaw] in
private lemma root_push (X : Space k) [QP X] : Bijective (fwd (X.rootProjHom p)) := by
  have := RootGeoAPI.fts p X
  have h : Bijective (fwd (X.rootProjHom p) ∘ G.root p Set.univ) := by
    have e : (fwd (X.rootProjHom p) ∘ G.root p Set.univ) = G.fr (Set.univ : Set X.Pt) :=
      funext fun z => (G.fr_root p z).symm
    rw [e]
    exact G.fr_bijective X
  exact (Bijective.of_comp_iff _ ⟨h.1.of_comp, G.root_surjective_all p X⟩).mp h

attribute [local instance] RT.stage

omit [AffineLimitLaw] [RootGeoAPI k] [GRootAPI k] [GBasic k] [GSplitAPI k] in
private lemma comp_pe [QP X] [QP Y] [QP Z]
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : PerfectEquiv p f) (hg : PerfectEquiv p g) :
    ((fwd (f ≫ g)) : G.all X → G.all Z) = fwd g ∘ fwd f :=
  funext (fwd_comp (OrdinaryAPI.proper (pe_uc hf)) (OrdinaryAPI.proper (pe_uc hg)))

omit [AffineLimitLaw] in
private lemma transition (X : Space k) [QP X] {i j : ℕ} (h : i ≤ j) :
    Bijective (fwd (X.rootMap p h)) := by
  induction h with
  | refl =>
    rw [rootMap_refl]
    simpa only [show ((fwd (𝟙 (X.rootStage p i))) : G.all _ → G.all _) = id from
      funext fwd_id] using (bijective_id (α := G.all (X.rootStage p i)))
  | @step j h ih =>
    have pe : PerfectEquiv p (X.rootStep p j) := OrdinaryAPI.root_pe p _
    rw [rootMap_step _ _ h, comp_pe pe (RT.rootMap_pe X h)]
    exact ih.comp (root_push (X.rootStage p j))

private lemma aux [QP X] [QP Y] {f : X ⟶ Y} (hf : PerfectEquiv p f) :
    ∃ (Z : Space k) (_ : QP Z) (g : Z ⟶ X),
      PerfectEquiv p g ∧ Bijective (fwd f ∘ fwd g) := by
  obtain ⟨i,g,e⟩ := RT.factors hf
  have hg : PerfectEquiv p g := PerfectEquiv.of_comp_right
    (by rw [e]; exact RT.rootMap_pe Y _) hf
  refine ⟨_,inferInstance,g,hg,?_⟩
  rw [← comp_pe hg hf, e]
  exact transition Y _

lemma gModelAPI [HigherAPI] [QC.RootEfface k] [GFrAPI k] : GModelAPI k where
  bijective hf := by
    obtain ⟨_,_,_,hg,e⟩ := aux hf
    obtain ⟨_,_,_,-,e'⟩ := aux hg
    exact (Bijective.of_comp_iff _ ⟨e.1.of_comp,e'.2.of_comp⟩).mp e
  fwd_grade hf := by
    intro _ _ hx
    rw [G.mem_eig] at *
    rw [fwd, G.fr_push p (t := Set.univ) hf (fun _ _ => trivial), hx,map_smul]

end

variable (k) [HigherAPI] [QC.RootEfface k] [RedAPI k] [GLocalization k] [GLengthPushAPI k]

/-- Building Chow homology from ordinary geometry, coherent
cohomology and G localization. -/
theorem exists_bm : ∃ (_ : ChowBM k), Nonempty (BMLibrary k) := by
  have : Geometry k := geometry
  have := gBasic k
  have := rootAPI k
  have := G.frAPI k p
  have : GSplitAPI k := G.splitAPI_of_char (Fact.out («p» := Nat.Prime p)).one_lt
  have : GModelAPI k := gModelAPI
  obtain ⟨_,_,_,_,⟨_⟩⟩ := Descent.result k
  exact exists_library k

end ChowBuild
end OAI.NumberTheory.Langlands.AG

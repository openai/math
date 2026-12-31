module

public import OAI.NumberTheory.Langlands.BinaryDiagramInvolution
public import OAI.NumberTheory.Langlands.BZ.LowerAssociation
public import OAI.NumberTheory.Langlands.BZ.BasicTheory
public import OAI.NumberTheory.Langlands.BZ.Heterogeneous
import OAI.NumberTheory.Langlands.TwistBasic
import OAI.NumberTheory.Langlands.BZ.ParabolicRule
import OAI.NumberTheory.Langlands.BZ.ProductList

/-!
# Diagram involution, product reversal and GK
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands

open MGL

variable {K : Type} [NontriviallyNormedField K] {a b n : ℕ}

/-- Reversed Levi map by diagram on each factor. -/
def diagram₂ : (MGL a K × MGL b K) →ₜ* (MGL b K × MGL a K) :=
  (diagramₜ.comp (.snd _ _)).prod (diagramₜ.comp (.fst _ _))

lemma diagram₂_apply (m : MGL a K × MGL b K) :
    diagram₂ m = (diagram m.2, diagram m.1) := rfl

lemma surjective_diagram₂ :
    Function.Surjective (diagram₂ (K := K) (a := a) (b := b)) :=
  fun m => ⟨diagram₂ m, by simp [diagram₂_apply, diagram_diagram]⟩

lemma surjective_diagramₜ : Function.Surjective (diagramₜ (n := n) (R := K)) :=
  diagram.surjective

def diagramOuter (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) :
    ((π.outer τ).pull diagram₂).Iso ((τ.pull diagramₜ).outer (π.pull diagramₜ)) :=
  ⟨TensorProduct.comm ℂ _ _, fun m v =>
    (TensorProduct.map_comm (τ.ρ (diagram m.1)) (π.ρ (diagram m.2)) v).symm⟩

private def diagEquiv : MGL n K ≃ₜ* MGL n K where
  toFun := diagram
  invFun := diagram
  left_inv := diagram_diagram
  right_inv := diagram_diagram
  map_mul' := map_mul _
  continuous_toFun := diagramₜ.continuous
  continuous_invFun := diagramₜ.continuous

variable [LocalFld K]

lemma deltaHalf_diagram₂ (m : MGL a K × MGL b K) :
    deltaHalf (diagram₂ m) = deltaHalf m := by
  have e :
      deltaHalf (diagram m.1, diagram m.2) = (deltaHalf m)⁻¹ := by
    rw [deltaHalf_apply, deltaHalf_apply]
    simp only [det_diagram, map_inv]
    exact (mul_inv ..).symm
  rw [diagram₂_apply, deltaHalf_swap (diagram m.1, diagram m.2), e, inv_inv]

private lemma compat_diagram (h : a + b = n) (h' : b + a = n) :
    BlockCompat (K := K) h h' diagEquiv diagram₂ where
  surj := surjective_diagram₂
  block := diagram_block₂ h
  unip u := by
    change diagram u ∈ _ ↔ _
    refine ⟨fun hu => ?_, diagram_mem_unipotent₂ h⟩
    have := diagram_mem_unipotent₂ h' hu
    rwa [diagram_diagram] at this
  delta := deltaHalf_diagram₂

variable [IsUltrametricDist K]

lemma diagram_jacquet (h : a + b = n) (h' : b + a = n) (π : SmRep (MGL n K)) :
    (jacquet _ _ h (π.pull diagramₜ)).IsIso ((jacquet _ _ h' π).pull diagram₂) :=
  (compat_diagram h h').jacquet_pull π

section Products

variable (h : a + b = n) (h' : b + a = n)
variable (π : SmRep (MGL a K)) (τ : SmRep (MGL b K))

lemma diagram_ind (σ : SmRep (MGL a K × MGL b K)) :
    ((ind _ _ h σ).pull diagramₜ).IsIso (ind _ _ h' (σ.pull diagram₂)) :=
  (compat_diagram h' h).pull_ind σ

lemma exists_diagram_prodAt :
    ∃ f : ((prodAt h π τ).pull diagramₜ).Iso
        (prodAt h' (τ.pull diagramₜ) (π.pull diagramₜ)),
      ∀ g v, prodEval h' _ _ g (f v) =
        TensorProduct.comm ℂ π.V τ.V (prodEval h π τ (diagram g) v) :=
  (compat_diagram h' h).exists_pull_ind (diagramOuter π τ)

lemma diagram_prodAt :
    ((prodAt h π τ).pull diagramₜ).IsIso (prodAt h' (τ.pull diagramₜ) (π.pull diagramₜ)) := by
  obtain ⟨f, _⟩ := exists_diagram_prodAt h h' π τ
  exact ⟨f⟩

lemma exists_diagram_lowerProdAt :
    ∃ f : ((lowerProdAt h π τ).pull diagramₜ).Iso
        (lowerProdAt h' (τ.pull diagramₜ) (π.pull diagramₜ)),
      ∀ g v, lowerEval h' _ _ g (f v) =
        TensorProduct.comm ℂ π.V τ.V (lowerEval h π τ (diagram g) v) := by
  obtain ⟨f, hf⟩ := exists_diagram_prodAt h' h τ π
  refine ⟨f, fun g v => ?_⟩
  rw [lowerEval_eq, lowerEval_eq, hf, map_mul, diagram_swap₂]
  rfl

end Products

omit [LocalFld K] [IsUltrametricDist K] in
lemma HEmbeds.pull_diagram {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
    (hp : HEmbeds π τ) :
    HEmbeds (π.pull diagramₜ) (τ.pull diagramₜ) := by
  have hab := hp.rank
  subst b
  obtain ⟨f, hf⟩ := hp.same
  exact .mk (f.pull _) hf

variable [GK.Theory] [BasicTheory K]

lemma Irr.rep_dual_diagram (x : Irr K) : x.dual.rep.IsIso (x.rep.pull diagramₜ) :=
  x.rep_dual.trans ((GK.Theory.dual_isIso x.irred x.admissible).trans (theta_diagram x.rep))

lemma Irr.Embeds.diagram {x : Irr K} {π : SmRep (MGL n K)} (hp : x.Embeds π) :
    x.dual.Embeds (π.pull diagramₜ) :=
  (HIso.of_isIso x.rep_dual_diagram).embeds.trans hp.hEmbeds.pull_diagram

variable [LowerAssociation K]

lemma diagram_induce (l : List (Irr K)) :
    HIso ((induce l).pull diagramₜ) (induce (l.map Irr.dual).reverse) := by
  induction l with
  | nil => exact iso_unit ((SmRep.irred_trivial _).pull surjective_diagramₜ)
  | cons x l ih =>
    rw [List.map_cons, List.reverse_cons]
    exact (HIso.of_isIso (diagram_prodAt rfl (Nat.add_comm ..) x.rep (induce l))).trans
      ((ih.prodAt _ rfl (.of_isIso x.rep_dual_diagram.symm)).trans (induce_snoc ..).symm)

lemma Irr.Embeds.diagram_induce {x : Irr K} {l : List (Irr K)}
    (hp : x.Embeds (induce l)) :
    x.dual.Embeds (induce (l.map Irr.dual).reverse) :=
  hp.diagram.htrans (_root_.OAI.NumberTheory.Langlands.BZ.diagram_induce l).embeds

end OAI.NumberTheory.Langlands.BZ

module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PeriodQuotient
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.Homotopy.Lifting
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Eff.DNF
import OAI.AlgebraicGeometry.ZilberPink.AG.Morph

/-!
# Finite generation of the deck group

Standard overlap argument and the good cover theorem of the
OAI.NumberTheory.Transcendence project.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure

open Set Filter _root_.Topology OAI.NumberTheory.Transcendence Geo AG

section

variable {Γ D X : Type} [Group Γ] [TopologicalSpace D] [ConnectedSpace D]
variable [MulAction Γ D] [TopologicalSpace X]
variable {p : D → X} (cover : IsCoveringMap p) (surj : Function.Surjective p)
variable (fiber : ∀ x y, p x = p y ↔ ∃ g : Γ, g • x = y)
variable (free : ∀ (g h : Γ) (x : D), g • x = h • x → g = h)
variable (cont : ∀ g : Γ, Continuous (fun x : D => g • x))

include cover surj fiber free cont

theorem deck_fg [SACoord X] [SASpace univ X] [SATopology] : Group.FG Γ := by
  have := (SASpace.bettiRegular univ X).slc
  obtain ⟨n,U,h⟩ := SATopology.exists_good_cover univ X
  have sec (i) : ∃ f : C(U i,D), ∀ x, p (f x) = x.val := by
    rcases isEmpty_or_nonempty (U i) with e|⟨⟨x⟩⟩
    · exact ⟨.const _ Classical.ofNonempty,fun x => isEmptyElim x⟩
    have := (h.contractible i ⟨_,x.property⟩).space
    have := (h.isOpen i).locallyPathConnectedSpace
    obtain ⟨d,hd⟩ := surj x.val
    obtain ⟨f,⟨-,hf⟩,-⟩ := cover.existsUnique_continuousMap_lifts
      ⟨_,continuous_subtype_val⟩ x d hd
    exact ⟨f,congrFun hf⟩
  choose f hf using sec
  have proj (i) (g : Γ) (x) : p (g • f i x) = x.val :=
    ((fiber ..).mpr ⟨g,rfl⟩).symm.trans (hf _ _)
  have shift (i j) : ∃ g : Γ, ∀ x : ↥(U i ∩ U j),
      g • f i ⟨x.val,x.property.1⟩ = f j ⟨x.val,x.property.2⟩ := by
    rcases isEmpty_or_nonempty ↥(U i ∩ U j) with e|⟨⟨x⟩⟩
    · exact ⟨1,fun x => isEmptyElim x⟩
    have hc := h.good {i,j} (by simp)
    rw [show (⋂ a ∈ ({i,j} : Finset _), U a) = U i ∩ U j by ext; simp] at hc
    have := (hc ⟨_,x.property⟩).space
    obtain ⟨g,hg⟩ := (fiber (f i ⟨_,x.property.1⟩) (f j ⟨_,x.property.2⟩)).mp (by rw [hf,hf])
    refine ⟨g, congrFun (cover.eq_of_comp_eq ?_ ?_ ?_ x hg)⟩
    · exact (cont g).comp ((f i).continuous.comp (continuous_subtype_val.subtype_mk _))
    · exact (f j).continuous.comp (continuous_subtype_val.subtype_mk _)
    · funext y; simp only [Function.comp_apply,proj,hf]
  choose t ht using shift
  have spl (d) : ∃ (i : Fin n) (g : Γ) (x : U i), g • f i x = d := by
    obtain ⟨i,hi⟩ := h.cover (p d)
    obtain ⟨g,hg⟩ := (fiber (f i ⟨_,hi⟩) d).mp (hf ..)
    exact ⟨_,_,_,hg⟩
  choose I g F eq using spl
  let H := Subgroup.closure (range (Function.uncurry t))
  let a (d) : Γ ⧸ H := g d
  have rule (i) (b : Γ) (x : U i) (d) (e : b • f i x = d) : a d = b := by
    have r : x.val = (F d).val := by rw [← proj i b x,← proj _ (g d) (F d),eq,e]
    have m : t i (I d) • f i x = f (I d) (F d) :=
      (ht i (I d) ⟨_,x.property,r.symm ▸ (F d).property⟩).trans
        (congrArg _ (Subtype.ext r))
    have he : g d * t i (I d) = b := free _ _ (f i x) (by rw [mul_smul,m,eq,e])
    apply QuotientGroup.eq.mpr
    rw [← he, inv_mul_cancel_left]
    exact Subgroup.subset_closure ⟨(i,I d),rfl⟩
  have lc : IsLocallyConstant a := by
    intro S
    refine isOpen_iff_mem_nhds.mpr fun d hd => ?_
    have open₁ : IsOpenEmbedding (fun x => g d • f (I d) x) :=
      cover.isLocalHomeomorph.isOpenEmbedding_of_comp
        (by rw [Function.comp_def,funext (proj _ (g d))]; exact (h.isOpen _).isOpenEmbedding_subtypeVal)
        ((cont _).comp (f _).continuous)
    refine mem_of_superset (open₁.isOpen_range.mem_nhds ⟨_,eq d⟩) ?_
    rintro d' ⟨x,e⟩
    rw [mem_preimage,rule _ _ x d' e]
    exact hd
  refine Group.fg_iff.mpr ⟨_,?_,finite_range (Function.uncurry t)⟩
  refine top_unique fun b _ => ?_
  let d : D := Classical.ofNonempty
  have ea : ((1 : Γ) : Γ ⧸ H) = b :=
    (rule _ 1 (F d) _ rfl).symm.trans
      ((lc.apply_eq_of_preconnectedSpace ..).trans (rule _ b (F d) _ rfl))
  simpa using QuotientGroup.eq.mp ea

end

open PurePeriod

/-- A venue has finitely generated deck group. -/
public lemma fg {s : PureDomain} (V : PeriodQuotient s) : Group.FG V.Γ := by
  -- We combine the results from the earlier period proofs.
  have := Effective.EffQE.assemblyStep
  have := Effective.DNF.assemblyStepQE
  have := SATopology.assemblyStep
  refine deck_fg (V.cover.homeomorph_comp (pointsHomeo V.X))
    ((pointsHomeo V.X).surjective.comp V.surj) ?_ ?_ ?_
  · intro x y
    rw [Function.comp_apply, Function.comp_apply, (pointsHomeo _).injective.eq_iff,V.fiber]
    exact ⟨by rintro ⟨g,hg,e⟩; exact ⟨⟨g,hg⟩,e⟩, by rintro ⟨g,e⟩; exact ⟨_,g.property,e⟩⟩
  · intro g h x e
    change g.val • x = h.val • x at e
    rw [← inv_mul_eq_one]
    exact Subtype.ext (V.free _ (V.Γ.mul_mem (V.Γ.inv_mem g.property) h.property) x
      (by rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul, ← e, inv_smul_smul]))
  · intro g
    exact continuous_iff_continuousAt.mpr fun x => (s.hol _ x).continuousAt

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure

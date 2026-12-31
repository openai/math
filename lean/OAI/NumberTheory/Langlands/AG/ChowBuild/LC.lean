module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.CTip
public import OAI.NumberTheory.Langlands.AG.LineCycle
public import OAI.NumberTheory.Langlands.AG.ExactAPI
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.Untwist
public import OAI.NumberTheory.Langlands.AG.QC.Abelian
public import OAI.NumberTheory.Langlands.AG.QC.DenseTest
public import OAI.NumberTheory.Langlands.AG.PushAffine
public import OAI.NumberTheory.Langlands.AG.QC.TensorIso

/-!
# Euler cut calibration by lengths
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

open QC

variable [QP X]
variable (L : Line X) (a : L.sheaf.Sec)
variable {M N : QC X} {b : M.tensor L.sheaf ⟶ N}

lemma support_quo (h : SEPair (a.right M) b) :
    a.zeroSet ∩ M.smallSupport ⊆ N.smallSupport := by
  have := h.epi_g
  have e := h.toExactPair.g_desc _ (cokernel.condition _)
  intro x
  induction x using Pt.inductionField with
  | point K x =>
    rw [Set.mem_inter_iff,a.zeroSet_field,M.smallSupport_field,N.smallSupport_field]
    rintro ⟨ha,hm⟩
    obtain ⟨r⟩ := Line.Frame.nonempty L x
    obtain ⟨m,hne⟩ := exists_ne (0 : M.obj x)
    let w := (r.untwistL M).symm m
    refine ⟨b.app x w,0,fun he => ?_⟩
    obtain ⟨v,hv⟩ := (exact_cokernel_app (a.right M) x w).mp (by
      rw [← e,QC.comp_app,he,Hom.app_zero])
    apply hne
    rw [← (r.untwistL M).apply_symm_apply m]
    change (r.untwistL M) w = 0
    rw [← hv,Sec.right_app, ha, TensorProduct.tmul_zero,map_zero]

lemma mono_point [RedAPI k] (x : X.Pt) (hx : x ∉ a.zeroSet) :
    Mono (a.right (pointSheaf x)) := by
  constructor
  intro F f g e
  let i := (redPt x).ι
  have hi : ClosedImm i := RedAPI.closed isClosed_closure
  let := hi.affine.hasPush
  obtain ⟨t,ht,w⟩ := redPt_whole x
  have htd : Dense ({t} : Set _) := by
    intro u
    apply specializes_iff_mem_closure.mp
    apply hi.pt.isInducing.specializes_iff.mp
    rw [ht, specializes_iff_mem_closure]
    exact (range_red (closure {x})).subset ⟨u,rfl⟩
  apply ((pullPushAdj i).homEquiv F (QC.unit _)).symm.injective
  erw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit]
  refine hom_ext_dense w.reduced (Line.one _).isLine.isBundle (htd.mono ?_)
  rintro t' rfl
  induction t' using Pt.inductionField with
  | point K y =>
    refine ⟨_,y,⊥,rfl,fun m => ?_⟩
    let z := i.app y
    suffices f.app z m = g.app z m by exact congrArg (_ : _ → _) this
    obtain ⟨r⟩ := Line.Frame.nonempty L z
    have hn : r.coeff (a.eval z) ≠ 0 := by
      intro he
      rw [ptMap_point] at ht
      exact hx (ht ▸ a.mem_zeroSet (r.coeff_injective (he.trans r.coeff_zero.symm)) ⊥)
    exact smul_right_injective _ hn (congrArg (fun f => r.untwist (Hom.app f z m)) e)


omit [QP X] in
lemma ses_right {b : L.sheaf ⟶ N} (h : SEPair a.hom b) :
    SEPair (a.right (unit X)) ((tensorLid _).hom ≫ b) := by
  refine h.of_iso (.refl _) (tensorLid _).symm (.refl _) ?_ ?_
  · rw [← cancel_mono (tensorLid _).hom,Iso.refl_hom,Category.id_comp,
      Category.assoc,Iso.symm_hom,Iso.inv_hom_id,Category.comp_id]
    exact QC.hom_ext (fun _ _ _ => rfl)
  · rw [Iso.symm_hom, Iso.refl_hom,Category.comp_id]
    exact Iso.inv_hom_id_assoc _ _

open GLengthAPI
variable {i : ℤ} [GLengthAPI k]

lemma quotient_dim (hm : M.CohOn (dimLE X i)) (hn : N.IsFinite)
    (h : SEPair (a.right M) b) :
    a.zeroSet ∩ M.smallSupport ⊆ dimLE X (i-1) := by
  intro x hx
  rw [mem_dimLE]
  have hd : iDim x ≤ i := hm.support hx.2
  by_contra! hd'
  have : N.stalkLength x = 0 := by
    obtain ⟨r⟩ := Line.Frame.nonempty L (stalkPoint x)
    refine le_antisymm (ENat.addLECancellable_of_ne_top (hm.length_ne_top (x := x) (by omega)) ?_) bot_le
    rw [← length_ses h,add_zero]
    exact (r.untwistL M).length_eq.le
  exact (length_zero hn x).mp this (support_quo L a h hx)

variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)] [QOps k] [HomogeneousSeeds (Space k)]
variable [ChowCharge k] [MatchCharge k] [Orientation k] [KLeadAPI k] [AmpleAPI]
variable [GLengthPushAPI k] [GPushAPI k] [CapProjectionAPI k] [FlatAPI k]
variable [TotalChowAPI k] [RedAPI k] [CapBundleAPI k]

lemma eCut_ses (hm : M.CohOn (dimLE X i)) (h : SEPair (a.right M) b) :
    Cy.eCut a (M.cycle i) = N.cycle (i-1) := by
  have hc : M.CohOn M.smallSupport := ⟨hm.finite,.rfl⟩
  obtain ⟨hn,e⟩ := CapBundleAPI.cap_kosz L a .rfl .rfl hc h
  have hd := quotient_dim L a hm hn.finite h
  rw [← tip_cl hm.support hc, eCut_tip L a hm.finite.isClosed_smallSupport hm.support hd,
    e,tip_cl hd hn]

theorem lineCycleAPI : LineCycleAPI k where
  eCut_cycle he s _ _ _ _ hm h := eCut_ses ⟨_,he⟩ s hm h
  eCut_unit he s _ b _ hx h := by
    apply eCut_ses (b := (tensorLid _).hom ≫ b) ⟨_,he⟩ _ (Bounded.unit hx)
    exact ses_right ⟨_,he⟩ s h
  point_quo he s x hx := by
    have : Mono (s.right (pointSheaf x)) := mono_point ⟨_,he⟩ s x hx
    exact ⟨_,_,.cokernel _⟩

end ChowBuild
end OAI.NumberTheory.Langlands.AG

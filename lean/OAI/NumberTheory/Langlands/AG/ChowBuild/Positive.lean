module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.LC
public import OAI.NumberTheory.Langlands.AG.ChowBuild.TowerHomeo
public import OAI.NumberTheory.Langlands.AG.Principal
public import OAI.NumberTheory.Langlands.LocalClear

/-!
# Positivity of line cuts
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

lemma principal_cut_line [QP X] [GLengthAPI k] (L : Line X) (a : L.sheaf.Sec)
    {x y : X.Pt} (hx : x ∉ a.zeroSet) (hy : y ∈ a.zeroSet) (h : x ≤ y) :
    ∃ z ∈ a.zeroSet, x ≤ z ∧ z ≤ y ∧ iDim z = iDim x - 1 := by
  obtain ⟨⟨_,t,ht⟩,htag,⟨e⟩⟩ := framed_chart L y
  obtain ⟨z,hz,xz,zy,r⟩ := (QP.finiteType X).locallyFiniteType.cut h hx hy ht htag
    (e.coeff (a.eval t)) (fun p => by rw [a.zeroSet_eq,Set.mem_compl_iff,
      a.point_mem_nonvanishing_frame e,not_not])
  refine ⟨z,hz,xz,zy,?_⟩
  rw [iDim,iDim,r,ENat.toNat_add (dimCl_ne_top_of_dim (GLengthAPI.dim_finite X) z)
    (by simp), ENat.toNat_one]
  omega

variable [ChowBM k] [Biv (Space k)] [Orientation k]

def Clear {M : QC X} (a : M.Sec) (x : X.Pt) : Prop :=
  ∀ y, 0 ≤ Cy.eCut a (Cy.gen x) y ∧ (x ≤ y → y ∈ a.zeroSet →
    ∃ z ≤ y, 0 < Cy.eCut a (Cy.gen x) z)

open GLengthAPI

lemma Clear.qp [QP X] [LineCycleAPI k] [GLengthAPI k] [CapBundleAPI k]
    (L : Line X) (a : L.sheaf.Sec) {x : X.Pt} (hx : x ∉ a.zeroSet) : Clear a x := by
  obtain ⟨N,b,h⟩ := LineCycleAPI.point_quo L.isLine hx
  have hm := point_coh x
  have hc : (pointSheaf x).CohOn (pointSheaf x).smallSupport := ⟨hm.finite,.rfl⟩
  obtain ⟨hn,-⟩ := CapBundleAPI.cap_kosz L a .rfl .rfl hc h
  have hd := quotient_dim L a (G.point_cohDim le_rfl) hn.finite h
  unfold Clear
  rw [eCut_point L.isLine a h]
  intro y
  refine ⟨N.cycle_nonneg _ _,fun hy yt => ?_⟩
  obtain ⟨z,zt,xz,zy,dz⟩ := principal_cut_line L a hx yt hy
  have xs : x ∈ (pointSheaf x).smallSupport := by
    by_contra he
    have := (length_zero hm.finite x).mpr he
    rw [point_length] at this
    exact one_ne_zero this
  have zs := Specializes.mem_closed xz hm.finite.isClosed_smallSupport xs
  exact ⟨z,zy,(N.cycle_nonneg _ z).lt_of_ne' (Finsupp.mem_support_iff.mp
    (((hn.mono hd).cycle_support z).mpr ⟨support_quo L a h ⟨zt,zs⟩,dz⟩))⟩

variable [FlatAPI k] [TotalChowAPI k] [CycleAPI k] [Good X]

lemma clear_pull [Good Y] (L : Line Y) (a : L.sheaf.Sec) {f : X ⟶ Y}
    (hf : BProper f) (hi : IsHomeomorph (ptMap f))
    {x : X.Pt} (hx : x ∉ (a.pull f).zeroSet) :
    Clear (a.pull f) x ↔ Clear a (ptMap f x) := by
  have hz := Cy.gen_mem_graded.mpr (Eq.refl (iDim x))
  have e := Cy.eCut_push hf L.isLine a hz ((Cy.regular_gen.mpr hx).dimLE hz)
  rw [Cy.push_gen,map_smul] at e
  have hw y := pushWeight_pos hf (iDim_eq_of_dimCl
    (dimCl_of_closedEmbedding (hf.embedding_of_injective hi.injective) y))
  have c y : pushWeight f x * Cy.eCut a (Cy.gen (ptMap f x)) (ptMap f y) =
      pushWeight f y * Cy.eCut (a.pull f) (Cy.gen x) y := by
    rw [← Cy.push_apply hi.injective,← e]
    rfl
  have le (x y : X.Pt) : ptMap f x ≤ ptMap f y ↔ x ≤ y :=
    hi.isInducing.specializes_iff
  unfold Clear
  conv_rhs =>
    rw [hi.surjective.forall]
  refine forall_congr' fun y => ?_
  rw [le,a.zeroSet_pull,Set.mem_preimage,
    ← mul_nonneg_iff_of_pos_left (hw y),← c,mul_nonneg_iff_of_pos_left (hw x)]
  conv_rhs =>
    rhs; rhs; rhs
    rw [hi.surjective.exists]
  apply and_congr_right
  intro _
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  refine exists_congr fun z => ?_
  rw [le,← mul_pos_iff_of_pos_left (hw z),← c,mul_pos_iff_of_pos_left (hw x)]

variable [LineCycleAPI k] [GLengthAPI k] [CapBundleAPI k]
variable [EulerOnAPI k] [ChowModelAPI k]

lemma Clear.from (L : Line X) (a : L.sheaf.Sec) {x} (hx : x ∉ a.zeroSet)
    [QP Y] (M : Line Y) (b : M.sheaf.Sec) (f : X ⟶ Y)
    (hf : BProper f) (hi : IsHomeomorph (ptMap f))
    (e : (pull f).obj M.sheaf ≅ L.sheaf) (he : (b.pull f).map e.hom = a) :
    Clear a x := by
  subst a
  rw [(b.pull f).zeroSet_iso] at hx
  have hz := Cy.gen_mem_graded.mpr (Eq.refl (iDim x))
  unfold Clear
  rw [Cy.eCut_iso e (M.isLine.pull _) L.isLine _ hz ((Cy.regular_gen.mpr hx).dimLE hz),
    (b.pull f).zeroSet_iso]
  apply (clear_pull M b hf hi hx).mpr
  exact Clear.qp M b (by rwa [b.zeroSet_pull] at hx)

variable [ChowField k] [OrdinaryAPI k] [RootGeoAPI k] [AffineLimitLaw]

omit [OrdinaryAPI k] [RootGeoAPI k] in
lemma Clear.tower (t : Tower X) (L : Line X) (a : L.sheaf.Sec) {x} (hx : x ∉ a.zeroSet) :
    Clear a x := by
  obtain ⟨i,M,hm,⟨e⟩⟩ := t.limit.law.lift_bundle_rank L.isLine
  obtain ⟨j,h,b,hb⟩ := t.limit.law.lift_sec (a.map e.inv)
  exact Clear.from L a hx ⟨_, hm.pull (t.sys.map h)⟩ b _
    (bequiv_of_model (t.pe j)).proper (t.pe j).isHomeomorph
    (pullEq (t.limit.comm h) M ≪≫ e)
    (by erw [Iso.trans_hom,Sec.map_comp,← b.res_eq,hb,← Sec.map_comp,e.inv_hom_id,Sec.map_id])

lemma Clear.good (L : Line X) (a : L.sheaf.Sec) {x} (hx : x ∉ a.zeroSet) :
    Clear a x := by
  obtain ⟨Y,_,f,hf⟩ := good_model (ringChar k) X
  obtain ⟨x,rfl⟩ := hf.isHomeomorph.surjective x
  have h : x ∉ (a.pull f).zeroSet := by rw [a.zeroSet_pull]; exact hx
  exact (clear_pull L a (bequiv_of_model hf).proper hf.isHomeomorph h).mp
    (Clear.tower (twist Y) (L.pull f) _ h)

theorem lineCutAPI : LineCutAPI k where
  positive he a x h := by
    have g := Clear.good ⟨_,he⟩ a h
    have s := Cy.carrier_eCut he a (Cy.gen x)
    rw [Cy.carrier_gen] at s
    refine ⟨fun y => (g y).1,s.antisymm ?_⟩
    rintro y ⟨hy,yt⟩
    obtain ⟨z,zy,hz⟩ := (g y).2 (pt_le_iff.mpr hy) yt
    exact Set.mem_iUnion₂.mpr ⟨z,Finsupp.mem_support_iff.mpr hz.ne',pt_le_iff.mp zy⟩

end ChowBuild
end OAI.NumberTheory.Langlands.AG

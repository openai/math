module

public import OAI.NumberTheory.Langlands.AG.ChowRat.ChowVouch
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.FrRoot
public import OAI.NumberTheory.Langlands.AG.CapBundle
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.ChowBuild.LC
import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.QC.FrameFlat
import OAI.NumberTheory.Langlands.AG.QC.MatSmooth
import OAI.NumberTheory.Langlands.AG.Section

/-!
# Calibration wrapper proof
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace ChowRat

open Langlands

open Space ProjLine

variable {k : Type} [Field k]
variable {X Z : Space k} [QP X] [QP Z]
variable {i : Z ⟶ X} {s : Set X.Pt}

lemma dev_eq [GPushAPI k] (hi : ClosedImm i) (e : Set.range (ptMap i) = s) (x : G s) :
    G.push i _ s (dev i x) = x :=
  Classical.epsilon_spec ((G.closed_devissage hi ((Set.image_univ).trans e)).2 x)

lemma lengths [GLengthAPI k] {M : QC X} {d} (h : M.CohOn (dimLE X d)) :
    Lengths M d (M.cycle d) :=
  ⟨M.cycle_graded d,fun _ hx => ⟨h.length_ne_top hx,h.cycle_apply hx⟩⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]
variable [FlatAPI k] [QPFlatAPI k] [ChowPointAPI k]

theorem anchor [ProjLineAPI k] [EulerAPI k] [CycleRelAPI k] [QPPushAPI k] [QPCycleAPI k]
    [FlatCyclesAPI k] [LineCycleAPI k] [GLengthAPI k] [AmpleAPI] [CapBundleAPI k] :
    Anchor k where
  stalk := isStalk
  point x :=
    let h : ClosedImm (redPt x).ι := closedImm_red isClosed_closure
    ⟨h,h.affine.hasPush⟩
  split := CycleAPI.split
  image X _ d := le_antisymm (by rintro _ ⟨_,hz,rfl⟩; exact Cy.classMap_grade hz)
    (fun _ h => Cy.classMap_surj h)
  kernel hz := by
    refine (and_iff_right hz).symm.trans ?_
    rw [← Cy.rational_iff, Cy.mem_rational]
    rfl
  proper h := ⟨Cy.push_gen_qp h.bproper,Cy.classMap_push h.bproper⟩
  deg_pt := by rw [Cy.classMap_gen]; exact ptDeg_ptClass
  face_qp X _ i := by
    have := (projLine_smooth X).qp
    have p := face_proper X i
    refine ⟨inferInstance,p.proper,?_,Cy.push_gen_mono p⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,by rw [← faceZeros_inv,ptMap_comp]⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,by rw [← faceZeros_hom,ptMap_comp]⟩
  face_euler := Cy.faceCut_eCut
  cut {X} _ L s x hx := by
    obtain ⟨N,b,hb⟩ := LineCycleAPI.point_quo L.isLine hx
    refine ⟨N,b,hb,?_⟩
    rw [eCut_point L.isLine s hb]
    have hm := G.point_cohDim (le_refl (iDim x))
    have hc : (pointSheaf x).CohOn (pointSheaf x).smallSupport := ⟨hm.finite,.rfl⟩
    obtain ⟨hn,-⟩ := CapBundleAPI.cap_kosz L s .rfl .rfl hc hb
    exact lengths (hn.mono (ChowBuild.quotient_dim L s hm hn.finite hb))
  cutting L s z := by
    have h := L.closedImm_secZeros s
    have := h.bproper.rep.source
    exact ⟨h.finiteMap.projMap.quasiProjMap.qp_of_target,h,_,
      rfl,Cy.classMap_cut _ _,Cy.classMap_eCut L.isLine s z⟩
  euler_base L := euler_base L.isLine
  flat {X Y} _ _ {f} h {d} hd := by
    have p := h.bflat hd
    refine ⟨?_,Cy.classMap_pull _⟩
    intro y
    rw [Cy.pull_gen_qp p]
    apply lengths
    refine (G.point_cohDim (le_refl (iDim y))).pull f ?_
    intro x hx
    exact (FlatCyclesAPI.dim_le p x).trans (add_le_add_left hx _)
  fundamental_cycle {X} _ {d} hd := by
    refine ⟨_,lengths ?_,fundamental_unit hd.bflat⟩
    refine ⟨(QC.Line.one X).isLine.isBundle.isFinite,?_⟩
    intro x _
    rw [mem_dimLE]
    refine (FlatCyclesAPI.dim_le hd.bflat x).trans ?_
    rw [iDim_pt,zero_add]
  duality hs hd _ f := by
    have a := (hs.bsmooth_pt hd).duality
    exact ⟨a.bijective _,fun _ _ => ⟨(·.eval a.degree),fun h => by simpa using a.reflect_degree h⟩⟩

variable [ChowCharge k] [CarrierAPI k] [CycleAPI k]
  [ChargeRRAPI k] [ChargeAPI k] [GComparison k]
  [GPushAPI k] [AmpleAPI] [CapAPI k] [GLengthAPI k] [RootGeoAPI k] [GRootAPI k] [GFrAPI k]

theorem anchorRR : AnchorRR k where
  rr_top hm := ⟨G.rr_cl_le hm,lengths hm,G.proj_rr_cl hm⟩
  rr_char _ _ := G.rr_grade_iff
  fr {X} _ {p} _ _ _ _ hm :=
    ⟨(RootGeoAPI.affine p X).hasPush,(G.fr_coh p hm.cohOn).finite,G.fr_cl p hm.cohOn⟩
  dev_eq := dev_eq
  smooth hs _ := ⟨WK.gclass_bijective (fun _ hm => (hm.finite.matPerfect hs).res),
    fun _ hm => (hm.matPerfect hs).res⟩
  multiplier_eval {X} _ _ hs hd := by
    have d := (hs.bsmooth_pt hd).duality
    have e : A.cap (𝟙 X) (multiplier X) (fundamental X) = rrClass X := d.fromClass_eval _ _
    obtain ⟨z,hz⟩ := (G.rr_bijective X).2 (fundamental X)
    obtain ⟨x,hx⟩ := (WK.gclass_bijective (fun _ hm => (hm.finite.matPerfect hs).res)).2 z
    refine ⟨e,isUnit_iff_exists_inv.mpr ⟨charge _ _ x, d.ext ?_⟩⟩
    rw [mul_comm,← A.cap_id, map_mul, Module.End.mul_apply, e,← A.cap_id (1 : A X),map_one]
    change (charge _ _ _).eval (rrClass X) = fundamental X
    refine (ChargeRRAPI.charge_rr (ClosedImm.of_isIso _)
      (Set.eq_univ_of_forall fun x => ⟨x,ptMap_id x⟩) _ _ z ?_).trans hz
    rw [G.push_id (Set.subset_univ _),G.incl_id]
    exact hx.symm
  character {X Z} _ _ _ hs hd {i} _ hi e P m hm := by
    have d := (hs.bsmooth_pt hd).duality
    have ex : A.cap (𝟙 X) (multiplier X) (fundamental X) = rrClass X := d.fromClass_eval _ _
    have z : (charge i _ P).eval (rrClass X) = G.rr Z (toG i P) :=
      ChargeRRAPI.charge_rr hi e P _ _ (dev_eq hi e _)
    have mcap : A.cap (𝟙 X) m (rrClass X) = fundamental X := by
      rw [← ex, ← Module.End.mul_apply,← map_mul,hm,map_one]
      rfl
    rw [← mcap, ← z, Op.eval, A.act_cap, Category.comp_id, ← A.cap_id (A.pull i m),
      A.cap_pull, Category.id_comp]
  pullback hi e _ _ _ q _ P := by
    subst_vars
    have hj := hi.base q
    have := hj.finiteMap.projMap.quasiProjMap.qp_of_target
    have w := q.flip.range_ptMap
    refine ⟨this,hj,w,?_⟩
    rw [← Op.base_eval,charge_base hi.carries]
    exact ChargeRRAPI.charge_rr hj w _ _ _ (dev_eq hj w _)

end ChowRat
end OAI.NumberTheory.Langlands.AG

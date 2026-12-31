module

public import OAI.NumberTheory.Langlands.AG.Higher.Ground
public import OAI.NumberTheory.Langlands.AG.Higher.Pages
public import OAI.NumberTheory.Langlands.AG.Higher.Ordinary
public import OAI.NumberTheory.Langlands.AG.LineCycle
public import OAI.NumberTheory.Langlands.AG.QPPush
import OAI.NumberTheory.Langlands.AG.StalkBasic
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.PushAffine
import OAI.NumberTheory.Langlands.AG.Higher.Slender
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.QC.TensorIso
import OAI.NumberTheory.Langlands.AG.ExactAPI
import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding
import OAI.NumberTheory.Langlands.AG.SupMul.Coords.CoordEuler
import OAI.NumberTheory.Langlands.AG.QC.FiniteSES

/-!
# Calibration with ordinary Bloch cycles

In particular, identify the facet cuts via codimension-one Euler cuts,
using the other coordinates as remaining free coordinates (drop one).
Thus the length formula of Chow theory applies. Verify all the
geometry side conditions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

open scoped RatTopology
open CycleAPI

variable {k : Type} [Field k] {X : Space k} {n : ℕ}

lemma slot (X : Space k) (j : Fin (n+1)) :
    ∃ e : (coord X j).zeros.space ≅ pad X n,
      e.hom ≫ rush X j.succAbove = (coord X j).zeros.ι := by
  let u := rush X j.succAbove
  let f : pad X n ⟶ (coord X j).zeros.space :=
    { app := fun x => ⟨u.app x, (coord X j).mem_zeros.mpr (simplex.zero_facet _ _)⟩
      naturality := fun g x => Subtype.ext (u.naturality g x) }
  have : IsIso f := by
    rw [Space.isIso_iff_bijective]
    intro A
    constructor
    · intro x y h
      obtain ⟨h1,h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
      exact Prod.ext h1 (simplex.arrow_inj Fin.succAbove_right_injective h2)
    · rintro ⟨⟨x,t⟩,h⟩
      obtain ⟨t,rfl⟩ := simplex.relift_facet j (y:=t) ((coord X j).mem_zeros.mp h)
      exact ⟨(x,t), rfl⟩
  refine ⟨(asIso f).symm, ?_⟩
  exact (asIso f).inv_hom_id_assoc (coord X j).zeros.ι

lemma slot_pts (X : Space k) (j : Fin (n+1)) :
    (coord X j).zeroSet = Set.range (ptMap (rush X j.succAbove)) := by
  obtain ⟨e,h⟩ := slot X j
  rw [QC.Sec.zeroSet, ← h, ptMap_comp']; exact (ptHomeo e).surjective.range_comp _

private lemma coords (X : Space k) (q : Fin (n+1)) (j : Fin n) :
    ∃ l, SupMul.Coords (shelf X (n+1)) (fun i => coord X (q.succAbove i)) (j :: l) := by
  let l := (Finset.univ.erase j).toList
  have all (i) : i ∈ j :: l := by simpa [l] using em (i=j)
  refine ⟨l,by simp [l, Finset.nodup_toList], fun x y e h => Prod.ext e (simplex.drop_inj q (funext fun i => h i (all _))),
    fun {A} y w => ?_⟩
  obtain ⟨t,ht⟩ := ((Space.isIso_iff_bijective (simplex.drop (k:=k) q)).mp inferInstance A).2 w
  exact ⟨(y,t), rfl, fun i _ => congrFun ht i⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] {i : ℤ}

section
variable [Good X]

lemma proper_rush (X : Space k) [Good X] (j : Fin (n+1)) :
    BProper (rush X j.succAbove) :=
  ChowModelAPI.proper_closed (Shapes.rush_closed X Fin.succAbove_right_injective)

lemma page_euler (hn : 0 < n) (j : Fin (n+1))
    {z} (h : z ∈ chain X i (n+1)) :
    Cy.eCut (coord X j) z =
      Cy.push (rush X j.succAbove) (page X j.succAbove z) := by
  obtain ⟨g,c⟩ := mem_chain.mp h
  obtain ⟨e,he⟩ := slot X j
  have := (BProper.iso e.hom).rep.source
  have hp := shelf_leg X (n+1)
  have hh := draw_push hp (f:=rush X j.succAbove) (shelf_leg X n) (.id_horiz _)
    (.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩) (.id _) g (Cy.closed_carrier z)
    (by simpa [show ptMap (𝟙 (pad X (n+1))) = id from funext ptMap_id] using Cy.supported_carrier z)
    (by omega) (c.any j.succAbove)
  rw [Cy.push_id] at hh
  rw [page,hh,← Cy.push_comp (.iso _) (proper_rush X _),he,
    Cy.eCut, LinearMap.comp_apply, draw, ← hp.cancel (α:=euler (coord X j))]
  have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨q,hq⟩ := exists_ne j
  obtain ⟨b,rfl⟩ := (q.eq_self_or_eq_succAbove j).resolve_left (Ne.symm hq)
  obtain ⟨l,hl⟩ := coords X q b
  exact hl.then_head

lemma iDim_rush (j : Fin (n+1)) (y : (pad X n).Pt) :
    iDim (ptMap (rush X j.succAbove) y) = iDim y :=
  iDim_eq_of_dimCl (dimCl_of_closedEmbedding
    ((proper_rush X j).embedding_of_injective
      (by have := ClosedImm.mono (Shapes.rush_closed X (Fin.succAbove_right_injective (p:=j)))
          exact injective_ptMap _)) y)

lemma Ready.slot {x : (pad X (n+1)).Pt} (h : Ready i x) (j : Fin (n+1)) :
    x ∉ (coord X j).zeroSet := by
  rw [slot_pts]
  rintro ⟨y,rfl⟩
  have : iDim y ≤ i+n-1 := h.2 j.succAbove Fin.succAbove_right_injective (subset_closure rfl)
  rw [← iDim_rush j y,h.1] at this
  omega

end

variable [QP X] [GLengthAPI k]
open GLengthAPI

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] in
private lemma quotient_support (s : (QC.unit X).Sec) (x : X.Pt)
    {N : QC X} {b : _ ⟶ N} (h : SEPair (s.right (pointSheaf x)) b) :
    N.CohOn (dimLE X (iDim x-1)) := by
  let e := QC.tensorRid (pointSheaf x)
  have h' : SEPair (s.right (pointSheaf x) ≫ e.hom) (e.inv ≫ b) :=
    h.of_iso (.refl _) e (.refl _) (by simp) (by simp)
  have := h'.epi_g
  have hm := point_coh x
  have hn := hm.finite.quotient (e.inv ≫ b)
  have hz := length_ses h' x
  rw [point_length] at hz
  have hx : x ∉ N.smallSupport := (length_zero hn x).mp
    (ENat.add_right_injective_of_ne_top (n:=1) (by simp) (hz.symm.trans (add_zero _).symm))
  refine ⟨hn, fun y hy => ?_⟩
  have := GLengthAPI.t0 X
  have hxy := hm.support (QC.smallSupport_quotient (e.inv ≫ b) hy)
  have := iDim_lt (GLengthAPI.dim_finite X)
    ((pt_le_iff.mpr hxy).lt_of_ne (fun e => hx (e.symm ▸ hy)))
  show iDim y ≤ iDim x - 1
  omega

lemma caliber [LineCycleAPI k] [QPPushAPI k]
    (j : Fin (n+1)) {x} (hx : Ready (X:=X) (n:=n+1) i x)
    {M : QC (pad X (n+1))} {b : _ ⟶ M} (h : SEPair ((coord X j).right (pointSheaf x)) b)
    (y : (pad X n).Pt) (hy : iDim y = i+n-1) :
        ∃ m : ℕ, M.stalkLength (ptMap (rush X j.succAbove) y) = m ∧
          (page X j.succAbove (Cy.gen x)) y = m := by
  have hr : (QC.unit (pad X (n+1))).HasRank 1 := QC.unit_isLine _
  have hn : 0 < n := by cases n with | zero => exact isEmptyElim y | succ => omega
  have hg : iDim (ptMap (rush X j.succAbove) y) = iDim x-1 := by rw [iDim_rush,hy,hx.1]; omega
  have hm := quotient_support _ _ h
  refine ⟨_, (ENat.natCast_toNat (hm.length_ne_top hg)).symm, ?_⟩
  have : Mono (rush X j.succAbove) :=
    ClosedImm.mono (Shapes.rush_closed X Fin.succAbove_right_injective)
  change _ = M.qLength (ptMap (rush X j.succAbove) y)
  rw [← hm.cycle_apply hg, ← eCut_point hr (coord X j) h,
    page_euler hn j (gen_chain.mpr hx), Cy.push_apply (injective_ptMap _),
    pushWeight_mono_qp (proper_rush X _),one_mul]

variable (k) in
theorem folio_ordinary [LineCycleAPI k] [QPPushAPI k] : (folio k).Ordinary where
  qp X _ n := inferInstance
  face_closed X _ _ _ := Shapes.rush_closed X Fin.succAbove_right_injective
  geometry X _ x := by
    have r : ClosedImm (redPt x).ι := closedImm_red isClosed_closure
    exact ⟨dimCl_ne_top_of_dim (PlotAPI.finite X) _, isStalk _,r,
      reduced_red _,range_red _,r.affine.hasPush⟩
  laws X _ := script_laws X
  face_chain _ _ _ _ h := page_chain h _
  face_length {X} _ _ _ j _ hx := by
    obtain ⟨M,b,h⟩ := LineCycleAPI.point_quo (QC.unit_isLine _) (hx.slot j)
    exact ⟨M,b,h,caliber j hx h⟩
  map h := send_map ((ChowModelAPI.proper_qp _).mpr h)
  push_degree h n x := by
    have hp := along_prop ((ChowModelAPI.proper_qp _).mpr h) n
    refine ⟨Cy.push_gen_qp hp x,?_⟩
    rw [← Nat.cast_pos (α:=ℚ), ← QPPushAPI.weight hp]
    exact ⟨fun h => Classical.byContradiction fun ne => h.ne' (pushWeight_zero hp ne),pushWeight_pos hp⟩
  radicial h i :=
    ⟨(ChowModelAPI.proper_qp _).mp (pe_rad h).1, bij_send (pe_rad h).1 (pe_rad h).2 i⟩

namespace Book.Ordinary

variable [LineCycleAPI k] [QPPushAPI k] {B : Book k}

lemma faces (h : B.Ordinary) (j : Fin (n+1)) {z} (hz : z ∈ chain X i (n+1)) :
    B.face X j z = page X j.succAbove z := by
  change z ∈ (B.face X j).eqLocus (page X j.succAbove)
  refine SetLike.le_def.mp ?_ hz
  rw [chain,Cy.supported_span, Submodule.span_le]
  rintro _ ⟨x,hx,rfl⟩
  change Ready i x at hx
  show B.face _ _ _ = _
  ext y
  by_cases e : iDim y = i+n-1
  · obtain ⟨M,b,hb,f⟩ := h.face_length j hx
    obtain ⟨m,hm,em⟩ := f y e
    obtain ⟨l,hl,el⟩ := caliber j hx hb y e
    rw [em,el,ENat.natCast_inj.mp (hm.symm.trans hl)]
  · have a := gen_chain.mpr hx
    have b {w} (hw : w ∈ chain X i n) : w y = 0 := by
      by_contra ne
      exact e (hw (Finsupp.mem_support_iff.mpr ne)).1
    rw [b (h.face_chain i j a), b (page_chain a _)]

lemma d (h : B.Ordinary) {z} (hz : z ∈ chain X i (n+1)) :
    (B.tape X i).d z = (script X i).d z := by
  rw [script_d,edge_alt]
  simp [alt, tape, LinearMap.sum_apply, h.faces _ hz]

lemma z (h : B.Ordinary) : (B.tape X i).z n = (script X i).z n := by
  ext x
  rw [Tape.mem_z,Tape.mem_z]
  exact and_congr_right (fun hx => by rw [h.d hx])

lemma b (h : B.Ordinary) : (B.tape X i).b n = (script X i).b n := by
  ext x
  rw [Tape.mem_b,Tape.mem_b]
  exact exists_congr fun _ => and_congr_right (fun hx => by rw [h.d hx])

omit [GLengthAPI k] [LineCycleAPI k] in
lemma sends (h : B.Ordinary) {Y : Space k} [QP Y] {f : X ⟶ Y} (hf : Proper f) :
    B.send f n = Higher.send f n := by
  have p := along_prop ((ChowModelAPI.proper_qp f).mpr hf) n
  refine LinearMap.ext fun z => ?_
  induction z using Cy.inductionOn with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | smul r a ha => simp [ha]
  | gen x => rw [(h.push_degree hf n x).1,Higher.send,Cy.push_gen_qp p]

end Book.Ordinary

variable (k) in
def GradeComparison : Prop :=
  ∀ {B : Book k}, B.Ordinary → ∀ {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y}, Proper f →
    ∀ i, B.Equi f i 0 → Set.BijOn (AG.push f) (grade X i) (grade Y i)

variable (k) in
theorem gradeComparison [LineCycleAPI k] [QPPushAPI k] [ProjLineAPI k] [CycleRelAPI k] :
    GradeComparison k := by
  intro B h X Y _ _ f hf i e
  have p := (ChowModelAPI.proper_qp f).mpr hf
  have cp y : ground Y ((B.send f 1) y) = AG.push f (ground X y) := by
    rw [h.sends hf,ground_push p]
  have lift {X : Space k} [QP X] {x} (hx : x ∈ grade X i) :
      ∃ z ∈ (B.tape X i).z 0, ground X z = x := by
    rw [← ground_surj, ← h.z] at hx; exact hx
  have b (X : Space k) [QP X] :
      (B.tape X i).b 0 = (B.tape X i).z 0 ⊓ (ground X).ker := by rw [h.b,h.z,ground_ker]
  refine ⟨fun _ hx => push_grade p hx, fun x hx y hy he => ?_, fun y hy => ?_⟩
  · obtain ⟨z,hz,t⟩ := lift ((grade X i).sub_mem hx hy)
    have := e.inj hz (by
      rw [b]
      exact ⟨e.toMap.z hz, show ground Y _ = 0 by rw [cp,t,map_sub,he,sub_self]⟩)
    rw [b] at this
    exact sub_eq_zero.mp (t.symm.trans this.2)
  · obtain ⟨z,hz,rfl⟩ := lift hy
    obtain ⟨w,hw,t⟩ := e.onto hz
    rw [b] at t
    have : ground X w ∈ grade X i := by rw [← ground_surj,← h.z]; exact ⟨w,hw,rfl⟩
    refine ⟨_,this,?_⟩
    symm
    rw [← cp,← sub_eq_zero,← map_sub]
    exact t.2

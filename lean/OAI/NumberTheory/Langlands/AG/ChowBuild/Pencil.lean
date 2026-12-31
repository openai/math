module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.LC
public import OAI.NumberTheory.Langlands.AG.Cy.RelationPerf
public import OAI.NumberTheory.Langlands.AG.GLocalization

/-!
# Pencils and the presentation by rational equivalence
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

open ProjLine QC

lemma exists_pencil (L : Line X) (s : Fin 2 → L.sheaf.Sec) :
    ∃ (M : Line (ProjLine X)) (a : M.sheaf.Sec),
      ∀ i, ∃ e : (pull (face X i)).obj M.sheaf ≅ L.sheaf,
        (a.pull (face X i)).map e.hom = s i := by
  refine ⟨(O1 X).mul (L.pull (π X)),
    (coord X 1).tensor ((s 0).pull (π X)) + (coord X 0).tensor ((s 1).pull (π X)),
    fun i => ?_⟩
  let e := tensorIso (faceIso X i) (.refl L.sheaf) ≪≫ tensorLid _
  refine ⟨e,Sec.ext fun A x => ?_⟩
  change e.hom.app x (_ + _) = _
  erw [Hom.app_add]
  have h (j k) : e.hom.app x (((coord X j).tensor ((s k).pull (π X))).eval
      ((face X i).app x)) = (if i = j then (0:A) else 1) • (s k).eval x := by
    have b := congrArg (fun z => Sec.eval z x) (map_faceIso X i j)
    exact congrArg (fun z : A => z • (s k).eval x) b
  rw [h,h]
  fin_cases i <;> simp

variable [ChowBM k] [Biv (Space k)] [Orientation k]
section
variable [CycleAPI k] [FlatAPI k] [TotalChowAPI k] [EulerOnAPI k] [ProjLineAPI k]


lemma pencil_ratio [Good X] {d : ℤ} (hx : Bounded X d)
    {z : Cy X} (hz : z ∈ Cy.graded X d)
    (L : Line X) (s : Fin 2 → L.sheaf.Sec)
    (hs : ∀ i, (s i).zeroSet ⊆ dimLE X (d-1)) :
    Cy.eCut (s 0) z - Cy.eCut (s 1) z ∈ Cy.rational X (d-1) := by
  obtain ⟨M,a,ha⟩ := exists_pencil L s
  have hd := (projLine_smooth X).flat.degree
  let w := Cy.cut (flatOp (π X)) z
  have hw : w ∈ Cy.graded _ (d+1) := by simpa using Cy.cut_graded hd hz
  have hv : Cy.eCut a w ∈ Cy.graded _ d := by simpa using Cy.eCut_graded M.isLine a hw
  have hpb i : (a.pull (face X i)).zeroSet ⊆ dimLE X (d-1) := by
    obtain ⟨e,he⟩ := ha i
    rw [← (a.pull _).zeroSet_iso e,he]
    exact hs i
  have hdim i : ptMap (face X i) ⁻¹' (w.carrier ∩ a.zeroSet) ⊆ dimLE X (d-1) := by
    rw [Set.preimage_inter,← a.zeroSet_pull]
    exact Set.inter_subset_right.trans (hpb i)
  have eq i : Cy.faceCut X i (Cy.eCut a w) = Cy.eCut (s i) z := by
    obtain ⟨e,he⟩ := ha i
    have wf : Cy.cut (faceOp X i) w = z := by
      unfold w
      rw [Cy.cut_cut (face_π X i) hd (faceOp_degree X i) hz _,then_faceOp,Cy.cut_unit]
      intro x _; rw [mem_dimLE]; simpa using hx x
    rw [Cy.faceCut,Cy.cut_eCut (faceOp_degree X i) M.isLine _ hw
      (by simpa using hdim i),wf,← he]
    exact (Cy.eCut_iso e (M.isLine.pull _) L.isLine _ hz (Set.inter_subset_right.trans (hpb i))).symm
  exact Cy.mem_rational.mpr ⟨_,(Cy.mem_admissible_iff hv).mpr
    (fun i _ h => hdim i (Cy.carrier_eCut M.isLine a w h)),by simpa using hv,
    congrArg₂ (· - ·) (eq 0) (eq 1)⟩

variable [LineCycleAPI k]

lemma ses_ratio [Good X] [QP X] {d : ℤ} (hx : Bounded X d)
    (L : Line X) (M N : QC X)
    (hm : M.CohOn (dimLE X (d-1))) (hn : N.CohOn (dimLE X (d-1)))
    {a b : unit X ⟶ L.sheaf} {c : L.sheaf ⟶ M} {f : L.sheaf ⟶ N}
    (ha : SEPair a c) (hb : SEPair b f) :
    M.cycle (d-1) - N.cycle (d-1) ∈ Cy.rational X (d-1) := by
  rw [← Sec.hom_ofHom a] at ha
  rw [← Sec.hom_ofHom b] at hb
  rw [← eCut_unit L.isLine _ hx ha,← eCut_unit L.isLine _ hx hb]
  refine pencil_ratio hx ((unit X).cycle_graded _) L ![Sec.ofHom a,Sec.ofHom b] ?_
  intro i x hx
  fin_cases i
  · exact hm.support (support_quo L _ (ses_right L _ ha) ⟨hx,unit_mem x⟩)
  · exact hn.support (support_quo L _ (ses_right L _ hb) ⟨hx,unit_mem x⟩)

end

variable [ChowField k] [BMLibrary k] [FlatAPI k] [TotalChowAPI k] [EulerOnAPI k]
variable [ProjLineAPI k] [LineCycleAPI k] [GLocalization k] [RedAPI k]
variable [GLengthPushAPI k] [GPushAPI k]

lemma rel_ker [QP X] (i : ℤ) (w : G.filt X (i-1)) (hw : G.incl _ (dimLE X i) w = 0) :
    G.cycle X (i-1) w ∈ Cy.rational X (i-1) := by
  refine Submodule.span_le (p := (Cy.rational X (i-1)).comap (G.cycle X (i-1))) |>.mpr ?_
    (GLocalization.ker_boundary X i w hw)
  rintro _ ⟨x,L,M,N,rfl,hm,hn,rfl⟩
  change G.cycle X _ _ ∈ Cy.rational X _
  have := RedAPI.qp (isClosed_closure (s := {x}))
  have h := Holds.red (isClosed_closure (s := {x}))
  obtain ⟨_,_,hb⟩ := redPt_whole x
  rw [map_sub, ← G.push_affine h.proper h.immersion.affine (mapsTo_dimLE ..) hm.coh,
    ← G.push_affine h.proper h.immersion.affine (mapsTo_dimLE ..) hn.coh,
    G.cycle_push h.proper,G.cycle_push h.proper,G.cycle_cl hm.coh,G.cycle_cl hn.coh,
    rawPush_eq h.proper, ← map_sub]
  obtain ⟨_,_,ha⟩ := hm.cokernel
  obtain ⟨_,_,hc⟩ := hn.cokernel
  exact Cy.push_rational h.carries.proper (ses_ratio hb.bound L _ _ hm.coh hn.coh ha hc)

theorem cycleRelAPI : CycleRelAPI k := by
  apply Cy.cycleRelAPI_of_qp (ringChar k)
  intro X _ d
  obtain ⟨i,rfl⟩ : ∃ i, d = i - 1 := ⟨d+1,by omega⟩
  intro z hz h
  obtain ⟨w,rfl,e⟩ := G.realize_ker hz ((G.rr_bijective X).injective (by rw [G.rr_realize,h,map_zero]))
  rw [sub_add_cancel] at e
  exact rel_ker i w e

end ChowBuild
end OAI.NumberTheory.Langlands.AG

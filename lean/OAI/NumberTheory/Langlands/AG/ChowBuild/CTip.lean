module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.KLead
public import OAI.NumberTheory.Langlands.AG.ChowBuild.ChargeResult
public import OAI.NumberTheory.Langlands.AG.ChowBuild.QCycle
public import OAI.NumberTheory.Langlands.AG.EulerCut
public import OAI.NumberTheory.Langlands.AG.Projective
public import OAI.NumberTheory.Langlands.AG.Section

/-!
# Charge leading class on cycles and the Euler cut
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

open WK QC
variable {s u : Set X.Pt} {t : Set Y.Pt} {i d : ℤ}

def tip (i : ℤ) (x : G s) : Cy X :=
  G.cycle X i (G.incl s _ x)

variable [QP X] [QP Y]

omit [QP X] in
lemma Bounded.all (hs : Bounded X i) : Set.univ ⊆ dimLE X i := fun x _ => hs x

lemma tip_graded [GLengthAPI k] (x : G s) : tip i x ∈ Cy.graded X i := by
  rw [← G.cycle_range]
  exact ⟨_,rfl⟩

lemma tip_cl [GLengthAPI k] (hs : s ⊆ dimLE X i) {M : QC X}
    (hm : M.CohOn s) : tip i (G.cl s M) = M.cycle i := by
  rw [tip,G.incl_cl hs hm,G.cycle_cl (hm.mono hs)]

variable [ChowField k] [ChowBM k] [BMLibrary k]

lemma tip_rr (hs : Bounded X i) (x : G.all X) :
    gradeProj (grade X) i (G.rr X x) = Cy.classMap X (tip i x) := by
  rw [tip,← G.proj_rr_incl,G.incl_incl hs.all (Set.subset_univ _),G.incl_id]


lemma rr_tip_le (hs : Bounded X i) (x : G.all X) :
    G.rr X x ∈ gradeLE (grade X) i := by
  have := G.rr_le (G.incl_le (G.incl _ (dimLE X i) x))
  rwa [G.incl_incl hs.all (Set.subset_univ _),G.incl_id] at this

lemma tip_push [GPushAPI k] [GLengthPushAPI k] {f : X ⟶ Y} (hf : Proper f)
    (h : Set.MapsTo (ptMap f) s t) (hs : s ⊆ dimLE X i) (ht : t ⊆ dimLE Y i) (x : G s) :
    tip i (G.push f s t x) = Cy.push f (tip i x) := by
  rw [tip,tip,← rawPush_eq hf,← G.cycle_push hf,G.incl_push hf h ht,
    G.push_incl hf (mapsTo_dimLE ..) hs]

variable [Biv (Space k)] [QOps k] [GLengthAPI k] [HomogeneousSeeds (Space k)]
variable [ChowCharge k] [MatchCharge k]

lemma cut_tip {f : Y ⟶ X} (hf : Holds f s) (hx : Bounded X i) (hy : Bounded Y (i-d))
    {x : WK s} {δ} (h : (charge f s x).Leads d δ) (z : G.all X) :
    Cy.cut δ (tip i z) = tip (i-d) (capDev f s x z) := by
  rw [MatchCharge.charge_eq hf] at h
  have rf := hf.carries.rep
  rw [← h.part]
  apply Cy.classMap_inj hy.all (Cy.cut_graded (Op.part_degree _ rf _) (tip_graded _))
    (tip_graded _)
  rw [Cy.classMap_cut, ← tip_rr hx, ← tip_rr hy, Op.eval, Op.part_act _ rf,
    (h.filtered rf _).leading (CycleAPI.split X) (CycleAPI.split Y) (rr_tip_le hx z),
    hf.qCharge_act x (.id_horiz f) (t := s) (by ext; simp), WK.pull_id]

variable [Orientation k] [KLeadAPI k] [AmpleAPI]
variable [GLengthPushAPI k] [GPushAPI k]

lemma eCut_tip_bounded (L : Line X) (a : L.sheaf.Sec)
    (hx : Bounded X i) (ha : a.zeroSet ⊆ dimLE X (i-1)) (z : G.all X) :
    Cy.eCut a (tip i z) = tip (i-1) (cap Set.inter_subset_left (kosz L a .rfl) z) := by
  have hf := L.closedImm_secZeros a
  have := hf.projMap.quasiProjMap.qp_of_target
  have hi : Holds a.zeros.ι a.zeroSet := ⟨hf,rfl,hf.finiteMap.proper⟩
  have hy : Bounded a.zeros.space (i-1) := fun y => by
    rw [← hi.carries.proper.iDim y]
    exact ha ⟨y,rfl⟩
  rw [Cy.eCut,LinearMap.comp_apply,cut_tip hi hx hy (KLeadAPI.leads L a),
    ← tip_push hi.proper hi.maps hy.all ha,hi.push_capDev]

variable [CapProjectionAPI k] [FlatAPI k] [TotalChowAPI k] [RedAPI k]

lemma eCut_tip (L : Line X) (a : L.sheaf.Sec)
    (h : IsClosed s) (hs : s ⊆ dimLE X i) (ha : a.zeroSet ∩ s ⊆ dimLE X (i-1)) (z : G s) :
    Cy.eCut a (tip i z) = tip (i-1) (cap .rfl (kosz L a .rfl) z) := by
  let f := (X.red s).ι
  have := RedAPI.qp h
  have hf : Holds f s := Holds.red h
  have := hf.immersion.mono
  have hy : Bounded (X.red s).space i := fun y => by
    rw [← hf.carries.proper.iDim y]
    exact hs (hf.maps trivial)
  have e : ptMap f ⁻¹' a.zeroSet ⊆ (a.pull f).zeroSet := (a.zeroSet_pull f).ge
  have g : Set.MapsTo (ptMap f) (a.pull f).zeroSet (a.zeroSet ∩ s) := by
    rw [a.zeroSet_pull]
    exact fun _ hx => ⟨hx,hf.maps trivial⟩
  have hz : (a.pull f).zeroSet ⊆ dimLE _ (i-1) := by
    intro y h
    rw [mem_dimLE,← hf.carries.proper.iDim y]
    exact ha (g h)
  obtain ⟨z,rfl⟩ := hf.bijective.surjective z
  rw [CapProjectionAPI.cap_proj hf.proper e hf.maps g _ Set.inter_subset_left,pull_kosz,
    tip_push hf.proper g hz ha, tip_push hf.proper hf.maps hy.all hs,
    Cy.eCut_push hf.carries.proper L.isLine _ (tip_graded _) (fun _ h => hz h.2)]
  exact congrArg _ (eCut_tip_bounded (L.pull f) _ hy hz z)

end ChowBuild
end OAI.NumberTheory.Langlands.AG

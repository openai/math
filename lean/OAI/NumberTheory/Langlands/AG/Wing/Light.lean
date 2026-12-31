module

public import OAI.NumberTheory.Langlands.AG.BlowupAPI
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.LineCut
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.Ample
public import OAI.NumberTheory.Langlands.AG.ProjB.Cell
public import OAI.NumberTheory.Langlands.AG.Wing.Lit
import OAI.NumberTheory.Langlands.AG.RoseProjective
import OAI.NumberTheory.Langlands.AG.ClosedMap
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.ZerosTensor
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.Wing.Char
import OAI.NumberTheory.Langlands.AG.Wing.Flash
import OAI.NumberTheory.Langlands.AG.Wing.Stem.Open
import OAI.NumberTheory.Langlands.AG.Wing.Swipe

/-! # Conservation for two wings

Calibrate first on the strict wing (scalar pushforward), and then on the
bubble by symmetry on the joint. The joint detects the bubble coefficient
whenever the bubble is nonempty. This works with actual cycles since all
order changes are made in expected dimension. Positivity then shows that
the special cycle lies in the support of the total one, hence by a dimension
count in the closure of the complement, yielding the blowup property.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open Langlands

open _root_.CategoryTheory Space QC

open perfection (proj)

variable {k : Type} [Field k] {X T : Space k} {ι : Type}
  (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

private lemma preirr [PreirreducibleSpace X.Pt] :
    PreirreducibleSpace (X.perfection p).Pt :=
  (PerfectEquiv.proj p X).isHomeomorph.isOpenEmbedding.preirreducibleSpace

variable {p} {u : Stem X ι} {F : Fire p u T}

private lemma shared (h : F.Foot) :
    ∃ (U V : Space k) (i : U ⟶ F.Y) (j : V ⟶ T) (g : U ⟶ V),
      IsPullback i g F.π j ∧ IsIso g ∧ OpenImm j ∧ Set.range (ptMap j) = F.δ.zeroSetᶜ := by
  have := h.total
  let j := (T.onSet F.δ.zeroSetᶜ).ι
  have hj : OpenImm j := openImm_onSet
    (F.δ.isClosed_zeroSet (Line.one T).isLine.isBundle).isOpen_compl
  have e : Set.range (ptMap j) = F.δ.zeroSetᶜ := range_ptMap_onSet _
  have sub : Set.range (ptMap j) ⊆ F.w.ideal.good := by
    let b := F.δ.zeros.lift F.w.c fun x =>
      congrArg (fun t => Sec.eval t x) (F.w.x_c none)
    rw [e, show F.w.ideal.good = (Set.range (ptMap F.w.c))ᶜ by
      rw [Stem.c, F.w.ideal.defines_zeros.pt_range]; rfl]
    exact Set.compl_subset_compl.mpr (by
      rintro _ ⟨x, rfl⟩
      exact ⟨ptMap b x, (ptMap_comp b F.δ.zeros.ι x).symm⟩)
  have := F.w.base_iso j sub
  refine ⟨_, _, (F.w.base j).perfection p, j.perfection p ≫ proj p _, (F.w.pull j).s.perfection p,
    ((F.w.base_pb j).perfection p).of_iso (.refl _) (.refl _) (.refl _)
      (asIso (proj p _)) rfl rfl rfl rfl,
    inferInstanceAs (IsIso ((perfectionFunctor p).map (F.w.pull j).s)),
    (hj.perfection p).comp (.of_isIso _), ?_⟩
  rw [j.perfection_proj p, ptMap_comp', Set.range_comp,
    (PerfectEquiv.proj p _).isHomeomorph.surjective.range_eq, Set.image_univ, e]

include p in
private lemma good [ChowBM k] [BMLaws (Space k)] [ChowModelAPI k] (h : PerfectQP X) : Good X := by
  obtain ⟨_, _, ⟨e⟩⟩ := h.exists_model p
  exact (BRep.iso e.hom).source

variable [ChowBM k] [Biv (Space k)] [ChowModelAPI k]

private lemma adjust [CycleAPI k] {Y : Space k} [Good X] [Good T] {i : X ⟶ T} (hi : ClosedImm i)
    {w : Cy X} {d : ℕ} (hw : Full w d) {a b : ℚ}
    (h : a • Cy.push i w = b • Cy.push i w)
    (hne : Nonempty Y.Pt → Nonempty X.Pt) {T' : Space k} (j : Y ⟶ T') (z : Cy Y) :
    a • Cy.push j z = b • Cy.push j z := by
  rcases isEmpty_or_nonempty Y.Pt with e | e
  · rw [show z = 0 from Finsupp.ext fun x => isEmptyElim x, map_zero, smul_zero, smul_zero]
  have := hne e
  rw [← map_smul, ← map_smul] at h
  rw [(smul_left_inj hw.ne).mp (Cy.push_injective hi.bproper hi.pt.injective h)]

variable [Orientation k] [FlatAPI k] [TotalChowAPI k] [FlatCyclesAPI k]

section
variable [Good X] [Good T] {i : X ⟶ T} {L : Line T} {s : L.sheaf.Sec} {d : ℕ}
    {w : Cy X} {y : Cy T}

private lemma coeff [PreirreducibleSpace X.Pt] (hi : ClosedImm i)
    (h : s.zeroSet = Set.range (ptMap i)) (hw : Full w d)
    (hy : y ∈ Cy.graded T (d+1 : ℕ)) :
    ∃ a : ℚ, Cy.eCut s y = a • Cy.push i w :=
  hw.scalar_push hi.bproper hi.pt.injective (by
    simpa using Cy.eCut_graded L.isLine s hy) (h ▸
      (Cy.carrier_eCut L.isLine s y).trans Set.inter_subset_right)

private lemma carried (hi : ClosedImm i) (hw : Full w d)
    {r : ℚ} (hr : 0 < r) (h : Cy.eCut s y = r • Cy.push i w) :
    Set.range (ptMap i) ⊆ Cy.carrier y := by
  have c := (hw.smul hr).cover hi.bproper hi.pt.injective
  rw [map_smul, ← h] at c
  exact c.trans ((Cy.carrier_eCut L.isLine s y).trans Set.inter_subset_left)
end

variable [QPFlatAPI k] [EulerOnAPI k] [AmpleAPI] [Grass.API] [ProjB.CellAPI] [ChartedAPI k] [StampAPI]

/-- The calibrated transform. -/
private theorem lit {d : ℕ} {z : Cy T} {r : ℚ} (h : F.Ready d z r) (l : u.Bright p) :
    ∃ y, F.Lit d z r y := by
  -- Geometry, cycles and bounds.
  have c := h.clean
  have := c.finite
  have S := c.body_S.perfFull p
  have Q := c.body_Q.perfFull p
  have A := c.body_X.perfFull p
  have D := c.body_D.perfFull p
  have := c.body_S.good
  have := c.body_Q.good
  have := c.body_X.good
  have := c.body_D.good
  have := c.body_C.good
  have sp := h.foot.closed
  have rs := h.foot.strict.closed
  have rq := h.foot.bubble.closed
  have bs := h.foot.strict.range
  have eq := h.foot.bubble.range
  have ds := u.cuts_s.closed.perfection p
  have dq := u.cuts_q.closed.perfection p
  have pπ : PQPProper F.π := (perfected_projMap p F.w.projective h.pqp.charted).2
  have P := pπ.rep.domain h.pqp
  have := good (p := p) h.pqp
  have := good (p := p) P
  have hp := pπ.universallyClosed.bproper (.of_good _)
  have lb : F.b.zeroSet ⊆ dimLE F.Y d := bs.symm ▸ S.bound_range F.rs
  have le : F.stamp.sec.zeroSet ⊆ dimLE F.Y d := eq.symm ▸ Q.bound_range F.rq
  have ly : (F.δ.pull F.π).zeroSet ⊆ dimLE F.Y d :=
    F.split.symm ▸ Set.union_subset le lb
  have lt : F.δ.zeroSet ⊆ dimLE T d :=
    h.foot.spine.range.symm ▸ A.bound_range F.sp
  have up : (d : ℤ) < (d+1 : ℕ) := by omega

  -- Transform.
  obtain ⟨U, V, i, j, g, pb, ig, hj, rj⟩ := shared h.foot
  have ri : Set.range (ptMap i) = (F.δ.pull F.π).zeroSetᶜ := by
    rw [pb.range_ptMap, rj, Sec.zeroSet_pull]; rfl
  have hi := hj.base pb.flip
  have := hi.bsmooth.rep.source
  obtain ⟨y, H⟩ := through pb (.of_low hi (by rw [ri, compl_compl]; exact ly) up)
    (.of_low hj (by rw [rj, compl_compl]; exact lt) up) hp h.full

  -- Write both exceptional cuts with coefficients.
  have := c.preirr_s
  have := c.preirr_q
  have := preirr p (X := u.S)
  have := preirr p (X := u.Q)
  obtain ⟨v, vb⟩ := coeff rs bs S H.graded
  obtain ⟨a, ae⟩ := coeff rq eq Q H.graded

  have t := (Line.one T).isLine
  have b := F.v.L.isLine
  have e := F.stamp.L.dual.isLine
  have cut : Cy.eCut (F.δ.pull F.π) y =
      Cy.eCut F.stamp.sec y + Cy.eCut F.b y := by
    erw [← F.factor, Cy.eCut_iso F.v.L.evalIso (F.v.L.dual.mul F.v.L).isLine
      (t.pull F.π) _ H.graded, Cy.eCut_tensor e b H.graded]
    · exact (Cy.regular_iff H.graded).mpr (Set.inter_subset_right.trans (by simpa using le))
    · exact (Cy.regular_iff H.graded).mpr (Set.inter_subset_right.trans (by simpa using lb))
    · erw [Sec.zeroSet_tensor, ← F.split]
      exact Set.inter_subset_right.trans (by simpa using ly)

  -- Calibrate on the strict wing. The bubble pushes to zero.
  have zero : Cy.push (F.rq ≫ F.π) (Cy.fundPerf p u.Q) = 0 := by
    have q := rq.bproper.comp hp
    refine undercut (Cy.push_graded q Q.graded) ?_
      (show ((d-Nat.card ι : ℕ):ℤ) < d by have := c.lower; have := c.le; omega)
    refine (Cy.carrier_push q _).trans (Set.image_subset_range _ _ |>.trans ?_)
    rw [F.rq_π, ptMap_comp']
    exact (Set.range_comp_subset_range _ _).trans (c.body_C.perfBound p _)

  have bs' : Cy.eCut F.b y = r • Cy.push F.rs (Cy.fundPerf p u.S) := by
    have calib := h.cut
    rw [← H.push, Cy.eCut_push hp t F.δ H.graded (by
        exact Set.inter_subset_right.trans (by simpa using ly)),
      cut, vb, ae, map_add, map_smul, map_smul, ← Cy.push_comp rs.bproper hp,
      ← Cy.push_comp rq.bproper hp, zero, smul_zero, zero_add, F.rs_π,
      Cy.push_comp (perf_prop p c.proper) sp.bproper, l.push_s] at calib
    exact vb.trans (adjust sp A calib (Nonempty.map (ptMap (u.s.perfection p))) _ _)

  -- Commute on the joint, to calibrate on the bubble.
  have pair := h.foot.diamond_isPullback
  have js : (F.stamp.sec.pull F.rs).zeroSet ⊆ dimLE _ ((d:ℤ) - 1) := by
    rw [Sec.zeroSet_pull, eq, ← pair.range_ptMap, ← Nat.cast_one, ← Nat.cast_sub c.pos]
    exact D.bound_range _
  have jq : (F.b.pull F.rq).zeroSet ⊆ dimLE _ ((d:ℤ) - 1) := by
    rw [Sec.zeroSet_pull, bs, ← pair.flip.range_ptMap, ← Nat.cast_one, ← Nat.cast_sub c.pos]
    exact D.bound_range _
  have comm : Cy.eCut F.b (Cy.eCut F.stamp.sec y) =
      Cy.eCut F.stamp.sec (Cy.eCut F.b y) := by
    apply Cy.eCut_eCut b _ e _ H.graded
    rw [bs, Nat.cast_add, add_sub_cancel_right, Nat.cast_one]
    rintro _ ⟨⟨_, x, rfl⟩, hx⟩
    rw [Sec.zeroSet_pull] at js
    exact (CycleAPI.ptMap_le F.rs x).trans (js hx)
  have on_s : Cy.eCut (F.stamp.sec.pull F.rs) (Cy.fundPerf p u.S) =
      Cy.push (u.ds.perfection p) (Cy.fundPerf p u.D) := by
    obtain ⟨e', w⟩ := F.rs_stamp
    rw [← w, Cy.eCut_iso e' (u.stamp.L.dual.isLine.pull _) (e.pull _) _ S.graded, l.cut_ds]
    rw [← Sec.zeroSet_iso _ e', w, Nat.cast_one]
    exact Set.inter_subset_right.trans js

  have on_q : Cy.eCut (F.b.pull F.rq) (Cy.fundPerf p u.Q) = _ := l.cut_dq
  rw [ae, bs', map_smul, map_smul, Cy.eCut_push rq.bproper b _ Q.graded
      (by rw [Nat.cast_one]; exact Set.inter_subset_right.trans jq),
    Cy.eCut_push rs.bproper e _ S.graded
      (by rw [Nat.cast_one]; exact Set.inter_subset_right.trans js),
    on_s, on_q, ← Cy.push_comp dq.bproper rq.bproper,
    ← Cy.push_comp ds.bproper rs.bproper, F.diamond] at comm
  have q' : Cy.eCut F.stamp.sec y = r • Cy.push F.rq (Cy.fundPerf p u.Q) := by
    refine ae.trans (adjust (dq.comp rq) D comm ?_ _ _)
    intro ne
    obtain ⟨x⟩ := c.joint_of_bubble (ne.map (ptMap (proj p _)))
    exact ⟨((PerfectEquiv.proj p _).isHomeomorph.surjective x).choose⟩

  -- Consequently both wings lie in the carrier.
  have full : Full y (d+1) := by
    refine ⟨H.graded, Set.eq_univ_of_forall fun x => ?_, H.nonneg⟩
    by_cases hx : x ∈ (F.δ.pull F.π).zeroSet
    · rw [F.split, bs, eq] at hx
      exact hx.elim (fun t => carried rq Q h.pos q' t) (fun t => carried rs S h.pos bs' t)
    · exact H.carrier (ri.symm ▸ hx)
  have dense := full.crowd ly up
  refine ⟨y, ?_, P, hp, sp, rs, rq, dense, full, H.push, q', bs', by rw [cut, q', bs', smul_add, add_comm], H.uniq⟩
  refine F.w.blowup p (a := 𝟙 T) (fun h => h) F.π rfl h.pqp.charted P.charted ?_
  rw [Category.comp_id, ← F.ideal_stamp, ← F.stamp.nonvanishing_sec]
  refine dense.mono ?_
  rw [← compl_compl F.stamp.sec.nonvanishing, ← Sec.zeroSet_eq, F.split]
  exact Set.compl_subset_compl.mpr Set.subset_union_left

/-- Wing API on the Chow base. -/
theorem wingAPI : WingAPI k p where
  fresh h := h.fresh
  bright h := h.bright p h.fresh
  conservation h := lit h (h.clean.bright p h.clean.fresh)

end OAI.NumberTheory.Langlands.AG.Wing

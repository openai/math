module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.KLead
public import OAI.NumberTheory.Langlands.AG.ChowBuild.ChargeResult
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Section
public import OAI.NumberTheory.Langlands.AG.ChowBuild.PointRR
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.CutExact
public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.AG.PushAffine
public import OAI.NumberTheory.Langlands.AG.QC.TensorIso
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Euler normalization and cap by a regular section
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

variable [GBasic k] [GPushAPI k] [CapBundleAPI k]

lemma cap_regular [FTSep X] [FTSep Y] (L : Line X) {a : L.sheaf.Sec} (ha : L.Regular a)
    {i : Y ⟶ X} (hi : Holds i a.zeroSet)
    (e : ∀ ⦃A⦄ (x : X A), x ∈ Set.range i.app ↔ a.eval x = 0) :
    capDev i _ (kosz L a .rfl) (gUnit X) = G.cl Set.univ (L.pull i).sheaf := by
  let := hi.immersion.affine.hasPush
  apply hi.bijective.injective
  rw [hi.push_capDev,G.push_affine hi.proper hi.immersion.affine hi.maps
    (L.pull i).isLine.isBundle.isFinite.cohOn]
  have h : (QC.unit X).IsFlat := fun A _ => inferInstanceAs (Module.Flat A A)
  refine (CapBundleAPI.cap_kosz L a _ _ (unit_coh X) (ha.cut hi.immersion e h)).2.trans ?_
  exact G.cl_iso _ ((QC.push i).mapIso ((QC.pull i).mapIso (tensorLid _)))

omit [GBasic k] [GPushAPI k] [CapBundleAPI k] in
private lemma regular_taut_one :
    (Line.one _).Regular (Line.one (pt k)).sheaf.taut := by
  rintro A _ ⟨_,a⟩
  let B := CommAlgCat.of k (Polynomial k)
  refine ⟨B, CommAlgCat.ofHom (Polynomial.aeval (a : A)),
    ⟨(),(Polynomial.X : Polynomial k)⟩,Line.Frame.one _, ?_, ?_⟩
  · exact congrArg (Sigma.mk ()) (Polynomial.aeval_X (R := k) (A := A) a)
  · exact IsRegular.of_ne_zero (Polynomial.X_ne_zero (R := k))

variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)] [QOps k]
variable [Orientation k] [MatchFlat k] [ChowCharge k] [MatchCharge k]
variable [TowerAPI k] [Refinement k] [CapAPI k] [SoberAPI k] [GLengthAPI k] [WindowAPI k]
variable [HomogeneousSeeds (Space k)] [ChowPointAPI k]
variable [TotalChowAPI k] [QPFlatAPI k]

omit [CapBundleAPI k] [TotalChowAPI k] in
lemma TestsAt.unit {g : X ⟶ pt k} {i : pt k ⟶ X}
    {s} (hi : Holds i s) {x : WK s} (ht : TestsAt i x) {d} (hg : BSmooth g d) :
    (flatOp g).thenAs ((charge i s x).part d) (Subsingleton.elim _ (𝟙 _)) = Op.unit _ := by
  have := hg.qp
  have q : Quality false _ _ := ⟨hg.smooth.flat,hg.fibers,fun _ => hg.smooth⟩
  have w : Whole (pt k) 0 := ⟨reduced_base,basePt k,iDim_pt _,fun y => (eq_basePt y).ge⟩
  apply (pt_duality k).ext
  rw [← top_pt, Op.thenAs_eval _ _ _ (BMLaws.rep_good _),
    MatchCharge.charge_eq hi, MatchFlat.op,q.rflat,qFlat_top _ q.flat q.dim w.bound]
  refine (ht.top hi w ?_ hg.smooth hg.fibers).trans ?_
  · exact (OpenImm.of_isIso (𝟙 _)).locally _
  · exact (Op.unit_eval _).symm

theorem bal_unit : bal (Line.one (pt k)) = 1 := by
  let L := Line.one (pt k)
  have hg := L.isLine.bsmooth
  have := hg.qp
  have hi : Holds (z L) _ := ⟨z_closed L,z_range L,(z_closed L).finiteMap.proper⟩
  have ht : TestsAt (z L) (kosz (Line.one _) L.sheaf.taut .rfl) := by
    refine cap_regular _ regular_taut_one hi ?_
    rintro A ⟨_,a⟩
    constructor
    · rintro ⟨x,e⟩; exact (Sigma.mk.inj e).2.eq.symm
    · exact fun h => ⟨(), congrArg (Sigma.mk ()) h.symm⟩
  exact ht.unit hi hg

end ChowBuild
end OAI.NumberTheory.Langlands.AG

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Picture
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.DeletionProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.MeanBound
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GroundTop
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.UnaryRestrict
import OAI.NumberTheory.Langlands.FundamentalCurve.StagePencil

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Circle

/-!
# Deletion using the finite-prime region
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
open Shadow Filter

variable {k : Type} [Field k] (C : Canvas k) {R : C.F.Region}

theorem index_stage [HaveLoci]
    [C.F.Top] [C.B.Top]
    [C.X.sc.Regular] [C.X.sc.Tail] [C.X.sc.Gates C.d]
    [Scores.ColumnTest C.d C.X.sc] [C.d.Pencils]
    [Subsingleton C.F.K]
    (g : C.X.Good) (c : C.Scalar R)
    (proper : Tendsto (fun p : R.set => C.B.inc p.val) (cocompact _) (cocompact _))
    (sup : C.d.HasDiffuse C.X.sc) :
    Indexed C.span (fun p => (C.X.complete.umarks (StageData.zero _) (C.X.sc.restrict R)).patch
      ⟨_, c.compactFiber p⟩) := by
  apply C.indexed_of_loci c g
  let d := C.X.scope.models Set.univ (StageData.zero Set.univ)
  let s := C.X.sc.restrict R
  have : Scores.Play d s := inferInstanceAs (Scores.Play C.d s)
  have : Scores.ColumnTest d s := inferInstanceAs (Scores.ColumnTest C.d s)
  have : d.Pencils := inferInstanceAs C.d.Pencils
  have : s.Tail := Scores.restrict_tail R proper
  have : (show Scores R.arena d.R from s).Compactifies := inferInstanceAs s.Compactifies
  refine HaveLoci.loci C.X.complete (StageData.zero _) s (g.localizes c.toTotal) ?_
  obtain ⟨j,x,hx,clear⟩ := sup
  refine C.X.complete.hasDiffuse_of_clear _ ⟨j,x,hx,clear.restrict _⟩ ?_
  intro i x mem hc
  obtain ⟨y,t⟩ := g.tracks (S := Set.univ)
    (.of_clear ((C.X.sc.restrict_clear R).mp hc)) mem
  exact ⟨y,t.bg,t.origin⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open _root_.Topology Standard Filter

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) [L.CompactLaws]

def finitePlaces : L.ground.Region where
  set := {x : L.CompactPt | ∃ p, x.label = some p}
  nonempty := by
    obtain ⟨x,h⟩ := CompactPt.label_surjective (L := L) (some ⟨2,Nat.prime_two⟩)
    exact ⟨x,_,h⟩
  stable := by
    change ∀ {x : L.CompactPt} (z : L.Z), (∃ p, x.label = some p) →
      ∃ p, (z • x).label = some p
    simp

abbrev underFinite (x : L.finitePlaces.set) : L.CompactPt := x.val

theorem incClosed : IsClosedEmbedding L.arena.inc := by
  change IsClosedEmbedding (CompactPt.pt (L := L))
  refine ⟨CompactPt.isEmbedding_pt, isOpen_compl_iff.mp ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨_, ?_, L.open_ptOrbit x,MulAction.mem_orbit_self ..⟩
  rintro _ ⟨z,rfl⟩ ⟨y,e⟩
  apply hx
  change L.CompactPt at y
  exact ⟨z⁻¹ • y, (congrArg (z⁻¹ • ·) (show y.pt = z • x from e)).trans (inv_smul_smul ..)⟩

theorem properFinite : Tendsto (fun p : L.finitePlaces.set => L.arena.inc p.val)
    (cocompact _) (cocompact _) :=
  (L.incClosed.comp L.finitePlaces.closed.isClosedEmbedding_subtypeVal).tendsto_cocompact

theorem over_finite {p} {x : L.finitePlaces.set} :
    L.circles.over p (L.arena.inc x.val) ↔ (L.underFinite x).label = p := by
  constructor
  · rintro ⟨y,h,e⟩
    rwa [← CompactPt.pt_injective (show y.pt = (L.underFinite x).pt from e)]
  · exact fun h => ⟨_,h,rfl⟩

theorem finite_total : L.circles.Total L.finitePlaces := by
  have emb : IsClosedEmbedding L.underFinite :=
    L.finitePlaces.closed.isClosedEmbedding_subtypeVal
  have eq (p) : {x : L.finitePlaces.ground.Pt | L.circles.over p (L.arena.inc x.val)} =
      L.underFinite ⁻¹' {y | y.label = p} :=
    Set.ext fun _ => L.over_finite
  refine ⟨fun x => ?_, ?_, ?_, fun p => ?_, fun p => ?_⟩
  · obtain ⟨p,h⟩ := x.property; exact ⟨p,L.over_finite.mpr h⟩
  · rintro _ p ⟨y,h,rfl⟩
    exact ⟨⟨y,p,h⟩,rfl⟩
  · rintro _ p q ⟨x,h,rfl⟩ ⟨y,k,e⟩
    obtain rfl := CompactPt.pt_injective e
    exact Option.some.inj (h.symm.trans k)
  · rw [eq]
    exact (CompactPt.isOpen_label _).preimage emb.continuous
  · rw [eq]
    exact emb.isCompact_preimage (CompactPt.isCompact_label _)

theorem finite_has (p) :
    ∃ x : L.finitePlaces.set, L.circles.over p (L.arena.inc x.val) := by
  obtain ⟨x,h⟩ := CompactPt.label_surjective (L := L) p
  exact ⟨⟨x,p,h⟩, L.over_finite.mpr h⟩

theorem finite_orbit {p} {x y : L.finitePlaces.ground.Pt}
    (h : L.circles.over p (L.arena.inc x.val))
    (k : L.circles.over p (L.arena.inc y.val)) :
    ∃ z : L.finitePlaces.ground.Z, z • x = y := by
  obtain ⟨z,e⟩ := (CompactLaws.label_eq ..).mp
    ((L.over_finite.mp h).trans (L.over_finite.mp k).symm)
  exact ⟨z,Subtype.ext e⟩

theorem finite_period [Subsingleton L.K] {p} {x : L.finitePlaces.ground.Pt}
    (h : L.circles.over p (L.arena.inc x.val)) (z : L.finitePlaces.ground.Z) :
    z • x = x ↔ z.1.toAdd ∈ AddSubgroup.zmultiples (Real.log p.val) := by
  have e := CompactLaws.times (L.underFinite x) z.1.toAdd
  rw [L.over_finite.mp h,Place.ratEquiv_symm_some,Place.finite_times,FinPlace.q_rat,
    FinPlace.p_ratEquiv_symm] at e
  rw [e]
  refine ⟨fun k => ⟨z, congrArg Subtype.val k,rfl⟩,?_⟩
  rintro ⟨w,k,t⟩
  have : w = z := Prod.ext (Multiplicative.toAdd.injective t) (Subsingleton.elim ..)
  subst w
  exact Subtype.ext k

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Shadow Standard
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]

variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]


def IndexStage : Prop :=
  Indexed T.canvas.span (fun p => (T.right.complete.umarks (StageData.zero _)
      (T.low.score.restrict T.low.finitePlaces)).patch ⟨_,T.low.finite_total.compactFiber p⟩)

theorem index_stage [HaveLoci] [B.model.Pencils] [T.low.ExtraScores] [T.low.Supply]
    [T.low.score.Gates B.model] [Scores.ColumnTest B.model T.low.score] :
    T.IndexStage := by
  have := T.scalar_unique
  have s : T.canvas.Scalar T.low.finitePlaces :=
    ⟨T.low.finite_total, T.low.finite_has, T.low.finite_orbit, T.low.finite_period⟩
  exact @Canvas.index_stage _ _ T.canvas T.low.finitePlaces _
    (inferInstanceAs T.low.ground.Top) (inferInstanceAs T.low.arena.Top)
    (inferInstanceAs T.low.score.Regular) (inferInstanceAs T.low.score.Tail)
    (inferInstanceAs (T.low.score.Gates B.model)) (inferInstanceAs (Scores.ColumnTest B.model T.low.score))
    (inferInstanceAs B.model.Pencils) T.scalar_unique (Fabric.good (T := T)) s T.low.properFinite
    (Level.Supply.diffuse (L := T.low))

variable {T}

theorem IndexStage.deletion (h : T.IndexStage) : Deletion T.canvas.span := ⟨_,h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

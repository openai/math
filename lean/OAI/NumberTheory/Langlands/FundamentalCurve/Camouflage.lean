module

public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.ED.Mirage.Vision
public import OAI.NumberTheory.Langlands.Floor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.RenewalTwist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.Inviting
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-! # Crossing to uncompleted presentations -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED ArithmeticIntersections Arith Filter Topology
variable [Division]
variable {d : Type} [Fintype d]
variable {I : Type} {U : UFrame I}
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {m : PrimeMotion P G}
variable {S : Arith} {p : Passage U (fun _ => R) S}
variable {X : I → RelDiagram d (m.horiz true).R}
variable {Y : I → RelDiagram d (m.horiz false).R}

local notation "H" c:arg => (m.horiz c)

@[expose]
def Camouflage (U : UFrame I) (X : I → RelDiagram d (H true).R)
    (Y : I → RelDiagram d (H false).R) : Prop :=
  ∃ f : BasedMap (H false).F (H true).F,
    m.D.sub.IsInclusion m.D.sub f ∧
    Mirage U X (fun i => (Y i).post f.toAddMap)

namespace Camouflage

lemma possible [BasedLiftAPI false] [BasedTestAPI] [U.CI] (k : DanceFloor m)
    (X : I → RelDiagram d (H true).R) : ∃ Y, Camouflage U X Y := by
  have v (c) := (k.horiz c).toValid
  obtain ⟨f,h⟩ := WireSys.Sub.exists_inclusion le_rfl (by decide) (v false) (v true)
  have ex := h.cutExact (v _) (v _)
  obtain ⟨Y,w⟩ := Mirage.approximate (U := U) f.toAddMap (h.equiv (v _) (v _))
    (h.dense_forms (v _) (v _) ex) X
  exact ⟨Y,f,h,w⟩

variable [BasedUniqueAPI] [RelAPI]
variable (k : DanceFloor m) (h : Camouflage U X Y)
variable (v : Place R) (w : I → ℝ)
include k h

private lemma pass (n : ∀ c, I → BasedTMap (H c).F R.nInclT)
    {a t} (ha : Tendsto a U.f (𝓝 t)) (aff : ∀ i, (n true i).Affine (a i) 0)
    (eq : ∀ i {Z} (p : m.D.sub.sys.pred Z),
      (n true i).cut ((H true).cut p) = (n false i).cut ((H false).cut p))
    {A : Diagram d S.B}
    (l : Lands p (fun i =>
      ((X i).post (n true i).toAddMap).post (v.addShift (w i / v.weight))) A) :
    Lands p (fun i =>
      ((Y i).post (n false i).toAddMap).post (v.addShift (w i / v.weight))) A := by
  let := k.ambient
  obtain ⟨f,hi,h⟩ := h
  let r i := f.toBasedTMap.seq (n true i)
  have W := h.post _ ha aff
  simp only [RelDiagram.post_post] at W
  have E i : Nonempty ((r i).Iso (n false i)) := by
    refine ((r i).nonempty_iso_iff _ (k.horiz false).generates
      (by simp) (by simp)).mpr ?_
    intro Z q
    obtain ⟨p,rfl⟩ := (k.horiz false).full q
    simp only [r,BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut,hi.cut]
    exact eq i p
  have V := Mirage.iso (U := U) Y (fun i => (E i).some.toIso)
  let sh i := v.addShift (w i / v.weight)
  have g i : (sh i).Affine 1 (w i) := by
    intro X
    change R.deg (v.shift _ X) = _
    rw [Place.deg_shift, one_mul,mul_div_cancel₀ _ v.weight_pos.ne',mul_comm _ (w i)]
  exact (V.post sh tendsto_const_nhds g).lands ((W.post sh tendsto_const_nhds g).lands l)

lemma twist {A : Diagram d S.B}
    (l : Lands p (fun i => (X i).post (m.twist true v (w i))) A) :
    Lands p (fun i => (Y i).post (m.twist false v (w i))) A := by
  simp only [PrimeMotion.twist,WireSys.SubRightAct.twist, ← RelDiagram.post_post] at l ⊢
  exact pass k h v w (fun c _ => (H c).realize.toBasedTMap)
    (tendsto_const_nhds (x := (1 : ℝ)))
    (fun _ X => by simpa using! (H true).realize.deg_eq X)
    (fun _ _ p => ((k.horiz true).realize_cut p).trans ((k.horiz false).realize_cut p).symm) l

lemma moved {z : I → TimeGroup G} {t} (hz : Tendsto z U.f (𝓝 t))
    {A : Diagram d S.B}
    (l : Lands p (fun i => (X i).post (m.moved true v (w i) (z i))) A) :
    Lands p (fun i => (Y i).post (m.moved false v (w i) (z i))) A := by
  let n c i := (m.D.translate c (z i)).seq (H c).realize.toBasedTMap
  have eq c i (Z : RelDiagram d (H c).R) :
      Z.post (m.moved c v (w i) (z i)) = (Z.post (n c i).toAddMap).post
        (v.addShift ((z i).scale * w i / v.weight)) := by
    rw [PrimeMotion.moved,WireSys.SubRightAct.moved,WireSys.SubRightAct.twist,
      ← RelDiagram.post_post, ← RelDiagram.post_post,
      RelDiagram.post_post Z]
    rfl
  simp only [eq] at l ⊢
  refine pass k h v _ n (TimeGroup.continuous_scale.continuousAt.tendsto.comp hz)
    ?_ ?_ l
  · intro i X
    exact ((H true).realize.deg_eq _).trans ((k.translate true).affine (z i) X)
  · intro i Z p
    simp only [n, BasedTMap.seq_toBasedAddMap,BasedAddMap.seq_cut]
    rw [(k.translate true).lifts, (k.translate false).lifts,
      (k.horiz true).realize_cut,(k.horiz false).realize_cut]

end Camouflage
end OAI.NumberTheory.Langlands.FundamentalCurve

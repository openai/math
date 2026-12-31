module

public import OAI.NumberTheory.Langlands.AG.Air
public import OAI.NumberTheory.Langlands.AG.Approximation
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.ConstructibleAPI
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Relative dimension bounds via strong covers
-/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op.Wind

open Langlands
open Space
variable {k : Type} [Field k]

private lemma add_bound (d e : ℤ) : dimBound d + dimBound e ≤ dimBound (d+e) := by
  cases d <;> cases e
  · exact (Nat.cast_add ..).ge
  · rw [show dimBound (Int.negSucc _) = ⊥ from rfl, WithBot.add_bot]; exact bot_le
  · rw [show dimBound (Int.negSucc _) = ⊥ from rfl, WithBot.bot_add]; exact bot_le
  · rw [show dimBound (Int.negSucc _) = ⊥ from rfl, WithBot.bot_add]; exact bot_le

variable [ChowBM k] [Biv (Space k)] [CycleAPI k]
  {X Y : Space k}

private lemma dci [Good X] (x : X.Pt) :
    dimBound (iDim x) = dimCl x := by
  rw [iDim, dimBound_natCast, ← WithBot.coe_natCast, ENat.natCast_toNat
    (dimCl_ne_top_of_dim (CycleAPI.dim_finite X) x)]

variable [ChowModelAPI k] [ChowPointAPI k]

private lemma fiber {f : X ⟶ Y} [Good X] (rep : BRep f) {d : ℤ} (hw : Wind f d)
    {x : X.Pt} {y : Y (baseAlg k)} (h : ptMap f x = ratPt y) :
    (dimCl x : WithBot ℕ∞) ≤ dimBound d := by
  let u := (ptIso k).hom ≫ ofPoint y
  let s := pb.isPullback f u
  have := rep s
  have hd : DimLE (pb f u) d := (hw.base s).dimLE
  have hx : x ∈ Set.range (ptMap (pb.fst f u)) := by
    rw [s.range_ptMap,Set.mem_preimage,h]
    let a : (Spec (baseAlg k)).Pt := ratPt (𝟙 (baseAlg k))
    refine ⟨ptMap (ptIso k).inv a, ?_⟩
    rw [← ptMap_comp,show (ptIso k).inv ≫ u = ofPoint y from Iso.inv_hom_id_assoc ..]
    dsimp only [a]
    erw [ptMap_ratPt,ofPoint_id]
  obtain ⟨z,rfl⟩ := hx
  refine le_trans ?_ ((dimCl_le_dim z).trans hd)
  rw [← dci,← dci]
  exact dimBound_mono (CycleAPI.ptMap_le ..)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] [IsAlgClosed k]
  [FiberDimAPI] [ChartDimAPI k]

private lemma bound [QP Y] {f : X ⟶ Y.perfection p} (rep : BRep f)
    {d e : ℤ} (hw : Wind f d) (hy : DimLE (Y.perfection p) e) :
    DimLE X (e+d) := by
  have := rep.source
  obtain ⟨M,_,q,hq⟩ := good_model p X
  rw [DimLE, ← dim_of_homeo hq.isHomeomorph.homeomorph, ← dimSet_univ]
  have pq (Z : Space k) [QP Z] : PerfectQP (Z.perfection p) := by
    let := ZeroCast.charP k p
    exact ⟨p,inferInstance,inferInstance,inferInstance,Z,inferInstance,⟨Iso.refl _⟩⟩
  have := (pq M).charted.noetherian
  have := (pq Y).charted.noetherian
  have law := FiberDimAPI.law (pq M).locallyFiniteExpansion (pq Y).locallyFiniteExpansion
    (q ≫ f) .univ
  refine le_trans (law.upper (dimBound d) ?_) ?_
  · intro y _ hc
    obtain ⟨a,ha⟩ := (pq Y).exists_ratPt hc.isLocallyClosed (Set.singleton_nonempty _)
    rw [dimSet_le_iff]
    rintro x ⟨-,hx⟩
    change ptMap (q ≫ f) x = y at hx
    rw [ptMap_comp] at hx
    rw [← dimCl_of_homeo hq.isHomeomorph.homeomorph x]
    exact fiber rep hw (y := a) (hx.trans (Set.mem_singleton_iff.mp ha).symm)
  · exact (add_le_add_left (dimSet_le_dim.trans hy) _).trans (add_bound _ _)

include p in
public lemma relBound {f : X ⟶ Y} {d : ℤ} (hw : Wind f d) (rep : BRep f) :
    RelBound DimLE f d := by
  intro T U _ _ _ g s e ht
  obtain ⟨M,_,q,hq⟩ := good_model p T
  let t := pb.isPullback g q
  rw [DimLE, ← dim_of_homeo (hq.base t.flip).isHomeomorph.homeomorph]
  refine bound p (rep.base (t.paste_horiz s)) (hw.base (t.paste_horiz s)) ?_
  rw [DimLE,dim_of_homeo hq.isHomeomorph.homeomorph]
  exact ht

end OAI.NumberTheory.Langlands.AG.Op.Wind

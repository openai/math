module

public import OAI.NumberTheory.Langlands.AG.StrongDimension
public import OAI.NumberTheory.Langlands.AG.Approximation
import OAI.NumberTheory.Langlands.AG.Rep
import OAI.NumberTheory.Langlands.AG.PointEq

/-! # Bounds for approximation -/

public section
noncomputable section
open CategoryTheory Topology
namespace OAI.NumberTheory.Langlands.AG
open Space

variable (k : Type) [Field k] [ChowBM k]

/-- Relative dimension bounded by dimension of fibers at rational points. -/
class RatBoundAPI : Prop where
  bound {X Y : Space k} {f : Y ⟶ X} (hf : BRep f) {d : ℤ}
    (fib : ∀ (U : Space k) [Good U] (x : pt k ⟶ X) (v : U ⟶ Y),
      IsPullback v (toPt U) f x → DimLE U d) : RelBound DimLE f d

variable {k} {X Y : Space k} {f : Y ⟶ X}

lemma RelBound.precomp {Z : Space k} {g : Z ⟶ Y}
    (hf : BRep f) {m n : ℤ} (rf : RelBound DimLE f m) (rg : RelBound DimLE g n) :
    RelBound DimLE (g ≫ f) (m + n) := by
  intro T U _ u v p s d hd
  obtain ⟨_,_,_,t⟩ := obtain_pb f u
  obtain ⟨_,r,-⟩ := split_pb s t
  have := hf t
  rw [← add_assoc]
  exact rg r _ (rf t d hd)

variable [Biv (Space k)] [CycleAPI k]

lemma proper_pt [Good X] [Mono f] (hf : BProper f) : IsClosedEmbedding (ptMap f) :=
  .of_continuous_injective_isClosedMap (continuous_ptMap _) (injective_ptMap _) (CycleAPI.closedMap hf)

lemma BProper.rel_mono [Mono f] (hf : BProper f) : RelBound DimLE f 0 := by
  intro _ _ _ _ _ _ s d hd
  have := s.mono_snd_of_mono
  rw [add_zero]
  exact (dim_le_of_inducing (proper_pt (hf.base s)).isInducing).trans hd

lemma dimBound_i [Good X] (x : X.Pt) : dimBound (iDim x) = dimCl x := by
  rw [iDim,dimBound_natCast,← WithBot.coe_natCast,ENat.natCast_toNat
    (dimCl_ne_top_of_dim (CycleAPI.dim_finite X) x)]

lemma locus_dim [Good X] {s : Set X.Pt} (hs : IsClosed s) : dim (locus s) ≤ dimSet s := by
  apply dim_le_iff.mpr
  intro x
  rw [← dimCl_of_closedEmbedding (proper_pt (locus.proper hs)) x]
  exact dimCl_le_dimSet (locus.mem x)

lemma topGenerates : TopGenerates (DimLE (k := k)) := by
  intro X _ S h w
  refine ch_induction (P := (· ∈ S)) w (S.zero_mem) (fun _ _ => S.add_mem)
    (fun r _ => S.smul_mem r) (fun x => ?_)
  have hp := locus.proper (isClosed_closure (s := ({x} : Set X.Pt)))
  have := hp.rep.source
  refine h _ _ hp _ ?_ _ (CycleAPI.germ_grade x)
  rw [DimLE,dimBound_i,← dimSet_closure_singleton]
  exact locus_dim isClosed_closure

variable [Good (pt k)] [RatBoundAPI k] [ChowPointAPI k] [OpDetectAPI k]

lemma Op.Strong.rel {α : Op f} {d} (ha : α.Strong d) : RelBound DimLE f (-d) :=
  RatBoundAPI.bound ha.rep fun _ _ _ _ s => (ha.base s).dimLE

end OAI.NumberTheory.Langlands.AG

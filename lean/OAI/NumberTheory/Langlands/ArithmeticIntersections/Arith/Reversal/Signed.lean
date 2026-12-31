module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle

/-!
# The signed swap on graphs
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open CategoryTheory.Langlands

open scoped Ac
open bip

variable {R S : Arith} (r : Reversal R S)

variable (A B : R.Bundle)

/-- From the reversal of the biproduct to the biproduct of reversals,
swapping and negating the (resulting) second summand. -/
def signedIso :
    IsoA (r.bundle (A.bip B)).obj ((r.bundle B).bip (r.bundle A)).obj where
  hom := lift (r.map B (A.bip B) inr) (-r.map A (A.bip B) inl)
  inv := desc (r.map (A.bip B) B snd) (-r.map (A.bip B) A fst)
  hom_inv := by
    rw [lift_desc, Mor.neg_seq, Mor.seq_neg, neg_neg, add_comm, ← map_seq, ← map_seq,
      ← map_add, total]
    exact r.map_aid _
  inv_hom := by
    change _ = aid (bip (r.bundle B).obj (r.bundle A).obj)
    apply ext_out <;> apply ext_in <;>
      simp [← r.map_seq, map_aid, map_zero]

/-- Generic signed swap. -/
def signed :
    Mor (r.g (bip A.gen B.gen)) (bip (r.g B.gen) (r.g A.gen)) :=
  lift (r.g.map inr) (-r.g.map inl)

theorem map_signedIso :
    (r.bundle (A.bip B)).map ((r.bundle B).bip (r.bundle A)) (r.signedIso A B).hom = r.signed A B := by
  simp only [signedIso, Bundle.map_lift, Bundle.map_neg, map_map, Bundle.map_inl, Bundle.map_inr]
  rfl

private theorem signed_ker {P : R.G} (f : Mor (bip A.gen B.gen) P) :
    (r.signed A B).push (r.cut f.ker) =
      (lift (r.g.map (inr ≫ₐ f)) (-r.g.map (inl ≫ₐ f))).range := by
  rw [cut_ker, ← Mor.range_seq, signed, seq_lift, Mor.seq_neg, ← Contra.map_seq, ← Contra.map_seq]

theorem signed_inl : (r.signed A B).push (r.cut inl.range) = inl.range := by
  rw [(short_inl ..).exact.range, signed_ker, inr_snd, inl_snd, Contra.map_aid, Contra.map_zero,
    neg_zero]
  congr 1
  apply ext_in <;> simp

theorem signed_inr : (r.signed A B).push (r.cut inr.range) = inr.range := by
  rw [(short_inr ..).exact.range, signed_ker, inr_fst, inl_fst, Contra.map_aid, Contra.map_zero,
    ← Mor.range_neg inr]
  congr 1
  apply ext_in <;> simp

variable (f : Mor A.gen B.gen)

theorem signed_graph : (r.signed A B).push (r.cut f.graph) = (r.g.map f).graph := by
  have : f.graph = (desc (-f) (aid _)).ker := by
    refine Sb.ext fun x => ?_
    simp [neg_add_eq_zero]
  rw [this, signed_ker, inr_desc, inl_desc, Contra.map_aid, Contra.map_neg, neg_neg, range_graph]

theorem d_graph :
    ((r.bundle B).bip (r.bundle A)).d (r.g.map f).graph =
    (A.bip B).d f.graph - ↑(A.bip B).deg := by
  rw [← r.signed_graph A B f, ← map_signedIso,
    Bundle.d_push _ _ (Bundle.satMono_of_isIso _ _ (r.signedIso A B).hom_isIso), d_cut]

theorem rat_graph : (r.bundle B).Rat (r.bundle A) (r.g.map f) ↔ A.Rat B f := by
  rw [Bundle.Rat, Bundle.Rat, ← r.signed_graph A B f, ← map_signedIso,
    Bundle.rational_push_iff _ _ (r.signedIso A B).hom_monic, rational_cut]

theorem norm_reverse {P Q : R.G} (g : Mor P Q) : ‖r.g.map g‖ = ‖g‖ := by
  change S.rank (r.g.map g).range.obj = (len _).rk g
  rw [← cut_ker, rank_cut, sub_eq_iff_eq_add']
  exact ((len _).ker_add_rk g).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

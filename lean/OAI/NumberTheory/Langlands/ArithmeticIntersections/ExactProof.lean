module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Manuscript
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Maximal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith
open scoped Ac

lemma exhibits {C : Ac} [Abel C] {X : C} {ι : Type} {Y : ι → C}
    {s : Finset ι} {f : ∀ i, Mor X (Y i)}
    (h : Joint s f) (k : s.inf (fun i => (f i).ker) = ⊥) :
    ExhibitsSum s f := by
  have ext {Z} (a b : Mor Z X)
      (e : ∀ j ∈ s, a ≫ₐ f j = b ≫ₐ f j) : a = b := by
    apply sub_eq_zero.mp
    rw [← Mor.seq_aid (a-b), ← Mor.range_le_ker_iff]
    refine le_trans ?_ (k.le.trans bot_le)
    refine Finset.le_inf fun i hi => Mor.range_le_ker_iff.mpr ?_
    rw [Mor.sub_seq,e i hi,sub_self]
  have mk (i) : ∃ g : Mor (Y i) X, i ∈ s →
      g ≫ₐ f i = aid _ ∧ ∀ j ∈ s, j ≠ i → g ≫ₐ f j = 0 := by
    by_cases hi : i ∈ s
    · obtain ⟨U,epi,rest⟩ := h i hi
      have zero j (hj : j ∈ s) (ne : j ≠ i) : U.incl ≫ₐ f j = 0 := by
        rw [← Mor.range_le_ker_iff,Sb.range_incl]
        exact rest j hj ne
      have mon : (U.incl ≫ₐ f i).Monic := by
        refine Mor.monic_of_cancel fun a b e => U.incl_monic.cancel.mp ?_
        apply ext
        intro j hj
        rw [Mor.seq_assoc,Mor.seq_assoc]
        by_cases ne : j = i
        · exact ne.symm ▸ e
        rw [zero j hj ne,Mor.seq_zero,Mor.seq_zero]
      have iso := mon.isIso (by rw [Mor.epic_iff_range,Mor.range_seq,Sb.range_incl,epi])
      refine ⟨iso.iso.inv ≫ₐ U.incl,fun _ => ⟨?_,fun j hj ne => ?_⟩⟩
      · rw [Mor.seq_assoc]
        exact iso.iso.inv_hom
      · rw [Mor.seq_assoc,zero j hj ne,Mor.seq_zero]
    exact ⟨0,fun m => False.elim (hi m)⟩
  choose g hg using mk
  refine ⟨g,fun i hi => (hg i hi).1,fun i hi => (hg i hi).2,?_⟩
  apply ext
  intro j hj
  rw [Mor.sum_seq, Finset.sum_eq_single_of_mem j hj,
    Mor.seq_assoc,(hg j hj).1,Mor.seq_aid,Mor.aid_seq]
  intro i hi ne
  rw [Mor.seq_assoc,(hg i hi).2 j hj ne.symm,Mor.seq_zero]

public theorem tapeExactProof [HaveTapeRank] [HaveTapeDepth] [PNT.PrimeTheorem] :
    HaveTapeExact := by
  constructor
  intro R _ P L t
  refine ⟨Tape.Exact.valid, fun ht => ⟨ht,?_,?_,?_,?_,?_,?_⟩⟩
  · intro w nw s disj
    exact ht.rank_ev_inf nw s (fun i => i) disj
  · intro p hp B u w le a b len
    have nn : 0 ≤ B.upperDepth p (w-u) := mul_nonneg
      (add_nonneg (sub_nonneg.mpr le) (mul_nonneg B.pos.le (logPrime_pos p).le))
      B.band.upper_pos.le
    rw [← one_mul ((P.place p).len _),← ht.places.weight hp,Place.weight_mul_len]
    exact (ht.depth.capture hp B le).eq (ht.sharp B hp le).generic nn len
  · intro B w
    rw [Tape.evG,(Bundle.rational_ker ..).d_eq]
    simp
  · intro p hp s x y h hh par len a b le
    exact exhibits (ht.periodR_joint hp hh par len le_rfl a b)
      (ht.period hh hp par len rfl le)
  · intro p j B C a b c d hp h k _ _ w
    exact ht.comparison_nat hp (ht.cross_comparison hp h) (ht.cross_comparison hp k)
      (AF.id _) ((P.place p).slide a b c d) ((P.place p).slide_nat a b c d) w
  · intro p j B C a b c d z hp h k same dz w
    refine ht.comparison_nat hp (ht.cross_comparison hp k) (ht.cross_comparison hp h)
      ((P.place p).shift z) (fun X => ((P.place p).translateIso same dz X).inv) ?_ w
    intro X Y f
    apply ((P.place p).translateIso same dz Y).hom_isIso.monic.cancel.mp
    rw [Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid,Mor.seq_assoc,
      Place.translateIso_nat,IsoA.inv_hom_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections

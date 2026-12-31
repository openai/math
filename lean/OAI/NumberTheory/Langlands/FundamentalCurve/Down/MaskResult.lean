module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Mask.MaskPatch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Stable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Steps

/-!
# Clearing and transverse integrality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code
open scoped Ac

variable [Division] [TorsionData] [Phases]
  {d : Type} [Fintype d] {G : Ac.{0}} {T : Target G} {A : Diagram d G}

namespace Mask

variable [Abel G] {J : Type} {S : Atelier G J}

def preserving {X : G} (U : Sb X) : Subring (Mor X X) where
  carrier := {f | f.Sends U U}
  add_mem' ha hb _ hx := by rw [Mor.add_apply]; exact U.add_mem (ha hx) (hb hx)
  neg_mem' ha _ hx := by rw [Mor.neg_apply]; exact U.neg_mem (ha hx)
  zero_mem' _ _ := by rw [Mor.zero_apply]; exact U.zero_mem
  mul_mem' ha hb := Mor.Sends.seq hb ha
  one_mem' := Mor.sends_aid_iff.mpr le_rfl

def weakRing {X : G} (x : S.M X) (C : Set J) : Subring (Mor X X) where
  carrier := {f | S.Weak C x x f}
  add_mem' h h' := Atelier.Weak.add h h'
  neg_mem' := Atelier.Weak.neg
  zero_mem' := Atelier.Weak.ofSound (S.good_zero ..)
  mul_mem' ha hb := Atelier.Weak.seq hb ha
  one_mem' := Atelier.Weak.ofSound (S.good_aid ..)

omit [TorsionData] [Phases] in
/-- Integrality propagates from any one width. -/
lemma natural_good (F : Cloth S A) {B : Diagram d G} (H : Cloth S B)
    {j : J} {f} (hn : A.Natural B Set.univ f)
    {V} (hg : S.Good j (F.m V) (H.m V) (f V)) (W) :
    S.Good j (F.m W) (H.m W) (f W) := by
  refine twice_steps (P := fun W => S.Good j (F.m W) (H.m W) (f W)) hg ?_ ?_ W
  · intro W u ih
    apply ((F.qu W u).all j).desc
    rw [pquo,bip.desc_seq,Mor.neg_seq,i₀,i₁,
      hn (Set.mem_univ _) (Set.mem_univ _), hn (Set.mem_univ _) (Set.mem_univ _)]
    exact (ih.seq ((H.sec _).all j)).neg.desc (ih.seq ((H.sec _).all j))
  · intro W u ih
    apply ((H.sub W u).all j).lift
    rw [pinc,bip.seq_lift,i₀,i₁, ← hn (Set.mem_univ _) (Set.mem_univ _),
      ← hn (Set.mem_univ _) (Set.mem_univ _)]
    exact (((F.sec _).all j).seq ih).lift (((F.sec _).all j).seq ih)

lemma ratio_sends {p} (hd : Denominators A p) (t W)
    {K} (k : Invariant A K) : (ratio A p t W).Sends (K W) (K W) := by
  rw [ratio,dite_eq_left (hd W)]
  exact (k.sec _).seq (k.rev _ _)

omit [TorsionData] [Phases] in
lemma good_scalar (h : IsPencil T Set.univ A) (F : Cloth S A) (j c W) :
    S.Good j (F.m W) (F.m W) (T.scalar c (A W)) := by
  rw [← h.scalar W (Set.mem_univ _)]
  exact (F.sec _).all j

variable [Division.Laws] [TorsionLaws] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

lemma facts (h : IsPencil T Set.univ A) : MaskFacts T A where
  patch _ hd := ⟨patch h hd⟩
  laced := by
    intro J S I _ p hd C x hs hr
    refine ⟨patch h hd,fun f hf => Has.ring_mem h hd hf (weakRing x C)
      (fun _ => Atelier.Weak.ofSound (hs _)) ?_⟩
    intro i t
    obtain ⟨j,hj,hg⟩ := hr i t
    exact Atelier.Weak.single hj hg
  locks := by
    intro _ J S F I _ p hd a c hr K L k l W U hu
    rw [(patch h hd).invAt_iff]
    intro f hf
    refine Has.ring_mem h hd hf (preserving U) ?_ ?_
    · intro c
      rw [← h.scalar W (Set.mem_univ _)]
      exact hu _ (k.sec _) (l.sec _) (.inl ((F.sec _).all _))
    · intro i t
      refine hu _ (ratio_sends (hd i) _ _ k) (ratio_sends (hd i) _ _ l) ?_
      exact (hr i t).imp
        (fun hg => natural_good F F (ratio_natural h (hd i) t) hg W)
        (fun hg => natural_good F F (ratio_natural h (hd i) t) hg W)
  transverse := by
    intro J S F p hd j hr W
    let e := (iso h hd W).iso
    have he : S.Iso j (F.m W) (F.m _) e := by
      refine ⟨(F.sec _).all j, ((F.sub W p).all j).lift ?_⟩
      obtain ⟨z,a,b,-,-,hx⟩ := formula_unary
      have good t := natural_good F F (ratio_natural h hd t) (hr t) (W + twice p)
      rw [pinc,bip.seq_lift, ← (formula hx h hd W).1, ← Mor.seq_assoc,
        show e.inv ≫ₐ i₀ A W p = aid _ from e.inv_hom, Mor.aid_seq]
      exact (S.good_aid ..).lift ((good_scalar h F j a _).add
        ((good_scalar h F j b _).seq ((good z).seq (good (-z)))))
    refine ⟨_,he.inv,he.total,?_⟩
    intro K k
    unfold Cloth.val
    rw [← he.d]
    congr 1
    apply le_antisymm
    · rw [e.push_eq_pull]
      exact Mor.sends_iff_pull.mp (k.rev _ _)
    · exact Mor.sends_iff_push.mp (k.sec _)

end Mask

/-- Mask kit from code laws. -/
theorem maskKit [Division.Laws] [TorsionLaws] [PhaseLaws] [UnaryLaws] [InfiniteLaws] :
    MaskKit where
  iso := Mask.iso
  formula := by
    obtain ⟨z,a,b,-,-,e⟩ := Mask.formula_unary
    exact ⟨z,a,b,Mask.formula e⟩
  facts := Mask.facts

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

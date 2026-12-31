module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MDS.HorizontalReflect

/-!
# Goodness via epic translates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : UnitPP ℝ} (A : Slots G ι S)

/-- Epic translates at arbitrarily large widths. -/
def LargeEpic (P Q : Chart G ι) (a : Cut S) : Prop :=
  ∀ L : ℝ, ∃ (R T : Chart G ι) (b : Cut S) (F : MP G ι), L ≤ F.mass ∧
    R.width = P.width + F.mass ∧ T.width = Q.width + F.mass ∧
    A.Horizontal R T b ∧ b.Epic (A.obj R) (A.obj T) ∧
    A.ArrowIso P Q a (R.cut F) (T.cut F) (A.res T F b)

/-- Deficit at a slot. Equals actual loss on small slots. -/
def deficit (P Q : Chart G ι) (a : Cut S) (X : MP G ι) : ℝ :=
  X.mass - (A.obj Q).size (a.image (A.slot P X))

variable {A} {P Q R T : Chart G ι} {a b : Cut S} {X F : MP G ι}

lemma ArrowIso.deficit (e : A.ArrowIso P Q a R T b) (ha : A.Horizontal P Q a) (X) :
    A.deficit P Q a X = A.deficit R T b X := by
  obtain ⟨u,v,hu,hv,he⟩ := e
  rw [Slots.deficit,Slots.deficit, ← hu.slot, ← Cut.image_seq, ← he, Cut.image_seq,
    hv.iso.size_image (ha.hom.rel.has_image _)]

namespace Horizontal
variable (ha : A.Horizontal P Q a) (h : A.MDS)
include ha h

omit h in
lemma deficit_zero : A.deficit P Q a 0 = 0 := by
  rw [deficit,MP.mass_zero,A.slot_zero,ha.hom.image_lo,Ivl.size_lo,sub_self]

lemma deficit_add (hd : Disjoint X F) :
    A.deficit P Q a X + A.deficit P Q a F ≤ A.deficit P Q a (X + F) := by
  unfold deficit
  rw [MP.mass_add,h.slot_add P hd,ha.hom.image_sup (h.has_slot ..)]
  have hx := ha.hom.rel.has_image (A.slot P X)
  have hf := ha.hom.rel.has_image (A.slot P F)
  linarith [(hx.inf hf).size_nonneg,
    (A.obj Q).size_sup_add_size_inf (a.image (A.slot P X)) (a.image (A.slot P F))]

lemma full_of_deficit (hs : A.deficit P Q a X ≤ 0) :
    a.image (A.slot P X) = A.slot Q X := by
  refine Ivl.eq_of_le_of_size_ge (I := A.obj Q) (ha.slot_le _) ?_
  rw [h.size_slot]
  exact (min_le_right ..).trans (sub_nonpos.mp hs)

lemma deficit_res (hd : Disjoint F X) (hs : X.mass + F.mass ≤ Q.width) :
    A.deficit (P.cut F) (Q.cut F) (A.res Q F a) X = A.deficit P Q a X := by
  rw [deficit,deficit, ← h.proj_slot_of_disjoint P hd, ← Cut.image_seq, ha.proj_res h,
    Cut.image_seq,(h.epic_proj Q F).hom.size_image (ha.hom.rel.has_image _), A.ker_proj]
  have e : a.image (A.slot P X) ⊓ A.slot Q F = (A.obj Q).lo :=
    le_antisymm ((inf_le_inf_right _ (ha.slot_le X)).trans_eq (h.slot_disjoint hd.symm hs))
      ((ha.hom.rel.has_image _).inf (h.has_slot Q F)).1
  rw [e,Ivl.size_lo,sub_zero]

lemma deficit_le_degree (he : a.Epic (A.obj P) (A.obj Q)) (hs : X.mass ≤ P.width) :
    A.deficit P Q a X ≤ P.width - Q.width := by
  have hw := (MP.mass_nonneg _).trans hs
  have hr := ha.hom.rank_nullity
  rw [he.ran,Ivl.size_hi,h.rk_obj,h.rk_obj,max_eq_left hw] at hr
  rw [deficit,ha.hom.size_image (h.has_slot ..),h.size_slot,max_eq_left hw,
    min_eq_right hs,sub_sub_cancel]
  apply le_trans ((A.obj P).size_mono inf_le_right)
  linarith [le_max_left Q.width 0]


lemma finite_deficit (hl : A.LargeEpic P Q a) {ε : ℝ} (he : 0 < ε) :
    {i | ∃ f : Profile G, f.mass < Q.width ∧ ε ≤ A.deficit P Q a (Finsupp.single i f)}.Finite := by
  classical
  by_contra hi
  obtain ⟨n,hn⟩ := exists_nat_gt ((P.width - Q.width) / ε)
  obtain ⟨R,T,b,F,hF,hR,hT,hb,hbe,e⟩ := hl (n * Q.width - P.width)
  have aux (m : ℕ) : ∃ X : MP G ι, X.mass ≤ m * Q.width ∧ m * ε ≤ A.deficit R T b X := by
    induction m with
    | zero => exact ⟨0,by simp,by simp [hb.deficit_zero]⟩
    | succ m ih =>
      obtain ⟨X,hX,hX'⟩ := ih
      obtain ⟨i,hi,hi'⟩ := Set.Infinite.exists_notMem_finset hi (X.support ∪ F.support)
      obtain ⟨f,hf,hf'⟩ := hi
      simp only [Finset.mem_union, not_or] at hi'
      rw [e.deficit ha, hb.deficit_res h (MP.disjoint_single hi'.2 f)
        (by rw [MP.mass_single,hT]; exact add_le_add_left hf.le _)] at hf'
      refine ⟨X + Finsupp.single i f, ?_, ?_⟩
      · rw [MP.mass_add,MP.mass_single,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add hX hf.le
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact (add_le_add hX' hf').trans (hb.deficit_add h (MP.disjoint_single hi'.1 f))
  obtain ⟨X,hX,hX'⟩ := aux n
  have hd := hb.deficit_le_degree h hbe (X := X) (by linarith)
  linarith [(div_lt_iff₀ he).mp hn]

lemma ontoAt_of_nonpos (hw : Q.width ≤ 0) (i) : A.OntoAt P Q a i :=
  fun _ => le_antisymm (ha.slot_le _) ((h.has_slot Q _).2.trans
    (((h.obj_zero Q).mpr hw).ge.trans (ha.hom.rel.has_image _).1))

lemma countable_of_largeEpic (hl : A.LargeEpic P Q a) :
    {i | ¬ A.OntoAt P Q a i}.Countable := by
  refine (Set.countable_iUnion fun (q : {q : ℚ // 0 < (q : ℝ)}) =>
    (ha.finite_deficit h hl q.2).countable).mono ?_
  intro i hi
  rw [Set.mem_iUnion]
  by_contra hbad
  apply hi
  rcases le_or_gt Q.width 0 with hw|hw
  · exact ha.ontoAt_of_nonpos h hw i
  refine h.ontoAt ha i hw fun f hf => ha.full_of_deficit h ?_
  by_contra! hpos
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hpos
  exact hbad ⟨⟨q,hq⟩,f,hf,hq'.le⟩

omit ha h in
lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.infinite_of_countable_compl {ι : Type*} [Uncountable ι]
    {E : Set ι} (he : Eᶜ.Countable) : E.Infinite := by
  intro hf
  have hc := hf.countable.union he
  rw [Set.union_compl_self,Set.countable_univ_iff] at hc
  exact not_countable hc

lemma good_of_largeEpic [Uncountable ι] (hl : A.LargeEpic P Q a) : A.Good P Q a := by
  exact ⟨ha,infinite_of_countable_compl (ha.countable_of_largeEpic h hl)⟩

end Horizontal

lemma Good.width_le (ha : A.Good P Q a) (h : A.MDS) (hq : 0 < Q.width) :
    Q.width ≤ P.width := by
  have hr := ha.hom.size_image_le (Ivl.has_hi _)
  rw [(ha.epic h).image_hi,Ivl.size_hi,Ivl.size_hi,h.rk_obj,h.rk_obj,max_eq_left hq.le] at hr
  exact (le_max_iff.mp hr).resolve_right hq.not_ge


structure Extensible (A : Slots G ι S) : Prop where
  mds : A.MDS
  exists_iso {P Q : Chart G ι} : P.width = Q.width → ∃ a, A.HIso P Q a
  lift {P Q : Chart G ι} {F : MP G ι} {a}
    (hp : F.mass < P.width) (hq : F.mass < Q.width)
    (ha : A.Horizontal (P.cut F) (Q.cut F) a) :
    ∃ b, A.Horizontal P Q b ∧ A.res Q F b = a

namespace Extensible

variable (h : A.Extensible)
include h

lemma res_bij [Infinite ι] (hp : F.mass < P.width) (hq : F.mass < Q.width) :
    Set.BijOn (A.res Q F) {a | A.Horizontal P Q a}
      {a | A.Horizontal (P.cut F) (Q.cut F) a} :=
  ⟨fun _ ha => Horizontal.res ha h.mds _, fun _ ha _ hb => h.mds.res_inj ha hb hq,
    fun _ => h.lift hp hq⟩

lemma lift_good (hp : F.mass < P.width) (hq : F.mass < Q.width)
    (ha : A.Good (P.cut F) (Q.cut F) a) :
    ∃ b, A.Good P Q b ∧ A.res Q F b = a := by
  obtain ⟨b,hb,rfl⟩ := h.lift hp hq ha.horizontal
  exact ⟨_,(h.mds.good_res_iff hb hq).mp ha,rfl⟩

lemma lift_iso [Infinite ι] (hp : F.mass < P.width) (hq : F.mass < Q.width)
    (ha : A.HIso (P.cut F) (Q.cut F) a) :
    ∃ b, A.HIso P Q b ∧ A.res Q F b = a := by
  obtain ⟨b,hb,rfl⟩ := h.lift hp hq ha.horizontal
  exact ⟨_,(h.mds.hiso_res_iff hb hq).mp ha,rfl⟩

lemma translate (hp : F.mass < R.width) (hq : F.mass < T.width)
    (ep : P.width = (R.cut F).width) (eq : Q.width = (T.cut F).width)
    (ha : A.Horizontal P Q a) :
    ∃ b, A.Horizontal R T b ∧
      A.ArrowIso P Q a (R.cut F) (T.cut F) (A.res T F b) := by
  obtain ⟨u,hu⟩ := h.exists_iso ep
  obtain ⟨v,hv⟩ := h.exists_iso eq
  obtain ⟨b,hb,e⟩ := h.lift hp hq (hu.rev_horizontal.seq (ha.seq hv.horizontal))
  exact ⟨b,hb,_,_,hu,hv,by rw [e,hu.iso.seq_rev_assoc (ha.seq hv.horizontal).hom.rel]⟩

lemma largeEpic [Nonempty ι] (ha : A.Good P Q a)
    (hp : 0 < P.width) (hq : 0 < Q.width) : A.LargeEpic P Q a := by
  intro L
  obtain ⟨F,hF⟩ := MP.exists_mass G ι (le_max_right L 0)
  obtain ⟨R,hR⟩ := Chart.exists_width G ι (P.width + F.mass)
  obtain ⟨T,hT⟩ := Chart.exists_width G ι (Q.width + F.mass)
  have hp' : F.mass < R.width := by rw [hR]; linarith
  have hq' : F.mass < T.width := by rw [hT]; linarith
  obtain ⟨b,hb,e⟩ := h.translate hp' hq' (by simp [hR]) (by simp [hT]) ha.horizontal
  refine ⟨R,T,b,F, by rw [hF]; exact le_max_left .., hR,hT,hb,?_,e⟩
  have hg := (h.mds.good_res_iff hb hq').mp (e.good ha (hb.res h.mds F))
  exact hg.epic h.mds

lemma countable [Nonempty ι] (ha : A.Good P Q a) :
    {i | ¬ A.OntoAt P Q a i}.Countable := by
  rcases le_or_gt Q.width 0 with hq|hq
  · exact Set.countable_empty.mono fun i hi => (hi (ha.horizontal.ontoAt_of_nonpos h.mds hq i)).elim
  · have hp := hq.trans_le (ha.width_le h.mds hq)
    exact ha.horizontal.countable_of_largeEpic h.mds (h.largeEpic ha hp hq)

end Extensible

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

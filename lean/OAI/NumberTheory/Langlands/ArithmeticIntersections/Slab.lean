module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition

/-! Profiles and interval partitions. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Profile Set

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]

lemma le_slab {f : Profile G} {a b c : ℝ} (hc : 0 ≤ c) :
    f ≤ slab a b c ↔ ∀ z, 0 < f z → z.1.toAdd ∈ Ioc a b ∧ f z ≤ c := by
  constructor
  · intro le z pos
    have m : z ∈ TimeGroup.rect a b univ := by
      by_contra hm
      have h := le z
      rw [bar_notMem _ _ hm] at h
      exact pos.not_ge h
    refine ⟨m.1,(le z).trans ?_⟩
    rw [bar_mem _ _ m,max_eq_left hc]
  · intro h z
    rcases le_or_gt (f z) 0 with H|H
    · exact H.trans (Profile.nonneg_apply ..)
    have m : z ∈ TimeGroup.rect a b univ := ⟨(h z H).1, mem_univ _⟩
    rw [bar_mem _ _ m,max_eq_left hc]
    exact (h z H).2

lemma exists_slab (f : Profile G) :
    ∃ b > 0, ∃ c > 0, f ≤ slab (-b) b c := by
  have ct : Continuous (fun z : TimeGroup G => |z.1.toAdd|) := by fun_prop
  obtain ⟨x,hx⟩ := f.hasCompactSupport.bddAbove_image ct.continuousOn
  obtain ⟨k,hk⟩ := f.bdd
  refine ⟨max x 0 + 1, by positivity, max k 1, by positivity, (le_slab (by positivity)).mpr ?_⟩
  intro z pos
  have h : |z.1.toAdd| < max x 0 + 1 :=
    (hx ⟨z, subset_tsupport _ pos.ne', rfl⟩).trans_lt
      ((le_max_left ..).trans_lt (lt_add_one _))
  exact ⟨⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩,
    (le_abs_self _).trans ((hk z).trans (le_max_left ..))⟩

lemma slab_mono {a a' b b' c c' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') (hc : c ≤ c') (hc0 : 0 ≤ c) :
    slab (G := G) a b c ≤ slab a' b' c' := by
  rw [le_slab (hc0.trans hc)]
  intro z pos
  have h := (le_slab hc0).mp le_rfl z pos
  exact ⟨Ioc_subset_Ioc ha hb h.1,h.2.trans hc⟩

variable {L : ℝ}

lemma Box.disjoint_profile (B C : Box L) (h : Disjoint B.band.region C.band.region) :
    Disjoint (B.profile (G := G)) C.profile := by
  rw [disjoint_iff_inf_le]
  intro z
  exact not_lt.mp fun hz => disjoint_left.mp h
    ((Box.bar_pos_iff ..).mp (lt_min_iff.mp hz).1).1
    ((Box.bar_pos_iff ..).mp (lt_min_iff.mp hz).2).1

namespace FBand.Partition

variable {s : Finset (FBand L)} {a b c : ℝ} {f : Profile G}

lemma sup_clip (ps : Partition s a b) (hc : 0 < c) (hf : f ≤ slab a b c) :
    s.sup (fun I => f ⊓ (Box.mk I c hc).profile) = f := by
  refine le_antisymm (Finset.sup_le fun _ _ => inf_le_left) ?_
  intro z
  rcases le_or_gt (f z) 0 with h|h
  · exact h.trans (Profile.nonneg_apply ..)
  obtain ⟨hm,hc'⟩ := (le_slab hc.le).mp hf z h
  obtain ⟨I,hI,hz⟩ := (ps.mem _).mpr hm
  refine le_trans ?_ (Finset.le_sup (f := fun I => f ⊓ (Box.mk I c hc).profile) hI z)
  rw [Profile.inf_apply,Box.profile,Box.bar_mem _ _ ⟨hz,mem_univ _⟩]
  exact le_min le_rfl hc'

lemma sup_slab (ps : Partition s a b) (hc : 0 < c) :
    s.sup (fun I => (Box.mk I c hc).profile (G := G)) = slab a b c := by
  apply le_antisymm
  · refine Finset.sup_le fun I hI => (le_slab hc.le).mpr fun z h => ?_
    have hz := (Box.bar_pos_iff ..).mp h
    exact ⟨ps.subset hI hz.1,(Box.bar_mem _ _ hz).le⟩
  · exact (ps.sup_clip hc le_rfl).ge.trans (Finset.sup_mono_fun fun _ _ => inf_le_right)

lemma pairwise_clip (ps : Partition s a b) (hc : 0 < c) (f : Profile G) :
    (s : Set (FBand L)).PairwiseDisjoint (fun I => f ⊓ (Box.mk I c hc).profile) :=
  fun _ hi _ hj ne => (Box.disjoint_profile _ _ (ps.disjoint hi hj ne)).mono
    inf_le_right inf_le_right

variable {B : Box L} (ps : Partition s B.band.lo B.band.hi)

include ps

lemma sup_clip_box (hf : f ≤ B.profile) :
    s.sup (fun I => f ⊓ (B.withBand I).profile) = f :=
  ps.sup_clip B.pos hf

lemma box_le {I} (hi : I ∈ s) : B.withBand I ≤ B :=
  ⟨(FBand.region_subset_iff ..).mp (ps.subset hi),le_rfl⟩

lemma sum_box_mass : ∑ I ∈ s, (B.withBand I).mass = B.mass :=
  (Finset.mul_sum ..).symm.trans (congrArg (B.age * ·) ps.sum_len)

lemma sum_box_moment : ∑ I ∈ s, (B.withBand I).moment = B.moment :=
  (Finset.mul_sum ..).symm.trans (congrArg (B.age * ·) ps.sum_moment)

end FBand.Partition

lemma disjoint_sup_sum_induction {α M ι : Type*} [DistribLattice α] [OrderBot α]
    [AddCommMonoid M] {s : Finset ι} {f : ι → α} {m : ι → M} {p : α → M → Prop}
    (pd : (s : Set ι).PairwiseDisjoint f)
    (bot : p ⊥ 0)
    (sup : ∀ a b c d, Disjoint a b → p a c → p b d → p (a ⊔ b) (c+d))
    (hs : ∀ i ∈ s, p (f i) (m i)) :
    p (s.sup f) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sup_insert,Finset.sum_insert hi]
    have hst : s ⊆ insert i s := Finset.subset_insert _ _
    refine sup _ _ _ _ (Finset.disjoint_sup_right.mpr ?_) (hs i (by simp))
      (ih (fun _ hj _ hk ne => pd (hst hj) (hst hk) ne) (fun _ hj => hs _ (hst hj)))
    exact fun j hj => pd (show i ∈ insert i s by simp) (hst hj) (by rintro rfl; contradiction)

lemma disjoint_sup_induction {α ι : Type*} [DistribLattice α] [OrderBot α]
    {s : Finset ι} {f : ι → α} {p : α → Prop}
    (pd : (s : Set ι).PairwiseDisjoint f)
    (bot : p ⊥)
    (sup : ∀ a b, Disjoint a b → p a → p b → p (a ⊔ b))
    (hs : ∀ i ∈ s, p (f i)) :
    p (s.sup f) :=
  disjoint_sup_sum_induction (m := fun _ => (0 : ℝ)) (p := fun a _ => p a)
    pd bot (fun a b _ _ => sup a b) hs

namespace Box

/-- A profile is a disjoint union of its clippings on a partition. -/
lemma exists_cover (pos : 0 < L) (f : Profile G) :
    ∃ a b, ∃ s : Finset (FBand L), FBand.Partition s a b ∧
      ∃ c, ∃ hc : 0 < c,
        s.sup (fun I => f ⊓ (Box.mk I c hc).profile) = f := by
  obtain ⟨b,hb,c,hc,hf⟩ := exists_slab f
  obtain ⟨s,ps⟩ := FBand.exists_partition (show -b ≤ b by linarith) pos
  exact ⟨_,_,s,ps,c,hc,ps.sup_clip hc hf⟩

/-- Induction by boxes and disjoint unions. -/
lemma cover_induction (pos : 0 < L) {P : Profile G → Prop}
    (box : ∀ (B : Box L) (f : Profile G), f ≤ B.profile → P f)
    (sup : ∀ f g, Disjoint f g → P f → P g → P (f ⊔ g))
    (f) : P f := by
  obtain ⟨_,_,s,ps,c,hc,e⟩ := exists_cover pos f
  rw [← e]
  refine disjoint_sup_induction (ps.pairwise_clip hc f) ?_ sup
    (fun _ _ => box _ _ inf_le_right)
  exact box ⟨⟨0,L,pos,by simp⟩,c,hc⟩ _ bot_le

/-- If `P` holds on tiny clippings of `f` and passes to disjoint suprema,
then it holds on `f`. -/
lemma tiny_induction (pos : 0 < L) {ε : ℝ} (he : 0 < ε) {f : Profile G} {P : Profile G → Prop}
    (zero : P 0)
    (box : ∀ B : Box L, B.mass ≤ ε → P (f ⊓ B.profile))
    (sup : ∀ f g, Disjoint f g → P f → P g → P (f ⊔ g)) :
    P f := by
  obtain ⟨b,hb,c,hc,hf⟩ := exists_slab f
  obtain ⟨s,ps,small⟩ := FBand.exists_partition_small
    (show -b ≤ b by linarith) pos (div_pos he hc)
  rw [← ps.sup_clip hc hf]
  exact disjoint_sup_induction (ps.pairwise_clip hc f) zero sup
    (fun I hi => box _ ((le_div_iff₀' hc).mp (small I hi)))

end Box

end OAI.NumberTheory.Langlands.ArithmeticIntersections

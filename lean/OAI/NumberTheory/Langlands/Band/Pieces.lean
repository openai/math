module

public import OAI.NumberTheory.Langlands.BandGrid
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Strip decomposition of a band

The `PiecesLE` bound via grid cuts is equivalent to bounding the number
of (maximal) segments per fiber. In particular the factor two in the
definition exactly pays for both endpoints.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Band

variable {G H ι : Type*} {J K : Band G} {g : G} {a b s m n : ℝ}

/-- A maximal interval in a fiber. -/
structure IsSegment (J : Band G) (g : G) (a b : ℝ) : Prop where
  lt : a < b
  mem : Set.Ico a b ⊆ J.fiber g
  stop : b ∉ J.fiber g
  left (t : ℝ) : t < a → ∃ u ∈ Set.Ico t a, u ∉ J.fiber g

namespace IsSegment

lemma start (h : J.IsSegment g a b) : a ∈ J.fiber g := h.mem ⟨le_rfl, h.lt⟩

lemma left_le (h : J.IsSegment g a b) {t}
    (hm : Set.Ico t a ⊆ J.fiber g) : a ≤ t := by
  by_contra! hta
  obtain ⟨u, hu, hnot⟩ := h.left t hta
  exact hnot (hm hu)

lemma unique {a' b'} (h : J.IsSegment g a b) (h' : J.IsSegment g a' b')
    (ha : a ≤ b') (ha' : a' ≤ b) : a = a' ∧ b = b' :=
  ⟨le_antisymm (h.left_le fun _ ht => h'.mem ⟨ht.1, ht.2.trans_le ha⟩)
      (h'.left_le fun _ ht => h.mem ⟨ht.1, ht.2.trans_le ha'⟩),
    le_antisymm (le_of_not_gt fun hb => h'.stop (h.mem ⟨ha, hb⟩))
      (le_of_not_gt fun hb => h.stop (h'.mem ⟨ha', hb⟩))⟩

lemma cuts (h : J.IsSegment g a b) {C} (hC : IsGrid C (fun s => (s, g) ∈ J)) :
    a ∈ C ∧ b ∈ C := by
  constructor
  · obtain ⟨s, hs⟩ := exists_lt a
    obtain ⟨u, hu, hnot⟩ := h.left s hs
    obtain ⟨c, hc, -, hca, hm⟩ := hC.cross hu.2.le (fun he => hnot (he.mpr h.start))
    rwa [hca.antisymm (h.left_le fun t ht =>
      (hm t ⟨ht.1, ht.2.le⟩).mpr h.start)] at hc
  · obtain ⟨c, hc, hac, hcb, hm⟩ := hC.cross h.lt.le (fun he => h.stop (he.mp h.start))
    rcases hcb.eq_or_lt with rfl|hlt
    · exact hc
    · exact (h.stop ((hm c ⟨le_rfl, hcb⟩).mp (h.mem ⟨hac.le, hlt⟩))).elim

end IsSegment

lemma exists_isSegment (hs : (s, g) ∈ J) : ∃ a b, J.IsSegment g a b ∧ s ∈ Set.Ico a b := by
  classical
  obtain ⟨C, hC⟩ := (J.compactStep_fiber g).exists_grid
  -- Extend to the left as far as possible (among grid points).
  let A := C.filter (fun c => c ≤ s ∧ Set.Icc c s ⊆ J.fiber g)
  have back (t : ℝ) (ht : t ≤ s) (h : Set.Icc t s ⊆ J.fiber g) :
      ∃ c ∈ A, c ≤ t := by
    obtain ⟨u, hut, hu⟩ := (J.compactStep_fiber g).exists_left_eq t
    obtain ⟨c, hc, -, hct, hm⟩ :=
      hC.cross hut.le (fun he => hu.mp (he.mpr (h ⟨le_rfl, ht⟩)))
    refine ⟨c, Finset.mem_filter.mpr ⟨hc, hct.trans ht, ?_⟩, hct⟩
    rintro v ⟨hcv, hvs⟩
    rcases le_total v t with hv|hv
    · exact (hm v ⟨hcv, hv⟩).mpr (h ⟨le_rfl, ht⟩)
    · exact h ⟨hv, hvs⟩
  obtain ⟨c, hc, -⟩ := back s le_rfl (by simpa)
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image A (fun x => x) ⟨c, hc⟩
  obtain ⟨-, has, ham⟩ := Finset.mem_filter.mp ha
  -- Extend to the first failure on the right.
  let B := C.filter (fun c => s < c ∧ (c, g) ∉ J)
  have stop (t : ℝ) (hst : s ≤ t) (ht : (t, g) ∉ J) : ∃ c ∈ B, c ≤ t := by
    obtain ⟨c, hc, hsc, hct, hm⟩ := hC.cross hst (fun he => ht (he.mp hs))
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, hsc, fun h =>
      ht ((hm c ⟨le_rfl, hct⟩).mp h)⟩, hct⟩
  obtain ⟨u, hsu, hu⟩ := (J.compactStep_fiber g).exists_right_eq s
  obtain ⟨d, hd, -⟩ := stop u hsu.le hu.mp
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image B (fun x => x) ⟨d, hd⟩
  obtain ⟨-, hsb, hbnot⟩ := Finset.mem_filter.mp hb
  refine ⟨a, b, ⟨lt_of_le_of_lt has hsb, ?_, hbnot, ?_⟩, has, hsb⟩
  · rintro t ⟨hat, htb⟩
    rcases le_total t s with ht|ht
    · exact ham ⟨hat, ht⟩
    by_contra hnot
    obtain ⟨e, he, het⟩ := stop t ht hnot
    exact htb.not_ge ((hbmin _ he).trans het)
  · intro t hta
    by_contra! hmem
    have : Set.Icc t s ⊆ J.fiber g := by
      rintro v ⟨htv, hvs⟩
      rcases lt_or_ge v a with hv|hv
      · exact hmem v ⟨htv, hv⟩
      · exact ham ⟨hv, hvs⟩
    obtain ⟨e, he, het⟩ := back t (hta.le.trans has) this
    exact hta.not_ge ((hamin _ he).trans het)

lemma finite_segments (J : Band G) (g) :
    {p : ℝ × ℝ | J.IsSegment g p.1 p.2}.Finite := by
  obtain ⟨C, hC⟩ := (J.compactStep_fiber g).exists_grid
  exact (C ×ˢ C).finite_toSet.subset
    (fun _ h => Finset.mem_product.mpr (IsSegment.cuts h hC))

/-- Maximal segments in one fiber. -/
def segments (J : Band G) (g : G) : Finset (ℝ × ℝ) :=
  (finite_segments J g).toFinset

@[simp] lemma mem_segments {p} : p ∈ J.segments g ↔ J.IsSegment g p.1 p.2 :=
  Set.Finite.mem_toFinset _

lemma mem_iff_segments : (s, g) ∈ J ↔ ∃ p ∈ J.segments g, s ∈ Set.Ico p.1 p.2 := by
  constructor
  · intro hs
    obtain ⟨a, b, h, hs'⟩ := exists_isSegment hs
    exact ⟨(a,b), mem_segments.mpr h, hs'⟩
  · rintro ⟨_, hp, hs⟩
    exact (mem_segments.mp hp).mem hs

lemma PiecesLE.card_segments (h : J.PiecesLE m) (g : G) : ((J.segments g).card : ℝ) ≤ m := by
  obtain ⟨C, hC, hCm⟩ := h g
  let S := J.segments g
  have hf : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := by
    intro p hp q hq he
    have hp' := mem_segments.mp hp
    have hq' := mem_segments.mp hq
    exact Prod.ext he (hp'.unique hq' (he.trans_le hq'.lt.le) (he.symm.trans_le hp'.lt.le)).2
  have hs : Set.InjOn Prod.snd (S : Set (ℝ × ℝ)) := by
    intro p hp q hq he
    have hp' := mem_segments.mp hp
    have hq' := mem_segments.mp hq
    exact Prod.ext (hp'.unique hq' (hp'.lt.le.trans_eq he) (hq'.lt.le.trans_eq he.symm)).1 he
  have hd : Disjoint (S.image Prod.fst) (S.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro a haf has
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp haf
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp has
    exact (mem_segments.mp hq).stop (he.symm ▸ (mem_segments.mp hp).start)
  have hsub : S.image Prod.fst ∪ S.image Prod.snd ⊆ C := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha|ha <;>
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    · exact ((mem_segments.mp hp).cuts hC).1
    · exact ((mem_segments.mp hp).cuts hC).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hf,
    Finset.card_image_of_injOn hs] at hc
  change (S.card : ℝ) ≤ m
  have hc' : (S.card : ℝ) + S.card ≤ C.card := by exact_mod_cast hc
  linarith

/-- Fiberwise cover by intervals (no disjointness required). -/
lemma piecesLE_of_intervals (S : G → Finset ι) (a b : G → ι → ℝ)
    (hm : ∀ g, ((S g).card : ℝ) ≤ m)
    (hc : ∀ s g, (s, g) ∈ J ↔ ∃ i ∈ S g, s ∈ Set.Ico (a g i) (b g i)) :
    J.PiecesLE m := by
  intro g
  refine ⟨(S g).image (a g) ∪ (S g).image (b g), ?_, ?_⟩
  · intro s t h
    simp only [hc]
    apply propext
    refine exists_congr fun i => and_congr_right fun hi => ?_
    simp only [Set.mem_Ico, ← not_le,
      h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (a g) hi)),
      h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (b g) hi))]
  · have hc' := (Finset.card_union_le ((S g).image (a g)) ((S g).image (b g))).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    rw [two_mul]
    exact le_trans (by exact_mod_cast hc') (add_le_add (hm g) (hm g))

lemma piecesLE_iff : J.PiecesLE m ↔ ∀ g, ((J.segments g).card : ℝ) ≤ m :=
  ⟨PiecesLE.card_segments, fun h => piecesLE_of_intervals J.segments (fun _ => Prod.fst)
    (fun _ => Prod.snd) h (fun _ _ => mem_iff_segments)⟩

lemma exists_piecesLE (J : Band G) : ∃ m, J.PiecesLE m := by
  obtain ⟨C, hC⟩ := J.compactStep.exists_grid
  exact ⟨C.card / 2, fun g => ⟨C, hC.map (· g), by linarith⟩⟩

lemma piecesLE_bot : (⊥ : Band G).PiecesLE 0 :=
  fun _ => ⟨∅, fun _ _ _ => rfl, by simp⟩

lemma piecesLE_Ico (a b) : (Ico a b : Band G).PiecesLE 1 :=
  piecesLE_of_intervals (fun _ => {()}) (fun _ _ => a) (fun _ _ => b) (by simp) (by simp)

namespace PiecesLE

lemma mono (h : J.PiecesLE m) (hm : m ≤ n) : J.PiecesLE n :=
  piecesLE_iff.mpr fun g => (h.card_segments g).trans hm

lemma nonneg [Nonempty G] (h : J.PiecesLE m) : 0 ≤ m := by
  inhabit G
  exact (Nat.cast_nonneg _).trans (h.card_segments default)

lemma comap (h : J.PiecesLE m) (e : H → G) : (J.comap e).PiecesLE m :=
  fun x => h (e x)

lemma onLabels (h : J.PiecesLE m) (S) : (J.onLabels S).PiecesLE m := by
  intro g
  obtain ⟨C, hC, hm⟩ := h g
  exact ⟨C, hC.map (· ∧ g ∈ S), hm⟩

lemma shift (h : J.PiecesLE m) (t : ℝ) (e : G ≃ H) : (J.shift t e).PiecesLE m := by
  intro g
  obtain ⟨C, hC, hm⟩ := h (e.symm g)
  refine ⟨C.image (· + t), ?_, (Nat.cast_le.mpr Finset.card_image_le).trans hm⟩
  intro s u hs
  refine hC (fun c hc => ?_)
  rw [le_sub_iff_add_le, le_sub_iff_add_le]
  exact hs _ (Finset.mem_image_of_mem _ hc)

private lemma binary (h : J.PiecesLE m) (k : K.PiecesLE n)
    (f : Prop → Prop → Prop) {L : Band G}
    (he : ∀ p, p ∈ L ↔ f (p ∈ J) (p ∈ K)) : L.PiecesLE (m + n) := by
  intro g
  obtain ⟨C, hC, hm⟩ := h g
  obtain ⟨D, hD, hn⟩ := k g
  refine ⟨C ∪ D, ?_, ?_⟩
  · intro s t hs
    have hj := hC.mono Finset.subset_union_left hs
    have hk := hD.mono Finset.subset_union_right hs
    dsimp only at *
    rw [he, he, hj, hk]
  · rw [mul_add]
    exact le_trans (by exact_mod_cast Finset.card_union_le C D) (add_le_add hm hn)

lemma sup (h : J.PiecesLE m) (k : K.PiecesLE n) : (J ⊔ K).PiecesLE (m + n) :=
  binary h k Or (fun _ => .rfl)

lemma inf (h : J.PiecesLE m) (k : K.PiecesLE n) : (J ⊓ K).PiecesLE (m + n) :=
  binary h k And (fun _ => .rfl)

lemma sdiff (h : J.PiecesLE m) (k : K.PiecesLE n) : (J \ K).PiecesLE (m + n) :=
  binary h k (fun p q => p ∧ ¬q) (fun _ => .rfl)

lemma inf_Ico (h : J.PiecesLE m) (a b : ℝ) : (J ⊓ Ico a b).PiecesLE m := by
  apply piecesLE_of_intervals J.segments (fun _ p => max p.1 a) (fun _ p => min p.2 b)
    h.card_segments
  intro s g
  rw [mem_inf, mem_iff_segments, mem_Ico]
  simp only [← Set.Ico_inter_Ico, Set.mem_inter_iff]
  simp only [← and_assoc, exists_and_right]

end PiecesLE

lemma piecesLE_one (g : G) (a b) : (one g a b).PiecesLE 1 :=
  (piecesLE_Ico a b).onLabels _

/-- Coordinates of a strip. -/
@[ext] structure Strip (G : Type*) where
  g : G
  a : ℝ
  b : ℝ

/-- The associated single-label band. -/
def Strip.band (p : Strip G) : Band G := one p.g p.a p.b

@[simp] lemma Strip.mem_band {p : Strip G} {x : ℝ × G} :
    x ∈ p.band ↔ x.1 ∈ Set.Ico p.a p.b ∧ x.2 = p.g := Iff.rfl

variable [Finite G]

def stripEquiv (G : Type*) : (Σ _ : G, ℝ × ℝ) ≃ Strip G where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  invFun p := ⟨p.g, p.a, p.b⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The strip decomposition of the band. -/
def strips (J : Band G) : Finset (Strip G) :=
  letI := Fintype.ofFinite G
  (Finset.univ.sigma J.segments).map (stripEquiv G).toEmbedding

@[simp] lemma mem_strips {p} : p ∈ J.strips ↔ J.IsSegment p.g p.a p.b := by
  let := Fintype.ofFinite G
  rcases p with ⟨g,a,b⟩
  change (stripEquiv G).toEmbedding ⟨g,a,b⟩ ∈ _ ↔ _
  rw [strips, Finset.mem_map', Finset.mem_sigma]
  simp

lemma strip_le {p} (hp : p ∈ J.strips) : p.band ≤ J := by
  rintro ⟨s,g⟩ h
  have : g = p.g := h.2
  subst g
  exact (mem_strips.mp hp).mem h.1

lemma sup_strips (J : Band G) : J.strips.sup Strip.band = J := by
  refine le_antisymm (Finset.sup_le (fun _ hp => strip_le hp)) ?_
  rw [le_iff]
  intro s g hs
  obtain ⟨a, b, h, hm⟩ := exists_isSegment hs
  exact mem_finset_sup.mpr ⟨⟨g,a,b⟩, mem_strips.mpr h, hm, rfl⟩

lemma pairwiseDisjoint_strips (J : Band G) :
    (J.strips : Set (Strip G)).PairwiseDisjoint Strip.band := by
  intro p hp q hq hne
  apply disjoint_iff.mpr
  rintro s g ⟨hsp, hgp⟩ ⟨hsq, hgq⟩
  have hg := hgp.symm.trans hgq
  have hp' := mem_strips.mp hp
  rw [hg] at hp'
  have he := hp'.unique (mem_strips.mp hq) (hsp.1.trans hsq.2.le) (hsq.1.trans hsp.2.le)
  exact hne (Strip.ext hg he.1 he.2)

lemma PiecesLE.card_strips (h : J.PiecesLE m) :
    (J.strips.card : ℝ) ≤ Nat.card G * m := by
  let := Fintype.ofFinite G
  rw [strips, Finset.card_map, Finset.card_sigma, Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum fun g _ => h.card_segments g)
  simp [Nat.card_eq_fintype_card]

end OAI.NumberTheory.Langlands.Band

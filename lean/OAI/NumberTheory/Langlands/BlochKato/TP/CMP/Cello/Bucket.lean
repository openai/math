module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Query

/-!
# Buckets across a row

As in II `TR:cell-row`, group the X or Y queries for a given state
across all faces in the base. Bucket labels on a nonroot vertex:
* ⊥ if absent, or using a free index at an optional vertex
  (one outside the packed set without a further cap restriction);
* the node otherwise.

In particular flexible vertices with restricted cap are allowed
besides the packed ones; when present in a query their exact nodes
are recorded. These are for the variation on deletion.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

abbrev Bucket {D : Deck} (A : Pack D) :=
  Vec (A.leaves D.base) (WithBot (Node D))

variable {D : Deck} {A : Pack D} {I J : Finset ℕ}
variable {d : Dial D} {p q : Query A J} {b : Bucket A} {i : ℕ}

abbrev Pack.baseLeaves (A : Pack D) := A.leaves D.base

lemma Pack.leaf_packed (hi : i ∈ A.leaves A.U) : i ∈ A.baseLeaves :=
  A.leaves_mono A.sub hi

namespace Dial

def flex (d : Dial D) := D.base.filter (fun i => d.cap i < Free.T + 1)

def optional (d : Dial D) (A : Pack D) := A.baseLeaves \ (A.U ∪ d.flex)

lemma optional_out (hi : i ∈ d.optional A) : i ∉ A.U :=
  fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)

lemma optional_allows (hi : i ∈ d.optional A) {p : Node D} (hp : p.s = 0)
    {x : ℝ} (hx : x ∈ p.hull) : d.Allows A i x := by
  obtain ⟨hl,hu⟩ := Node.hull_free hp hx
  refine ⟨Pack.band_outside (optional_out hi) hl d.low_le, hu.trans (le_of_not_gt fun h => ?_)⟩
  obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hi
  exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨A.leaves_sub _ hb,h⟩))

def bucket (d : Dial D) (q : Query A J) : Bucket A :=
  Vec.of _ fun i =>
    if i ∉ A.leaves J ∨ i ∈ d.optional A ∧ (q i).s = 0 then ⊥ else ↑(q i)

lemma bucket_eq (hi : i ∈ A.baseLeaves) :
    d.bucket q i =
      if i ∉ A.leaves J ∨ i ∈ d.optional A ∧ (q i).s = 0 then ⊥ else ↑(q i) :=
  Vec.of_apply hi _

lemma bucket_bot (hi : i ∈ A.baseLeaves) : d.bucket q i = ⊥ ↔
    i ∉ A.leaves J ∨ i ∈ d.optional A ∧ (q i).s = 0 := by
  rw [bucket_eq hi]
  split <;> simp_all

lemma of_ne (hi : i ∈ A.baseLeaves) (hne : d.bucket q i ≠ ⊥) :
    i ∈ A.leaves J ∧ (i ∈ d.optional A → (q i).s ≠ 0) ∧ d.bucket q i = ↑(q i) := by
  rw [bucket_eq hi] at *
  split at hne
  · contradiction
  · rename_i h
    rw [ite_eq_right h]
    push Not at h
    exact ⟨h.1,h.2,rfl⟩

lemma free_of_bot (hi : i ∈ A.baseLeaves) (hj : i ∈ A.leaves J)
    (hb : d.bucket q i = ⊥) : i ∈ d.optional A ∧ (q i).s = 0 :=
  ((bucket_bot hi).mp hb).resolve_left (not_not_intro hj)

lemma bucket_mono (d : Dial D) (h : p ≤ q) : d.bucket p ≤ d.bucket q := by
  refine Vec.le_iff.mpr (fun i hi => ?_)
  by_cases he : d.bucket p i = ⊥
  · rw [he]
    exact bot_le
  obtain ⟨hj,hp,e⟩ := of_ne hi he
  have hq : d.bucket q i ≠ ⊥ := by
    intro hb
    obtain ⟨ho,hz⟩ := free_of_bot hi hj hb
    exact hp ho (Nat.eq_zero_of_le_zero ((Node.s_mono (Vec.val_le h i)).trans_eq hz))
  rw [e,(of_ne hi hq).2.2]
  exact WithBot.coe_le_coe.mpr (Vec.val_le h i)

lemma bucket_project (d : Dial D) (q : Query A J) (h : I ⊆ J) :
    d.bucket (q.project I) ≤ d.bucket q := by
  refine Vec.le_iff.mpr (fun i hi => ?_)
  by_cases hj : i ∈ A.leaves I
  · rw [bucket_eq hi, bucket_eq hi, q.project_apply hj]
    simp [hj,A.leaves_mono h hj]
  · rw [(bucket_bot hi).mpr (.inl hj)]
    exact bot_le

end Dial

open scoped Classical

namespace Bucket

def valAt (b : Bucket A) (i : ℕ) := WithBot.unbotD (Node.freeEnd D) (b i)

lemma val_bot (h : b i = ⊥) : b.valAt i = Node.freeEnd D := by simp [valAt,h]

lemma val_coe (h : b i ≠ ⊥) : (b.valAt i : WithBot (Node D)) = b i := by
  obtain ⟨z,hz⟩ := WithBot.ne_bot_iff_exists.mp h
  rw [valAt, ← hz, WithBot.unbotD_coe]

def fixed (b : Bucket A) := A.baseLeaves.filter (fun i => b i ≠ ⊥)
def core (b : Bucket A) := insert A.r b.fixed
def free (b : Bucket A) (d : Dial D) := (d.optional A).filter (fun i => b i = ⊥)

lemma mem_fixed : i ∈ b.fixed ↔ i ∈ A.baseLeaves ∧ b i ≠ ⊥ := Finset.mem_filter

lemma mem_core : i ∈ b.core ↔ i = A.r ∨ i ∈ b.fixed := Finset.mem_insert

lemma core_root (b : Bucket A) : A.r ∈ b.core := mem_core.mpr (.inl rfl)

lemma mem_free : i ∈ b.free d ↔ i ∈ d.optional A ∧ b i = ⊥ := Finset.mem_filter

lemma free_leaf (hi : i ∈ b.free d) : i ∈ A.baseLeaves :=
  (Finset.mem_sdiff.mp (mem_free.mp hi).1).1

lemma free_not_core (hi : i ∈ b.free d) : i ∉ b.core := by
  intro hcore
  have hf := (mem_core.mp hcore).resolve_left (Pack.mem_leaves.mp (free_leaf hi)).1
  exact (mem_fixed.mp hf).2 (mem_free.mp hi).2

/-- Shape on which the bucket appears. -/
def Live (b : Bucket A) (d : Dial D) (J : Finset ℕ) : Prop :=
  b.core ⊆ J ∧ J ⊆ b.core ∪ b.free d

lemma Live.root (h : b.Live d J) : A.r ∈ J := h.1 b.core_root

lemma Live.sub (h : b.Live d J) : J ⊆ D.base := by
  intro i hi
  rcases Finset.mem_union.mp (h.2 hi) with hc|hf
  · rcases mem_core.mp hc with rfl|hfix
    · exact A.mem
    exact A.leaves_sub _ (mem_fixed.mp hfix).1
  exact A.leaves_sub _ (free_leaf hf)

lemma Live.fixed (h : b.Live d J) : b.fixed ⊆ A.leaves J :=
  fun _ hi => Pack.mem_leaves.mpr ⟨(Pack.mem_leaves.mp (mem_fixed.mp hi).1).1,
    h.1 (mem_core.mpr (.inr hi))⟩

lemma Live.cases (h : b.Live d J) (hi : i ∈ A.leaves J) :
    i ∈ b.fixed ∨ i ∈ b.free d :=
  (Finset.mem_union.mp (h.2 (A.leaves_sub _ hi))).imp_left
    (fun hc => (mem_core.mp hc).resolve_left (Pack.mem_leaves.mp hi).1)

/-- Canonical query, top representative. -/
def peak (b : Bucket A) (J : Finset ℕ) : Query A J := Vec.of _ b.valAt

lemma peak_apply (b : Bucket A) (hi : i ∈ A.leaves J) : b.peak J i = b.valAt i :=
  Vec.of_apply hi _

lemma peak_project (b : Bucket A) (h : I ⊆ J) :
    (b.peak J).project I = b.peak I :=
  Vec.ext (fun i hi => by rw [Query.project_apply _ hi,
    peak_apply _ hi, peak_apply _ (A.leaves_mono h hi)])

def Matches (b : Bucket A) (d : Dial D) (q : Query A J) : Prop := d.bucket q = b

namespace Matches

lemma data (m : b.Matches d q) (hi : i ∈ b.fixed) :
    i ∈ A.leaves J ∧ q i = b.valAt i ∧ (i ∈ d.optional A → (b.valAt i).s ≠ 0) := by
  unfold Matches at m
  subst b
  obtain ⟨hb,hn⟩ := mem_fixed.mp hi
  obtain ⟨hj,hq,e⟩ := Dial.of_ne hb hn
  rw [valAt,e,WithBot.unbotD_coe]
  exact ⟨hj,rfl,hq⟩

lemma live (m : b.Matches d q) (hsub : J ⊆ D.base) (hr : A.r ∈ J) : b.Live d J := by
  constructor
  · intro i hi
    rcases mem_core.mp hi with rfl|hi
    · exact hr
    exact A.leaves_sub _ (m.data hi).1
  intro i hi
  by_cases he : i = A.r
  · exact Finset.mem_union_left _ (mem_core.mpr (.inl he))
  have hj := Pack.mem_leaves.mpr ⟨he,hi⟩
  have hb := A.leaves_mono hsub hj
  by_cases hz : b i = ⊥
  · have ho := (Dial.free_of_bot hb hj (m.symm ▸ hz)).1
    exact Finset.mem_union_right _ (mem_free.mpr ⟨ho,hz⟩)
  · exact Finset.mem_union_left _ (mem_core.mpr (.inr (mem_fixed.mpr ⟨hb,hz⟩)))

lemma free_s (m : b.Matches d q) (hi : i ∈ A.leaves J) (hf : i ∈ b.free d) :
    (q i).s = 0 :=
  (Dial.free_of_bot (free_leaf hf) hi (m.symm ▸ (mem_free.mp hf).2)).2

lemma le_peak (m : b.Matches d q) (h : b.Live d J) : q ≤ b.peak J := by
  refine Vec.le_iff.mpr fun i hi => ?_
  rw [b.peak_apply hi]
  rcases h.cases hi with hf|hf
  · exact (m.data hf).2.1.le
  · rw [val_bot (mem_free.mp hf).2]
    exact Node.le_freeEnd.mpr (m.free_s hi hf)

lemma sum_eq {R : Type*} [AddCommMonoid R] (f : Node D → R)
    (hz : ∀ p : Node D, p.s = 0 → f p = 0)
    (m : b.Matches d q) (h : b.Live d J) :
    ∑ i ∈ A.leaves J, f (q i) = ∑ i ∈ b.fixed, f (b.valAt i) := by
  rw [← Finset.sum_subset h.fixed]
  · exact Finset.sum_congr rfl fun i hi => by rw [(m.data hi).2.1]
  · exact fun i hi hn => hz _ (m.free_s hi ((h.cases hi).resolve_left hn))

end Matches

def charge (b : Bucket A) := ∑ i ∈ b.fixed, (b.valAt i).charge

def fee (b : Bucket A) := ∑ i ∈ b.fixed, (b.valAt i).fee

lemma Matches.charge_eq (m : b.Matches d q) (h : b.Live d J) :
    q.charge = b.charge := m.sum_eq _ (fun _ => Node.charge_eq_zero.mpr) h

lemma Matches.fee_eq (m : b.Matches d q) (h : b.Live d J) :
    q.fee = b.fee := m.sum_eq _ (fun _ => Node.fee_free) h

lemma matches_of (h : b.Live d J)
    (hfix : ∀ i ∈ b.fixed, q i = b.valAt i)
    (hpos : ∀ i ∈ b.fixed, i ∈ d.optional A → (b.valAt i).s ≠ 0)
    (hfree : ∀ i ∈ A.leaves J, i ∈ b.free d → (q i).s = 0) :
    b.Matches d q := by
  refine Vec.ext fun i hi => ?_
  by_cases hz : b i = ⊥
  · rw [hz, Dial.bucket_bot hi]
    by_cases hj : i ∈ A.leaves J
    · have hf := (h.cases hj).resolve_left (fun he => (mem_fixed.mp he).2 hz)
      exact .inr ⟨(mem_free.mp hf).1,hfree i hj hf⟩
    · exact .inl hj
  · have hf := mem_fixed.mpr ⟨hi,hz⟩
    rw [Dial.bucket_eq hi,hfix i hf, ite_eq_right, val_coe hz]
    rintro (hn|⟨ho,he⟩)
    · exact hn (h.fixed hf)
    · exact hpos i hf ho he

end Bucket

namespace Dial

/-- Row downset: false for X, true for Y. -/
def Wanted (d : Dial D) (o : Bool) (q : Query A J) : Prop :=
  match o with
  | false => d.X q
  | true => d.Y q

variable {o : Bool}

lemma Wanted.x (h : d.Wanted o q) : d.X q := by
  cases o
  · exact h
  · exact Y.x h

lemma Wanted.lower (h : d.Wanted o q) (hle : p ≤ q) : d.Wanted o p := by
  cases o
  · exact X.lower h hle
  · exact Y.lower h hle

lemma Wanted.project (h : d.Wanted o q) (ha : A.U ⊆ I) (hi : I ⊆ J) :
    d.Wanted o (q.project I) := by
  cases o
  · exact X.project h ha hi
  · exact Y.project h ha hi

def Admits (d : Dial D) (o : Bool) (b : Bucket A) : Prop :=
  ∃ J, J ⊆ D.base ∧ ∃ q : Query A J, d.Wanted o q ∧ b.Matches d q

lemma Wanted.admits (h : d.Wanted o q) (hj : J ⊆ D.base) : d.Admits o (d.bucket q) :=
  ⟨J,hj,q,h,rfl⟩

lemma finite_admits (d : Dial D) (o : Bool) (A : Pack D) :
    {b : Bucket A | d.Admits o b}.Finite := by
  have hf : (⋃ J ∈ D.base.powerset, d.bucket '' {q : Query A J | d.X q}).Finite :=
    D.base.powerset.finite_toSet.biUnion (fun J _ => (d.finite_x A J).image _)
  exact hf.subset (by
    rintro b ⟨J,hj,q,h,m⟩
    exact Set.mem_iUnion₂.mpr ⟨J,Finset.mem_powerset.mpr hj,q,h.x,m⟩)

namespace Admits

open Bucket

variable (ad : d.Admits o b)
include ad

lemma witness : ∃ J, b.Live d J ∧ ∃ q : Query A J, d.Wanted o q ∧ b.Matches d q := by
  obtain ⟨J,hj,q,h,m⟩ := ad
  exact ⟨J,m.live hj (h.x.pack A.root),q,h,m⟩

lemma packed : A.leaves A.U ⊆ b.fixed := by
  obtain ⟨J,hl,q,h,_⟩ := ad.witness
  intro i hi
  exact (hl.cases (A.leaves_mono h.x.pack hi)).resolve_right (fun hf =>
    optional_out (mem_free.mp hf).1 (A.leaves_sub _ hi))

lemma pack : A.U ⊆ b.core := by
  intro i hi
  by_cases e : i = A.r
  · rw [e]; exact b.core_root
  · exact mem_core.mpr (.inr (ad.packed (Pack.mem_leaves.mpr ⟨e,hi⟩)))

lemma positive (hi : i ∈ b.fixed) (ho : i ∈ d.optional A) : (b.valAt i).s ≠ 0 := by
  obtain ⟨_,_,_,_,m⟩ := ad
  exact (m.data hi).2.2 ho

lemma not_flex_pos (hi : i ∈ b.fixed) (hn : i ∉ d.flex) : (b.valAt i).s ≠ 0 := by
  by_cases hp : i ∈ A.U
  · obtain ⟨_,_,_,h,m⟩ := ad
    rw [← (m.data hi).2.1]
    exact h.x.packed (Pack.mem_leaves.mpr
      ⟨(Pack.mem_leaves.mp (mem_fixed.mp hi).1).1,hp⟩)
  · exact ad.positive hi (Finset.mem_sdiff.mpr ⟨(mem_fixed.mp hi).1, by simp [hp,hn]⟩)

lemma fixed_or_free (hi : i ∈ A.baseLeaves) (hn : i ∉ d.flex) :
    i ∈ b.fixed ∨ i ∈ b.free d := by
  by_cases hp : i ∈ A.U
  · exact .inl (ad.packed (Pack.mem_leaves.mpr ⟨(Pack.mem_leaves.mp hi).1,hp⟩))
  by_cases hz : b i = ⊥
  · exact .inr (mem_free.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hi, by simp [hp,hn]⟩,hz⟩)
  · exact .inl (mem_fixed.mpr ⟨hi,hz⟩)

lemma card (h : b.Live d J) :
    D.n ≤ J.card + d.flex.card + (b.free d).card := by
  have hs : D.base ⊆ J ∪ d.flex ∪ b.free d := by
    intro i hi
    simp only [Finset.mem_union]
    by_cases hf : i ∈ d.flex
    · exact .inl (.inr hf)
    by_cases he : i = A.r
    · exact .inl (.inl (he ▸ h.root))
    rcases ad.fixed_or_free (Pack.mem_leaves.mpr ⟨he,hi⟩) hf with hi|hi
    · exact .inl (.inl (A.leaves_sub _ (h.fixed hi)))
    · exact .inr hi
  exact (Finset.card_le_card hs).trans
    ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl))

lemma fee : b.fee ≤ d.budget := by
  obtain ⟨_,hl,q,h,m⟩ := ad.witness
  rw [← m.fee_eq hl]
  exact h.x.fee

lemma allows (hi : i ∈ b.fixed) (x : ℝ) (hx : x ∈ (b.valAt i).hull) :
    d.Allows A i x := by
  obtain ⟨_,_,_,h,m⟩ := ad
  exact h.x.leaves _ (m.data hi).1 x (by rwa [(m.data hi).2.1])

lemma wants (m : b.Matches d q) (hl : b.Live d J) : d.Wanted o q := by
  obtain ⟨_,_,_,h,m'⟩ := ad.witness
  have hx : d.X q := by
    refine ⟨ad.pack.trans hl.1, h.x.root, fun i hi => ?_, by rw [m.fee_eq hl]; exact ad.fee⟩
    rcases hl.cases hi with hf|hf
    · rw [(m.data hf).2.1]
      exact ad.allows hf
    · exact fun _ h => optional_allows (mem_free.mp hf).1 (m.free_s hi hf) h
  cases o
  · exact hx
  · obtain ⟨B,_,ht⟩ := h
    exact ⟨B,hx,ht.congr fun i hi =>
      (m.data (ad.packed hi)).2.1.trans (m'.data (ad.packed hi)).2.1.symm⟩

lemma matches_peak (hl : b.Live d J) : b.Matches d (b.peak J) :=
  matches_of hl (fun _ hi => b.peak_apply (hl.fixed hi)) (fun _ => ad.positive)
    (fun i hi hf => by rw [peak_apply _ hi, val_bot (mem_free.mp hf).2, Node.freeEnd_s])

lemma peak (hl : b.Live d J) : d.Wanted o (b.peak J) :=
  ad.wants (ad.matches_peak hl) hl

/-- On a face where the bucket occurs, its queries just vary the
layer-zero entries on active free leaves. In particular the entire
rectangular block is present. -/
lemma block (hl : b.Live d J) :
    d.Wanted o q ∧ d.bucket q = b ↔ q ≤ b.peak J ∧
      ∀ i ∈ b.fixed, q i = b.peak J i := by
  constructor
  · rintro ⟨_,m : b.Matches d q⟩
    exact ⟨m.le_peak hl, fun _ hi =>
      (m.data hi).2.1.trans (peak_apply b (hl.fixed hi)).symm⟩
  · rintro ⟨hle,hf⟩
    suffices m : b.Matches d q from ⟨ad.wants m hl, m⟩
    refine matches_of hl (fun i hi => (hf i hi).trans (peak_apply b (hl.fixed hi)))
      (fun _ => ad.positive) (fun i hi hfree => Node.le_freeEnd.mp ?_)
    exact (Vec.val_le hle i).trans_eq (by rw [peak_apply _ hi, val_bot (mem_free.mp hfree).2])

end Admits
end Dial

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

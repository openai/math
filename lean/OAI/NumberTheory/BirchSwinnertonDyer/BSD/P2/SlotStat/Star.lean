module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Cover

/-!
# Star polynomial with unknown coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open BSD.SharedCat Filter Finset Twist
open scoped Classical

variable {I P S : Type*} [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
  [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
variable {b : SlotStat (Twist I P S)} {s t v : Finset I} {q k : ℤ} {c : ℝ}
variable {Ω : Set (Twist I P S)} {D E : Twist I P S} {i j : I}
variable {ps qs : List (Cut (Twist I P S))} {A : Cut (Twist I P S)}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

/-- Inertia up to and including the boundary. -/
structure Full (K : b.Kit) (Ω : Set T) (s : Finset I) (ps : List (Cut T))
    (q : ℤ) : Prop extends Stable Ω s where
  lower {D : T} {t : Finset I} : t ⊆ s → D ∈ Ω → (-D).BigOn t 0 →
    b.Floor ps D (q + t.card)
  upper {D : T} {t : Finset I} : t ⊆ s → D ∈ Ω → D.BigOn t 0 →
    b.Ceil ps D (q + s.card - t.card)

structure Panel (K : b.Kit) (Ω : Set T) (s : Finset I) (ps : List (Cut T))
    (q : ℤ) (c : ℝ) : Prop extends Full K Ω s ps q, Normal b Ω s ps q c

variable {K : b.Kit}

lemma Full.stage {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat (Twist I P S)} {s : Finset I} {q : ℤ} {Ω : Set (Twist I P S)}
    {ps : List (Cut (Twist I P S))} {K : b.Kit}
    (h : Full K Ω s ps q) : Stage K Ω s ps q :=
  ⟨h.toStable,fun ht hD hr => h.lower ht hD hr.big,fun ht hD hr => h.upper ht hD hr.big⟩

lemma Panel.canvas (h : Panel K Ω s ps q c) : Canvas K Ω s ps q c :=
  ⟨h.stage, h.toNormal⟩

/-- Width polynomial identity on a band of stars (center i,
leaves s), with nonnegative coefficients a. -/
structure Script (f : T → ℝ) (s : Finset I) (i : I)
    (c : ℝ) (D : T) (a : I → ℝ) : Prop where
  nonneg : ∀ j ∈ s, 0 ≤ a j
  eq {E : T} : Band (insert i s) D E →
    f E = c * volume (insert i s) E - ∑ j ∈ s, a j * volume (s.erase j) E

namespace Panel

variable (h : Panel K Ω (insert i s) ps q c) (hi : i ∉ s)
include h hi

/-- Sign on the reference locus. Leaf j can count both ways. -/
lemma sign (hD : D ∈ Ω) (hn : D.seam.NullOn s) (hj : j ∈ s)
    (hz : D.width j = 0) :
    0 ≤ (c * volume (insert i s) D - b.signed q ps D) * volume (s.erase j) D := by
  by_cases hv : volume (s.erase j) D = 0
  · simp [hv]
  rw [volume_erase (mem_insert_of_mem hj : j ∈ insert i s), hz, zero_mul,
    mul_zero, zero_sub, neg_mul, neg_mul_eq_mul_neg]
  obtain ⟨t,ht,v,hv,hc,hl,hr,hx⟩ := split_signs hv
  have ht' := insert_subset hj (ht.trans (erase_subset ..))
  have hv' := insert_subset hj (hv.trans (erase_subset ..))
  have hnt := mt (@ht j) (notMem_erase _ _)
  have hnv := mt (@hv j) (notMem_erase _ _)
  apply K.signed_sign (insert j t).card
  · apply h.lower (ht'.trans (subset_insert ..)) hD
    refine .of_null (hn.neg.mono ht') ?_
    simp only [mem_coe, forall_mem_insert]
    exact ⟨by simp [hz],fun _ ha => (hl _ ha).le⟩
  · refine (h.upper (hv'.trans (subset_insert ..)) hD (.of_null (hn.mono hv') ?_)).mono ?_
    · simp only [mem_coe, forall_mem_insert]
      exact ⟨hz.ge,fun _ ha => (hr _ ha).le⟩
    · rw [card_insert_of_notMem hi,card_insert_of_notMem hnt,card_insert_of_notMem hnv]
      have := card_erase_add_one hj
      omega
  · simpa [hnt,pow_succ] using hx

/-- Width polynomial for a star. -/
lemma script (hD : D ∈ Ω) (hn : D.seam.NullOn s) :
    ∃ a, Script (b.signed q ps) s i c D a := by
  let g (E) := c * volume (insert i s) E - b.signed q ps E
  have sing : (insert i s) \ s = {i} := by ext; simp; grind
  -- Leaf difference from covering by s.
  obtain ⟨a,ha,he⟩ := correction_terms (D := D) (s := s) (f := g) K.mass_surj
    ((K.flexible q ps).volume_sub _ _)
    (fun _ hb _ hj =>
      h.sign hi (h.band hD (hb.mono (subset_insert ..))) (by rwa [hb.seam]) hj)
    (fun x _ hb => h.canvas.cover_zero (h.band hD (hb.mono (subset_insert ..)))
      (subset_insert ..) (by simp [sing]) x)
  refine ⟨a,ha,fun {E} hb => ?_⟩
  -- Central independence from covering by i.
  let x := E.pole i - D.pole i
  have hi' : i ∈ insert i s := mem_insert_self ..
  have hz : mixed {i} (fun _ => x) g E = 0 :=
    h.canvas.cover_zero (h.band hD hb) (singleton_subset_iff.mpr hi')
      (by simpa [hi,hb.seam]) _
  rw [mixed_erase (mem_singleton_self i),erase_singleton,mixed_empty,sub_eq_zero] at hz
  have hb' : Band s D (E - unary i x) := by
    simpa [hi] using ((hb.sub hi' x).erase (i := i) (by simp [x]))
  apply Eq.symm
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add']
  change g E = _
  rw [hz,he _ hb']
  exact sum_congr rfl fun j _ => by rw [volume_sub (by simp [hi])]

end Panel

/-- Two fee entries. -/
lemma Slack.arm {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {D : Twist I P S} {i j : I}
    {u z : ℝ} {w : I → ℝ} (ne : i ≠ j)
    (ha : Allowance (D.seam i j) u z)
    (hu : u < w i) (hz : z < w j) : Slack D.seam {i,j} w := by
  -- As for the pair test in [Stats](../Synthetic/Stats.lean).
  let r (x y : I) := if x = y then 0 else if x = i then u else z
  refine ⟨r,.mk_of_finite (Set.toFinite _) ?_,?_⟩
  · simp [r,ne,ne.symm,ha]
    simpa using ha.rev
  · simp only [SeamTuple.due_finset]
    simp [r,ne,ne.symm,hu,hz]

lemma Room.pos {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {s : Finset I} {D : Twist I P S} {i : I}
    (h : Room D s) (hi : i ∈ s) : 0 < D.width i :=
  let ⟨_,hb,hw⟩ := h
  (hb.due_nonneg hi).trans_lt (hw i hi)

/-- Extend widths to make an interior point. -/
lemma Kit.extend (K : b.Kit) (ht : t ⊆ s) {w}
    (h : Slack D.seam t w) :
    ∃ E, Band s D E ∧ Room E s ∧ ∀ i ∈ t, E.width i = w i := by
  obtain ⟨r,hr⟩ := h.expand K.cheap (s \ t)
  obtain ⟨E,hb,hw⟩ := Band.exists_widths K.mass_surj D s
    (fun i => if i ∈ t then w i else r i + 1)
  have he (i) (hi : i ∈ t) : E.width i = w i := by simpa [hi] using hw i (ht hi)
  refine ⟨E,hb,?_,he⟩
  rw [Room,hb.seam]
  rw [union_comm,sdiff_union_of_subset ht] at hr
  apply hr _ (fun i hi => (he i hi).ge)
  intro i hi
  rw [hw i (mem_sdiff.mp hi).1, _root_.ite_eq_right (mem_sdiff.mp hi).2]
  exact lt_add_one _

open scoped Topology

/-- Bound a coefficient by testing positive volume with widths
just above the allowances. -/
lemma Panel.bound {a : I → ℝ} (h : Panel K Ω (insert i s) ps q c)
    (hi : i ∉ s) (hD : D ∈ Ω) (ha : Script (b.signed q ps) s i c D a)
    (hj : j ∈ s) {u z : ℝ} (hw : Allowance (D.seam i j) u z) :
    a j ≤ c * (u*z) := by
  have hl (r : ℝ) : Tendsto (fun e => r+e) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
    simpa using tendsto_const_nhds (x := r) |>.add
      (show Tendsto (fun e => e) (𝓝[>] (0 : ℝ)) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds)
  apply ge_of_tendsto (((hl u).mul (hl z)).const_mul c)
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  have ne : j ≠ i := ne_of_mem_of_not_mem hj hi
  let w (k) := (if k = i then u else z) + e
  obtain ⟨E,hb,hr,he⟩ := K.extend (s := insert i s) (by simp [hj])
    (Slack.arm (w := w) ne.symm hw (by simpa [w]) (by simpa [w,ne]))
  have hpos k : 0 < volume (s.erase k) E :=
    prod_pos fun _ hx => hr.pos (mem_insert_of_mem (mem_erase.mp hx).2)
  apply le_of_mul_le_mul_right _ (hpos j)
  calc
    _ ≤ ∑ k ∈ s, a k * volume (s.erase k) E :=
      single_le_sum (f := fun k => a k * volume (s.erase k) E)
        (fun _ hk => mul_nonneg (ha.nonneg _ hk) (hpos _).le) hj
    _ ≤ c * volume (insert i s) E :=
      sub_nonneg.mp ((ha.eq hb) ▸ h.stage.nonneg_room (h.band hD hb) hr)
    _ = _ := by
      rw [volume_insert hi, volume_erase hj, he i (by simp), he j (by simp)]
      simp [w,ne,mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

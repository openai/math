module
public import OAI.NumberTheory.BSD.C04.Panel
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks

import Mathlib.Algebra.BigOperators.Field
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.Panel

variable {L G H ι : Type*}

section Mass

/-- If masses add up correctly for every partition, the mass of a piece is forced.
Proved via doubling (maximal discrepancy is zero). -/
lemma mass_eq [Infinite G] {w M : ℝ} (hw : 0 < w) (f : G → ℝ → ℝ)
    (hb : ∀ g t, f g t ∈ Set.Icc 0 M)
    (hf : ∀ (s : Finset G) (d : G → ℝ), (∑ g ∈ s, max (d g) 0) = w →
      ∑ g ∈ s, f g (d g) = M)
    (g : G) (t : ℝ) (ht : t ∈ Set.Icc 0 w) : f g t = M * (t / w) := by
  classical
  let e (i : G) (a : ℝ) := f i a - M * (a / w)
  have flip {i j : G} (hij : i ≠ j) {a : ℝ} (ha : a ∈ Set.Icc 0 w) :
      e i a = -e j (w - a) := by
    have h := hf {i,j} (fun k => if k = i then a else w - a)
    simp [hij, hij.symm, max_eq_left ha.1,
      max_eq_left (sub_nonneg.mpr ha.2)] at h
    unfold e
    cash
  have label (i j : G) {a : ℝ} (ha : a ∈ Set.Icc 0 w) : e i a = e j a := by
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({i,j} : Finset G)
    simp at hk
    rw [flip (Ne.symm hk.1) ha, flip (Ne.symm hk.2) ha]
  have twice (i : G) {a : ℝ} (ha : 0 ≤ a) (ha2 : 2 * a ≤ w) :
      2 * e i a = e i (2 * a) := by
    obtain ⟨j, hji⟩ := exists_ne i
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({i,j} : Finset G)
    simp at hk
    have h := hf {i,j,k} (fun l => if l = k then w - 2 * a else a)
    simp [hji.symm, (Ne.symm hk.1), (Ne.symm hk.2), max_eq_left ha,
      max_eq_left (sub_nonneg.mpr ha2)] at h
    specialize h (by ring)
    rw [flip (Ne.symm hk.1) (a := 2 * a) ⟨by cash, ha2⟩]
    have h' := label i j (a := a) ⟨ha, by cash⟩
    unfold e at *
    cash only [h, h', hw]
  let S := (fun a => |e g a|) '' (Set.Icc 0 w)
  have hS : BddAbove S := by
    use M
    rintro _ ⟨a, ⟨ha, haw⟩, rfl⟩
    change |e g a| ≤ M
    have h0 : 0 ≤ M := (hb g a).1.trans (hb g a).2
    have h : M * (a / w) ≤ M := mul_le_of_le_one_right h0 ((div_le_one hw).mpr haw)
    have h' : 0 ≤ M * (a / w) := mul_nonneg h0 (div_nonneg ha hw.le)
    unfold e
    cash only [h, h', ha, haw, hw, (hb g a).1, (hb g a).2]
  have half {a : ℝ} (ha : 0 ≤ a) (ha2 : 2 * a ≤ w) : |e g a| ≤ sSup S / 2 := by
    have h : |e g (2 * a)| ≤ sSup S := le_csSup hS ⟨_, ⟨by cash, ha2⟩, rfl⟩
    rw [← twice g ha ha2, abs_mul, abs_of_pos (by cash : (0 : ℝ) < 2)] at h
    cash only [h]
  have h : sSup S ≤ sSup S / 2 := by
    apply csSup_le (show S.Nonempty from ⟨_, _, ht, rfl⟩)
    rintro _ ⟨a, ha, rfl⟩
    change |e g a| ≤ _
    rcases le_total (2 * a) w with h|h
    · exact half ha.1 h
    obtain ⟨j, hj⟩ := exists_ne g
    rw [label g j ha, flip hj ha, abs_neg]
    exact half (sub_nonneg.mpr ha.2) (by cash only [h])
  have h' : |e g t| ≤ sSup S := le_csSup hS ⟨_, ht, rfl⟩
  exact sub_eq_zero.mp (show e g t = 0 by cash only [h, h'])

end Mass

variable [RankLat L] (P : Panel L G)

section Blocks

/-- Depth fractions on a list of total depth at most the width. -/
lemma sum_fractions {w : ℝ} (hw : 0 < w) (c : ℝ) (s : Finset ι) (d : ι → ℝ)
    (h : (∑ i ∈ s, max (d i) 0) ≤ w) :
    (∑ i ∈ s, c * min 1 (max (d i) 0 / w)) = c * ((∑ i ∈ s, max (d i) 0) / w) := by
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [min_eq_right]
  rw [div_le_one hw]
  exact (Finset.single_le_sum (f := fun j => max (d j) 0)
    (fun _ _ => le_max_right ..) hi).trans h

lemma sum_len_pkt (s : Finset ι) (g : ι → G) (d : ι → ℝ)
    (h : (∑ i ∈ s, max (d i) 0) ≤ P.width) :
    (∑ i ∈ s, len (P.pkt (g i) (d i))) =
      total L * ((∑ i ∈ s, max (d i) 0) / P.width) := by
  simp_rw [P.len_pkt, len_top]
  exact sum_fractions P.pos _ _ _ h

lemma redundancy_pkt (s : Finset ι) (g : ι → G) (d : ι → ℝ) (hg : Set.InjOn g s)
    (h : (∑ i ∈ s, max (d i) 0) ≤ P.width) :
    redundancy s (fun i => P.pkt (g i) (d i)) = 0 := by
  rw [redundancy, P.sum_len_pkt _ _ _ h, P.law_image hg, len_top,
    min_eq_right ((div_le_one P.pos).mpr h), sub_self]

lemma len_sup_of_le {s : Finset G} {d : G → ℝ} (h : (∑ g ∈ s, max (d g) 0) ≤ P.width)
    {x : G → L} (hx : ∀ g ∈ s, x g ≤ P.pkt g (d g)) :
    len (s.sup x) = ∑ g ∈ s, len (x g) :=
  (sub_eq_zero.mp (show redundancy s x = 0 from
    ((redundancy_mono hx).trans_eq (P.redundancy_pkt s id _ (Set.injOn_id _) h)).antisymm
      (redundancy_nonneg _ _))).symm

/-- The direct partition supplied by distinct labels of total depth exactly width. -/
def blocks [Fintype ι] (g : ι ↪ G) (d : ι → ℝ)
    (h : (∑ i, max (d i) 0) = P.width) : ShaFiniteness.Blocks L ι where
  block i := P.pkt (g i) (d i)
  cover := by
    apply eq_of_len_eq le_top
    have h' := P.law_image (s := Finset.univ) g.injective.injOn d
    rw [h, div_self P.pos.ne', min_self, mul_one] at h'
    simpa [Finset.sup_eq_iSup] using h'
  mass := by rw [P.sum_len_pkt _ _ _ h.le, h, div_self P.pos.ne', mul_one]

@[simp] lemma blocks_block [Fintype ι] (g : ι ↪ G) (d : ι → ℝ)
    (h : (∑ i, max (d i) 0) = P.width) (i : ι) :
    (P.blocks g d h).block i = P.pkt (g i) (d i) := rfl

def finBlocks (s : Finset G) (d : G → ℝ) (h : (∑ g ∈ s, max (d g) 0) = P.width) :
    ShaFiniteness.Blocks L s :=
  P.blocks ⟨Subtype.val, Subtype.val_injective⟩ (fun i : s => d i)
    ((Finset.sum_attach s (fun g => max (d g) 0)).trans h)

@[simp] lemma finBlocks_block (s : Finset G) (d : G → ℝ)
    (h : (∑ g ∈ s, max (d g) 0) = P.width) (i : s) :
    (P.finBlocks s d h).block i = P.pkt i (d i) := rfl

lemma stable_iff_split (x : L) :
    P.Stable x ↔ ∀ s d h, (P.finBlocks s d h).Split x := by
  simp only [Stable, ShaFiniteness.Blocks.Split, ShaFiniteness.Blocks.glue, finBlocks_block, iSup_subtype,
    inf_comm _ x, Finset.sup_eq_iSup]

lemma isClosed_stable : IsClosed {x | P.Stable x} := by
  simp only [stable_iff_split, Set.ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun d => isClosed_iInter fun h =>
    (P.finBlocks s d h).isClosed_split

@[simp] lemma stable_bot : P.Stable ⊥ :=
  (P.stable_iff_split _).mpr fun _ _ _ => ShaFiniteness.Blocks.split_bot _

@[simp] lemma stable_top : P.Stable ⊤ :=
  (P.stable_iff_split _).mpr fun _ _ _ => ShaFiniteness.Blocks.split_top _

namespace Stable

variable {P} {x y : L}

lemma split_finBlocks (hx : P.Stable x) (s : Finset G) (d : G → ℝ)
    (h : (∑ g ∈ s, max (d g) 0) = P.width) :
    (P.finBlocks s d h).Split x := (P.stable_iff_split _).mp hx ..

lemma inf (hx : P.Stable x) (hy : P.Stable y) : P.Stable (x ⊓ y) :=
  (P.stable_iff_split _).mpr fun _ _ _ => (hx.split_finBlocks ..).inf (hy.split_finBlocks ..)

lemma sup (hx : P.Stable x) (hy : P.Stable y) : P.Stable (x ⊔ y) :=
  (P.stable_iff_split _).mpr fun _ _ _ => (hx.split_finBlocks ..).sup (hy.split_finBlocks ..)

lemma finset_inf {s : Finset ι} {f : ι → L} (h : ∀ i ∈ s, P.Stable (f i)) :
    P.Stable (s.inf f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.inf_insert]
    exact (h _ (by simp)).inf (ih fun _ hi => h _ (by simp [hi]))

private lemma iInf' {f : ι → L} (h : ∀ i, P.Stable (f i)) : P.Stable (⨅ i, f i) := by
  have e : (⨅ i, f i) = ⨅ s : Finset ι, s.inf f := by
    refine le_antisymm (le_iInf fun _ => Finset.le_inf fun i _ => iInf_le f i)
      (le_iInf fun i => ?_)
    exact iInf_le_of_le ({i} : Finset ι) (by simp)
  rw [e]
  exact P.isClosed_stable.mem_of_tendsto
    (tendsto_atTop_iInf (f := fun s : Finset ι => s.inf f)
      fun _ _ hs => Finset.inf_mono hs)
    (.of_forall fun _ => finset_inf fun i _ => h i)

lemma iInf {α : Sort*} {f : α → L} (h : ∀ i, P.Stable (f i)) :
    P.Stable (⨅ i, f i) := by
  have e : (⨅ i, f i) = ⨅ x : Set.range f, x.val := by
    refine le_antisymm (le_iInf ?_) (le_iInf fun i => ?_)
    · rintro ⟨_, i, rfl⟩; exact iInf_le f i
    · exact iInf_le (fun x : Set.range f => x.val) ⟨_, i, rfl⟩
  rw [e]
  apply iInf'
  rintro ⟨_, i, rfl⟩; exact h i

lemma iSup {α : Sort*} {f : α → L} (h : ∀ i, P.Stable (f i)) :
    P.Stable (⨆ i, f i) :=
  (P.stable_iff_split _).mpr fun _ _ _ =>
    ShaFiniteness.Blocks.Split.iSup fun i => (h i).split_finBlocks ..

lemma finset_sup {s : Finset ι} {f : ι → L} (h : ∀ i ∈ s, P.Stable (f i)) :
    P.Stable (s.sup f) := by
  rw [Finset.sup_eq_iSup]
  exact iSup fun i => iSup (h i)

end Stable

end Blocks

variable {P} {x y : L}

lemma stable_of_le (h : ∀ g t, len x * min 1 (max t 0 / P.width) ≤ len (x ⊓ P.pkt g t)) :
    P.Stable x := by
  intro s d hd
  apply eq_of_len (Finset.sup_le fun _ _ => inf_le_left)
  rw [P.len_sup_of_le hd.le (fun _ _ => inf_le_right)]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => h i (d i))
  rw [sum_fractions P.pos _ _ _ hd.le, hd, div_self P.pos.ne', mul_one]

variable [Infinite G]

lemma Stable.len_inf_pkt (hx : P.Stable x) (g : G) (t : ℝ) :
    len (x ⊓ P.pkt g t) = len x * min 1 (max t 0 / P.width) := by
  rcases le_total t 0 with h|h
  · rw [P.pkt_of_nonpos _ h, max_eq_right h]; simp
  rw [max_eq_left h]
  rcases le_total P.width t with h'|h'
  · rw [P.pkt_of_ge _ h', min_eq_left ((one_le_div P.pos).mpr h')]
    simp
  rw [min_eq_right ((div_le_one P.pos).mpr h')]
  apply mass_eq P.pos (f := fun g t => len (x ⊓ P.pkt g t)) _ _ g t ⟨h,h'⟩
  · exact fun _ _ => ⟨P.len_nonneg _, len_mono inf_le_left⟩
  · intro s d hd
    rw [← P.len_sup_of_le hd.le (fun _ _ => inf_le_right), hx s d hd]

theorem stable_iff_le :
    P.Stable x ↔ ∀ g t, len x * min 1 (max t 0 / P.width) ≤ len (x ⊓ P.pkt g t) :=
  ⟨fun h g t => (h.len_inf_pkt g t).ge, stable_of_le⟩

theorem Comm.symm {Q : Panel L H} (h : P.Comm Q) : Q.Comm P := by
  intro g t
  apply stable_of_le
  intro i a
  rw [inf_comm (P.pkt _ _), (h i a).len_inf_pkt, P.len_pkt, Q.len_pkt]
  exact (mul_right_comm ..).le

lemma Stable.split_blocks (hx : P.Stable x) [Fintype ι] (g : ι ↪ G) (d : ι → ℝ)
    (h : (∑ i, max (d i) 0) = P.width) : (P.blocks g d h).Split x := by
  rw [ShaFiniteness.Blocks.split_iff_len]
  simp_rw [blocks_block, inf_comm _ x, hx.len_inf_pkt]
  rw [sum_fractions P.pos _ _ _ h.le, h, div_self P.pos.ne', mul_one]

variable (P)

omit [Infinite G] in
/-- A single fresh packet complements any finite span. -/
lemma isCompl_span {s : Finset G} (d : G → ℝ) {g : G} (hg : g ∉ s) :
    IsCompl (s.sup fun i => P.pkt i (d i))
      (P.pkt g (P.width - ∑ i ∈ s, max (d i) 0)) := by
  classical
  let a := ∑ i ∈ s, max (d i) 0
  rcases le_total P.width a with h|h
  · rw [P.span h, P.pkt_of_nonpos _ (sub_nonpos.mpr h)]
    exact isCompl_top_bot
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => le_max_right ..
  let X := s.sup fun i => P.pkt i (d i)
  let Y := P.pkt g (P.width - a)
  change IsCompl X Y
  have cover : Y ⊔ X = ⊤ := by
    let e := Function.update d g (P.width - a)
    have eg : e g = P.width - a := Function.update_self ..
    have es i (hi : i ∈ s) : e i = d i :=
      Function.update_of_ne (by rintro rfl; contradiction) ..
    have hsum : (∑ i ∈ s, max (e i) 0) = a :=
      Finset.sum_congr rfl fun i hi => by rw [es i hi]
    have hspan : (s.sup fun i => P.pkt i (e i)) = X :=
      Finset.sup_congr rfl fun i hi => by rw [es i hi]
    have hd : (∑ i ∈ insert g s, max (e i) 0) = P.width := by
      rw [Finset.sum_insert hg, hsum, eg, max_eq_left (sub_nonneg.mpr h), sub_add_cancel]
    have := P.span hd.ge
    rw [Finset.sup_insert, hspan, eg] at this
    exact this
  suffices Y ⊓ X = ⊥ from (show IsCompl Y X from
    ⟨disjoint_iff.mpr this, codisjoint_iff.mpr cover⟩).symm
  have hy : len Y = len (⊤ : L) * ((P.width - a) / P.width) :=
    P.len_pkt_of_mem _ ⟨sub_nonneg.mpr h, sub_le_self _ ha⟩
  have hx : len X = len (⊤ : L) * (a / P.width) := by
    unfold X; rw [P.law, min_eq_right ((div_le_one P.pos).mpr h)]
  have hv := len_val Y X
  rw [cover, hy, hx, ← mul_add, ← add_div, sub_add_cancel, div_self P.pos.ne', mul_one] at hv
  symm
  apply eq_of_len_eq bot_le
  rw [P.len_bot]
  cash only [hv]

omit [Infinite G] in
lemma isCompl_pkt {g i : G} (h : g ≠ i) (t : ℝ) :
    IsCompl (P.pkt g t) (P.pkt i (P.width - t)) := by
  rcases le_total t 0 with ht|ht
  · rw [P.pkt_of_nonpos _ ht, P.pkt_of_ge _ (by cash only [ht] : P.width ≤ P.width - t)]
    exact isCompl_bot_top
  simpa [max_eq_left ht] using
    P.isCompl_span (s := {g}) (g := i) (fun _ => t) (by simp [h.symm])

namespace Stable
variable {P}

private lemma len_sup_inf (hx : P.Stable x) (s : Finset G) (d : G → ℝ)
    (h : (∑ g ∈ s, max (d g) 0) ≤ P.width) :
    len (s.sup fun g => x ⊓ P.pkt g (d g)) =
      len x * ((∑ g ∈ s, max (d g) 0) / P.width) := by
  rw [P.len_sup_of_le h (fun _ _ => inf_le_right)]
  simp_rw [hx.len_inf_pkt]
  exact sum_fractions P.pos _ _ _ h

lemma len_inf_span (hx : P.Stable x) (s : Finset G) (d : G → ℝ) :
    len (x ⊓ (s.sup fun g => P.pkt g (d g))) =
      len x * min 1 ((∑ g ∈ s, max (d g) 0) / P.width) := by
  let a := ∑ g ∈ s, max (d g) 0
  rcases le_total P.width a with h|h
  · rw [P.span h, inf_top_eq, min_eq_left ((one_le_div P.pos).mpr h), mul_one]
  rw [min_eq_right ((div_le_one P.pos).mpr h)]
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset s
    let U := s.sup fun g => P.pkt g (d g)
    let V := P.pkt g (P.width - a)
    have hdis : Disjoint (x ⊓ U) (x ⊓ V) :=
      (P.isCompl_span d hg).disjoint.mono inf_le_right inf_le_right
    have le : len (x ⊓ U) + len (x ⊓ V) ≤ len x := by
      rw [← len_val, hdis.eq_bot, P.len_bot]
      simpa using (len_mono (show (x ⊓ U) ⊔ (x ⊓ V) ≤ x from
        sup_le inf_le_left inf_le_left))
    have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => le_max_right ..
    have hv : len (x ⊓ V) = len x - len x * (a / P.width) := by
      unfold V
      rw [hx.len_inf_pkt, max_eq_left (sub_nonneg.mpr h),
        min_eq_right ((div_le_one P.pos).mpr (sub_le_self _ ha)), sub_div,
        div_self P.pos.ne', mul_sub, mul_one]
    rw [hv] at le
    change len (x ⊓ U) ≤ len x * (a / P.width)
    cash only [le]
  · rw [← hx.len_sup_inf s d h]
    exact len_mono (Finset.sup_le fun i hi =>
      inf_le_inf le_rfl (Finset.le_sup (f := fun i => P.pkt i (d i)) hi))

lemma inf_span (hx : P.Stable x) (s : Finset G) (d : G → ℝ) :
    x ⊓ (s.sup fun g => P.pkt g (d g)) = s.sup fun g => x ⊓ P.pkt g (d g) := by
  have hle : (s.sup fun g => x ⊓ P.pkt g (d g)) ≤ x ⊓ (s.sup fun g => P.pkt g (d g)) :=
    Finset.sup_le fun g hg => inf_le_inf le_rfl (Finset.le_sup (f := fun g => P.pkt g (d g)) hg)
  let a := ∑ g ∈ s, max (d g) 0
  rcases le_total a P.width with h|h
  · symm
    apply eq_of_len_eq hle
    rw [hx.len_inf_span, hx.len_sup_inf s d h, min_eq_right ((div_le_one P.pos).mpr h)]
  apply le_antisymm _ hle
  have ha := P.pos.trans_le h
  let r := P.width / a
  have hr : r ≤ 1 := (div_le_one ha).mpr h
  have hr' : 0 < r := div_pos P.pos ha
  let e := fun g => r * max (d g) 0
  have he : (∑ g ∈ s, max (e g) 0) = P.width := by
    have h0 (g) : max (e g) 0 = r * max (d g) 0 :=
      max_eq_left (mul_nonneg hr'.le (le_max_right ..))
    simp_rw [h0]
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ ha.ne'
  apply inf_le_of_left_le
  calc
    x = s.sup fun g => x ⊓ P.pkt g (e g) := (hx s e he).symm
    _ ≤ _ := Finset.sup_mono_fun fun g _ => by
      refine inf_le_inf le_rfl ?_
      rcases le_total (d g) 0 with hd|hd
      · simp [e, max_eq_right hd]
      · apply P.mono
        unfold e
        rw [max_eq_left hd]
        exact mul_le_of_le_one_left hd hr

end Stable

lemma exists_finBlocks_pkt (g : G) (t : ℝ) :
    ∃ s d h i, (P.finBlocks s d h).block i = P.pkt g t := by
  classical
  obtain ⟨j, hj⟩ := exists_ne g
  rcases le_total t P.width with h|h
  · let d : G → ℝ := fun k => if k = g then t else P.width - max t 0
    have hsum : (∑ k ∈ ({g,j} : Finset G), max (d k) 0) = P.width := by
      simp [d, hj, hj.symm,
        max_eq_left (sub_nonneg.mpr (max_le h P.pos.le))]
    exact ⟨_, _, hsum, ⟨g, by simp⟩, by simp [d]⟩
  · have hsum : (∑ _k ∈ ({g} : Finset G), max P.width 0) = P.width := by
      simp [P.pos.le]
    exact ⟨_, fun _ => P.width, hsum, ⟨g, by simp⟩, by simp [P.pkt_of_ge _ h]⟩

namespace Stable

variable {P}

lemma pkt_inf_iSup {α : Sort*} {f : α → L} (h : ∀ i, P.Stable (f i)) (g : G) (t : ℝ) :
    P.pkt g t ⊓ (⨆ i, f i) = ⨆ i, P.pkt g t ⊓ f i := by
  obtain ⟨s,d,e,k,hk⟩ := P.exists_finBlocks_pkt g t
  rw [← hk]
  exact ShaFiniteness.Blocks.Split.block_inf_iSup (fun i => (h i).split_finBlocks ..) _

lemma pkt_inf_sup (hx : P.Stable x) (hy : P.Stable y) (g : G) (t : ℝ) :
    P.pkt g t ⊓ (x ⊔ y) = (P.pkt g t ⊓ x) ⊔ (P.pkt g t ⊓ y) := by
  obtain ⟨s,d,e,k,hk⟩ := P.exists_finBlocks_pkt g t
  rw [← hk]
  exact (hx.split_finBlocks ..).block_inf_sup (hy.split_finBlocks ..) _

end Stable

end OAI.NumberTheory.BSD.Panel

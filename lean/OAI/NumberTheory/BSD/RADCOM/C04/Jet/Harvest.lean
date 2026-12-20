module
import OAI.NumberTheory.BSD.RADCOM.C04.First.Paint
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Rig
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Thumb
import OAI.NumberTheory.BSD.RADCOM.C04.First.FeeBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Fronts

/-!
# Harvesting many prefix cuts at the cost of one wide bare box
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First OAI.NumberTheory.HeckeWeil.AR C04.FA Tape Set Filter Topology
open scoped ENNReal

namespace Bargain

variable {κ : Type} [Fintype κ]

/-- Charge from a single source by arrows in independent directions.
The key hypotheses grant independent lifts of the targets to the source:
each a lift lying in all the other kernels. -/
private def Pick (T : First) {d : Dim T.M} {w v : ℝ}
    (x : T.L d v) (y : κ → T.L d w) : Prop :=
  ∃ (A : κ → IMat d d) (u : κ → T.L d v),
    (∀ j, u j ≤ x) ∧
    (∀ j, (T.mat (A j) v w).map (u j) = y j) ∧
    (∀ j, (T.mat (A j) v w).map x ≤ y j) ∧
    ∀ j i, i ≠ j → (T.mat (A j) v w).map (u i) = ⊥

private lemma pull_fees [AngleAPI.{1,0}] {Ω : Type} {U : Ultrafilter Ω} {T : Ω → First}
    {d : ∀ n, Dim (T n).M} {w v : ℝ}
    (x : ∀ n, (T n).L (d n) v) (y : κ → ∀ n, (T n).L (d n) w)
    (h : ∀ᶠ n in U, Pick (T n) (x n) (fun j => y j n)) :
    ∑ j, fee U T (y j) ≤ fee U T x := by
  classical
  choose! A u hu using fun n (hp : Pick (T n) (x n) (fun j => y j n)) => hp

  suffices aux : ∀ s : Finset κ, ∀ z : ∀ n, (T n).L (d n) v,
      (∀ᶠ n in U, (z n ≤ x n) ∧ ∀ j ∈ s, u n j ≤ z n) →
      ∑ j ∈ s, fee U T (y j) ≤ fee U T z from
    aux .univ x (h.mono fun n hn => ⟨le_rfl, fun j _ => (hu n hn).1 j⟩)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro z hz
    rw [Finset.sum_insert hj, add_comm]
    refine le_trans ?_ (fee_pay_map U (fun n => (T n).mat (A n j) v w) z)
    refine add_le_add (ih _ ?_) (le_of_eq (fee_congr ?_))
    · filter_upwards [h,hz] with n hn ⟨hz,hz'⟩
      refine ⟨inf_le_left.trans hz, fun i hi => le_inf (hz' i (Finset.mem_insert_of_mem hi)) ?_⟩
      exact (Pull.map_eq_bot_iff _).mp ((hu n hn).2.2.2 j i (ne_of_mem_of_not_mem hi hj))
    · filter_upwards [h,hz] with n hn ⟨hz,hz'⟩
      exact le_antisymm (((hu n hn).2.1 j).ge.trans (Pull.map_mono _
        (hz' j (Finset.mem_insert_self ..))))
        ((Pull.map_mono _ hz).trans ((hu n hn).2.2.1 j))

private lemma binary_small {M : WeightPlan} {d : Dim M} {A : IMat d d}
    (h : ∀ᶠ n in limFilter, ∀ x y, A n x y = 0 ∨ A n x y = 1)
    (K : NF) : A.Small K 0 :=
  ⟨⟨h.mono fun n hn x y => by rcases hn x y with e|e <;> rw [e]; exact K.field.zero_mem; exact K.field.one_mem,
    h.mono fun n hn x y => by rcases hn x y with e|e <;> rw [e]; exact isIntegral_zero; exact isIntegral_one⟩,
   IMat.archBound_of_const (c := 1) (h.mono fun _ hn _ x y => by rcases hn x y with e|e <;> simp [e])⟩

section

variable {α : Type} [Fintype α] [DecidableEq κ]

omit [Fintype κ] in
private lemma shuffle (S : Set α) (f : κ × S ↪ α) (J : κ → Matrix α α KB)
    (h : ∀ j x, x ∉ S → J j x = 0) :
    ∃ B : κ → Matrix α α KB,
      (∀ j x y, B j x y = 0 ∨ B j x y = 1) ∧
      ∀ i j, B i * ((B j).transpose * J j) = if i = j then J j else 0 := by
  classical
  let B (j : κ) : Matrix α α KB := Matrix.of fun x y =>
    if hx : x ∈ S then if y = f (j, ⟨x,hx⟩) then 1 else 0
    else 0
  refine ⟨B,fun _ _ _ => by simp only [B,Matrix.of_apply]; split_ifs <;> simp, ?_⟩

  intro i j
  ext x y
  by_cases hx : x ∈ S
  · rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (f (i,⟨x,hx⟩)) (by simp)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem x (by simp)]
      · split <;> rename_i he <;> simp [B,hx,he]
      · intro z _ hz
        simp [B,hz.symm]
    · intro z _ hz
      simp [B,hx,hz]
  · rw [Matrix.mul_apply]; split <;> simp [B,hx,h j x hx]

end

omit [Fintype κ] in
private lemma pick_raw {T : First} [T.Valid] {d : Dim T.M} {w v : ℝ}
    (hw : 0 ≤ w)
    (x : T.L d v) (stable : ∀ A : IMat d d, A.Small T.K 0 → (T.mat A v v).map x ≤ x)
    (S : ∀ m, Set (d.idx m)) (hS : ∀ᶠ m in limFilter, Nonempty (κ × S m ↪ d.idx m))
    (J : κ → IMat d d)
    (hJ : ∀ j, (J j).Small T.K (v-w))
    (erase : ∀ m j i, i ∉ S m → J j m i = 0) :
    Pick T x (fun j => (T.mat (J j) v w).map x) := by
  classical
  choose! Z hZ using fun m (h : Nonempty (κ × S m ↪ d.idx m)) =>
    shuffle (S m) h.some (fun j => J j m) (erase m)
  let A (j) : IMat d d := fun m => Z m j
  let B (j) : IMat d d := fun m => (Z m j).transpose
  have hA (j) : (A j).Small T.K 0 :=
    binary_small (hS.mono fun m hm => (hZ m hm).1 j) _
  have hB (j) : (B j).Small T.K 0 :=
    binary_small (hS.mono fun m hm i l => (hZ m hm).1 j l i) _
  let R := fun j => (B j).mul (J j)
  have hR (j) : (R j).Small T.K (v-w) := ((hB j).mul (hJ j)).mono (by simp)

  refine ⟨R,_, fun j => stable _ (hA j), ?_, ?_, ?_⟩
  · intro j
    rw [T.mat_comp (hA j).toIntegral (hR j) hw, T.mat_congr (B := J j) ?_]
    exact hS.mono fun m hm => ((hZ m hm).2 j j).trans (ite_eq_left rfl)
  · intro j
    unfold R
    rw [← T.mat_comp (hB j).toIntegral (hJ j) hw]
    exact Pull.map_mono _ (stable _ (hB j))
  · intro j i hij
    rw [T.mat_comp (hA i).toIntegral (hR j) hw, T.mat_congr (B := 0) ?_, T.map_zero_mat]
    exact hS.mono fun m hm => ((hZ m hm).2 i j).trans (ite_eq_right hij)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma allocation (s : Slot ι) (i : ι) (hi : 0 < s.span i)
    (e) (hle : Fintype.card κ * s.count i e ≤ s.deg i) :
    Nonempty (κ × {x : s.idx // s.ages x i ≤ e} ↪ s.idx) := by
  obtain ⟨f⟩ : Nonempty (κ × Fin (s.count i e) ↪ Fin (s.deg i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hle)
  let tmp := κ × {x : s.idx // s.ages x i ≤ e}
  let tag (x : tmp) := (x.1, (⟨x.2.1.2 i, (s.pos_le_iff i hi _ _).mp x.2.2⟩ : Fin (s.count i e)))

  refine ⟨⟨fun x => (x.2.1.1, Function.update x.2.1.2 i (f (tag x))), ?_⟩⟩
  intro x y h
  simp only [Prod.mk.injEq] at h
  have ht : tag x = tag y := f.injective (by simpa using congrFun h.2 i)
  simp only [tag, Prod.mk.injEq, Fin.mk.injEq] at ht
  refine Prod.ext ht.1
    (Subtype.ext (Prod.ext h.1 (funext fun j => ?_)))
  by_cases hj : j = i
  · subst j
    exact Fin.ext ht.2
  · simpa [hj] using congrFun h.2 j

variable {E : Curve} {k : ℕ} {C D a w : ℝ} {c : C04.FA.Color E k}


private lemma pick_packet [JetRowThm] {T : First} [T.Valid]
    {p : Page T E ι} (hp : p.Valid) {B : Box} (hw : B.mass ≤ w) (S : Set T.Color)
    (P : κ → E.Point KB) (hP : ∀ j, P j ∈ E.rational T.K) {i : ι}
    {s e d : ℝ} (hs : 0 ≤ s) (hs' : ∀ j, Jet.rate E (p.span i) (P j) d ≤ s)
    (he : 0 ≤ e) (hed : e ≤ d) (hd : d ≤ p.span i)
    (ht : Fintype.card κ * e < p.span i) :
    Pick T (p.packet (w+s) B S) (fun j => p.front w B S i (fun _ => P j) e) := by
  let J := fun j => p.thumb i none (P j) e
  let M := p.pick (axisTest i e) 0
  have hJ (j) : (J j).Small T.K ((w+s)-w) := by
    let g := Function.update p.span i d
    have gi : g i = d := Function.update_self ..
    have hg : g ≤ p.span := fun l => by by_cases h : l = i <;> simp [g,h,hd]
    refine (hp.small_slice _ _ (fun _ => hP j) hg ?_).mono ?_
    · intro m x hx l hl
      rw [Finset.mem_singleton.mp hl, gi]
      exact le_trans hx hed
    · rw [Finset.sum_singleton, gi, add_sub_cancel_left]
      exact hs' j

  have hwv := le_add_of_nonneg_right (a := w) hs
  have hm (j) :
      p.front w B S i (fun _ => P j) e =
        (T.mat (J j) (w+s) w).map (p.packet (w+s) B S) := by
    rw [hp.front_eq hw S i (fun _ => hP j), Page.packet, iSup_subtype', Pull.map_iSup]
    refine iSup_congr fun g => ?_
    rw [T.map_slot (hJ j) hw hwv, ← p.thumb_none]
  simp_rw [hm]
  refine pick_raw (B.mass_nonneg.trans hw) _ ?_ M ?_ J hJ ?_
  · intro A hA
    have hv := hw.trans hwv
    simp only [Page.packet, Pull.map_iSup]
    refine iSup_mono fun g => iSup_mono fun _ => ?_
    rw [T.map_slot (hA.mono (by simp)) hv le_rfl]
    exact T.cyl_le hv g hA.good
  · classical
    have := hp.sum_sizes i (fun _ : κ => e) (fun _ => he) (by simpa using ht)
    filter_upwards [this] with m hm
    exact allocation (κ := κ) (p.slot m) i (hp.pos i) e (by simpa [Page.sizes] using! hm.le)
  · exact fun _ _ _ hx => mask_neg _ hx


lemma Stage.harvest [JetRowThm] [AngleAPI.{1,0}] (G : Stage C D a c w)
    (B : Box) (hw : B.mass ≤ w) (P : κ → Label E k)
    {e d s} (hs : 0 ≤ s) (hr : ∀ j, Jet.rate E a (P j) d ≤ s)
    (he : 0 ≤ e) (hed : e ≤ d) (hd : d ≤ a)
    (ht : Fintype.card κ * e < a) :
    ∑ j, G.amt w (brim B (P j) e) ≤ G.amt (w+s) (bare B) := by
  have hv := hw.trans (le_add_of_nonneg_right hs)
  unfold amt
  rw [← ENNReal.toReal_sum (fun j _ => G.bill_finite (brim B (P j) e) hw hw)]
  apply ENNReal.toReal_mono (G.bill_finite _ hw hv)
  apply pull_fees
  filter_upwards [G.base] with n ⟨_,h⟩
  rw [G.cut_bare n hv]
  exact pick_packet h.page hw _ (fun j => P j) (fun j => rational h.sub _)
    (i := G.i) hs (d := d) (by rw [h.span]; exact hr) he hed
    (by rw [h.span]; exact hd) (by rw [h.span]; exact ht)

end Bargain

end OAI.NumberTheory.BSD.RADCOM.Jet

module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Pull
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Row
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Independent
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Complement

/-!
# Auxiliary slot and painting lemmas
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil OAI.NumberTheory.HeckeWeil.AR

variable (T : First) {d e : Dim T.M} {w u : ℝ} {B : Box} {ι : Type*}

lemma factor_nonneg (d : Dim T.M) : 0 ≤ T.factor d :=
  mul_nonneg d.ratio_nonneg (absDeg_pos _).le

lemma card_color : (Fintype.card T.Color : ℝ) = absDeg T.K := by
  rw [← Nat.card_eq_fintype_card, Color, IsGalois.card_aut_eq_finrank]
  rfl

lemma total_L_of_nonneg [Act T] (d : Dim T.M) (hw : 0 ≤ w) :
    total (T.L d w) = T.factor d * w := by
  rw [T.total_L, max_eq_left hw]

section Slots
variable [Slots T]

/-- Join across colors, no saturation effect when usable. -/
lemma len_iSup_slot (d : Dim T.M) (hw : B.mass ≤ w) :
    len (⨆ g, T.slot d w B g) = T.factor d * B.mass := by
  rw [T.len_slots d (B.mass_nonneg.trans hw) (fun _ => B) (fun g => g)
    (fun _ _ h h' => False.elim (h h'))]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, T.card_color,
    min_eq_right (mul_le_mul_of_nonneg_left hw (absDeg_pos _).le), factor, mul_assoc]

lemma indep_slot (d : Dim T.M) (hw : B.mass ≤ w) :
    iSupIndep (T.slot d w B) := by
  rw [iSupIndep_iff_len, T.len_iSup_slot d hw]
  simp_rw [T.len_slot d hw]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, T.card_color, factor]
  ring

lemma iSup_slot_eq_top [Act T] (d : Dim T.M) (hw : B.mass = w) :
    (⨆ g, T.slot d w B g) = ⊤ := by
  apply eq_of_len_eq le_top
  rw [T.len_iSup_slot d hw.le, len_top, T.total_L_of_nonneg d (B.mass_nonneg.trans_eq hw), hw]

lemma len_slot_le (d : Dim T.M) (hw : 0 ≤ w) (B g) :
    len (T.slot d w B g) ≤ d.ratio * B.mass := by
  have := T.len_slots d hw (fun _ : Unit => B) (fun _ => g)
    (fun _ _ h => False.elim (h (Subsingleton.elim ..)))
  simp only [iSup_const, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
    one_smul] at this
  exact this.le.trans (mul_le_mul_of_nonneg_left (min_le_right ..) d.ratio_nonneg)

lemma indep_slots (d : Dim T.M) (hw : 0 ≤ w) {ι : Type} [Fintype ι]
    (B : ι → Box) (g : ι → T.Color)
    (h : Pairwise (fun i j => g i = g j → (B i).band.Disj (B j).band))
    (hs : ∑ i, (B i).mass ≤ absDeg T.K * w) :
    iSupIndep (fun i => T.slot d w (B i) (g i)) := by
  refine (saturate_len (fun i => T.len_slot_le d hw (B i) (g i)) ?_).1
  rw [T.len_slots d hw B g h, min_eq_right hs, Finset.mul_sum]

lemma indep_slot_prod (d : Dim T.M)
    {ι : Type} [Fintype ι] (B : ι → Box)
    (h : Pairwise (fun i j => (B i).band.Disj (B j).band))
    (hs : ∑ i, (B i).mass ≤ w) :
    iSupIndep (fun j : ι × T.Color => T.slot d w (B j.1) j.2) := by
  have hw : 0 ≤ w := le_trans (Finset.sum_nonneg fun _ _ => Box.mass_nonneg _) hs
  refine T.indep_slots d hw (fun j : ι × T.Color => B j.1) Prod.snd ?_ ?_
  · intro i j hij h'
    exact h (fun heq => hij (Prod.ext heq h'))
  · simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      T.card_color, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hs (absDeg_pos _).le

end Slots

variable {P Q : ℝ → Row d} {S R : Row d}

lemma cyl_congr (w B g) (h : ∀ᶠ i in limFilter, S i = R i) :
    T.cyl w B g S = T.cyl w B g R := by
  unfold cyl
  refine iSup_congr fun e => iSup_congr fun A => iSup_congr fun W =>
    iSup_congr fun _ => iSup_congr fun _ => ?_
  have he : (∀ᶠ i in limFilter, A.row i = S i) ↔ (∀ᶠ i in limFilter, A.row i = R i) :=
    ⟨fun h' => (h.and h').mono fun _ hi => hi.2.trans hi.1,
     fun h' => (h.and h').mono fun _ hi => hi.2.trans hi.1.symm⟩
  rw [he]

lemma paint_congr (w g)
    (h : ∀ u ∈ Set.Ioc 0 B.h, ∀ᶠ i in limFilter, P u i = Q u i) :
    T.paint w B g P = T.paint w B g Q :=
  iSup_congr fun u => iSup_congr fun hu => T.cyl_congr _ _ _ (h u hu)

section Drawing
variable [Drawing T]

lemma paint_top (d : Dim T.M) (hw : B.mass ≤ w) (g) :
    T.paint (d := d) w B g ⊤ = T.slot d w B g :=
  (T.paint_const hw g Row.good_top).trans (T.cyl_top d hw g)

lemma paint_le (hw : B.mass ≤ w) (g) (hP : Portrait T.K B.h P) :
    T.paint w B g P ≤ T.slot d w B g := by
  rw [← T.paint_top d hw g]
  exact T.paint_mono le_rfl hw g hP portrait_top (fun _ _ => .of_forall fun _ => le_top)

lemma cyl_le (hw : B.mass ≤ w) (g) (hS : S.Good T.K) :
    T.cyl w B g S ≤ T.slot d w B g := by
  rw [← T.paint_const hw g hS]
  exact T.paint_le hw g hS.portrait

lemma len_cyl (hw : B.mass ≤ w) (g) (hS : S.Good T.K) :
    len (T.cyl w B g S) = S.ratio * B.mass := by
  rw [← T.paint_const hw g hS, T.len_paint hw g hS.portrait]
  rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le B.h_nonneg,
    sub_zero, smul_eq_mul, Box.mass]
  ring

lemma cyl_bot (d : Dim T.M) (hw : B.mass ≤ w) (g) :
    T.cyl (d := d) w B g ⊥ = ⊥ := by
  rw [← len_eq_zero, T.len_cyl hw g Row.good_bot, Row.ratio_bot, zero_mul]

lemma paint_bot (d : Dim T.M) (hw : B.mass ≤ w) (g) :
    T.paint (d := d) w B g ⊥ = ⊥ :=
  (T.paint_const hw g Row.good_bot).trans (T.cyl_bot d hw g)

lemma paint_iSup [Finite ι] (hw : B.mass ≤ w) (g) {P : ι → ℝ → Row d}
    (hP : ∀ i, Portrait T.K B.h (P i)) :
    T.paint w B g (⨆ i, P i) = ⨆ i, T.paint w B g (P i) := by
  classical
  cases nonempty_fintype ι
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => exact T.paint_bot d hw g
  | @insert i s _ ih =>
    have hs : Portrait T.K B.h (s.sup P) :=
      Finset.sup_induction portrait_bot (fun _ ha _ hb => ha.sup hb) (fun j _ => hP j)
    rw [Finset.sup_insert, Finset.sup_insert, ← T.paint_sup hw g (hP i) hs, ih]

lemma map_paint_scalar {x : ℕ → KB}
    (hA : (IMat.scalar d x).Small T.K (w-u)) (hx : ∀ᶠ i in limFilter, x i ≠ 0)
    (hu : B.mass ≤ u) (hw : u ≤ w) (g) (hP : Portrait T.K B.h P) :
    (T.mat (IMat.scalar d x) w u).map (T.paint w B g P) = T.paint u B g P := by
  rw [T.map_paint hA hu hw g hP]
  exact T.paint_congr u g (fun _ _ => Row.image_scalar _ hx)

lemma epi_drop (d : Dim T.M) (hu : 0 ≤ u) (hw : u ≤ w) : (T.drop d w u).Epi :=
  T.epi_mat (IMat.small_one.mono (sub_nonneg.mpr hw)) IMat.full_one hu hw

lemma drop_paint (hu : B.mass ≤ u) (hw : u ≤ w) (g)
    (hP : Portrait T.K B.h P) :
    (T.drop d w u).map (T.paint w B g P) = T.paint u B g P := by
  rw [drop, T.map_paint (IMat.small_one.mono (sub_nonneg.mpr hw)) hu hw g hP]
  simp_rw [Row.image_one]

lemma map_slot_full {A : IMat d e} (hA : A.Small T.K (w-u)) (hfull : A.Full)
    (hu : B.mass ≤ u) (hw : u ≤ w) (g) :
    (T.mat A w u).map (T.slot d w B g) = T.slot e u B g := by
  rw [T.map_slot hA hu hw g, ← T.cyl_top e hu g]
  exact T.cyl_congr u B g hfull

lemma drop_slot (d : Dim T.M) (hu : B.mass ≤ u) (hw : u ≤ w) (g) :
    (T.drop d w u).map (T.slot d w B g) = T.slot d u B g :=
  T.map_slot_full (IMat.small_one.mono (sub_nonneg.mpr hw)) IMat.full_one hu hw g

end Drawing

lemma _root_.iSupIndep.complemented_iSup {L : Type*} [RankLat L]
    [Finite ι] {z x : ι → L} (h : iSupIndep z) (hz : IsComplemented (⨆ i, z i))
    (hx : ∀ i, x i ≤ z i) (hc : ∀ i, IsComplemented (x i)) :
    IsComplemented (⨆ i, x i) := by
  choose y hd hs using fun i => relative_compl (hc i) (hx i)
  have hy : ∀ i, y i ≤ z i := fun i => le_sup_right.trans (hs i).le
  apply complemented_of_disjoint_of_sup (y := ⨆ i, y i)
  · rw [disjoint_iff, h.inf_iSup_iSup hx hy]
    exact le_bot_iff.mp (iSup_le fun i => (hd i).eq_bot.le)
  · simpa only [← iSup_sup_eq, hs]

lemma exists_disj_box [Finite ι] (f : ι → Band) {m : ℝ} (hm : 0 ≤ m) :
    ∃ B : Box, B.mass = m ∧ ∀ i, B.band.Disj (f i) := by
  obtain ⟨x,hx⟩ := (Set.finite_range (fun i => (f i).hi)).bddAbove
  let I := Band.ofEll x 0.54 (by norm_num) le_rfl
  exact ⟨⟨I, m / I.ell, by positivity⟩,
    div_mul_cancel₀ _ I.ell_pos.ne', fun i => .inr (hx ⟨i,rfl⟩)⟩

section Complements
variable [Act T] [Slots T]

lemma slots_eq_top (d : Dim T.M) (hw : 0 ≤ w) {ι : Type} [Fintype ι]
    (B : ι → Box) (g : ι → T.Color)
    (h : Pairwise (fun i j => g i = g j → (B i).band.Disj (B j).band))
    (hs : absDeg T.K * w ≤ ∑ i, (B i).mass) :
    (⨆ i, T.slot d w (B i) (g i)) = ⊤ := by
  apply eq_of_len_eq le_top
  rw [T.len_slots d hw B g h, min_eq_left hs, len_top, T.total_L_of_nonneg d hw,
    factor, mul_assoc]

lemma complemented_slots (d : Dim T.M) (hw : 0 ≤ w) {ι : Type} [Finite ι]
    (B : ι → Box) (g : ι → T.Color)
    (h : Pairwise (fun i j => g i = g j → (B i).band.Disj (B j).band)) :
    IsComplemented (⨆ i, T.slot d w (B i) (g i)) := by
  cases nonempty_fintype ι
  rcases le_total (absDeg T.K * w) (∑ i, (B i).mass) with hs|hs
  · rw [T.slots_eq_top d hw B g h hs]
    exact isComplemented_top
  obtain ⟨C,hC,hd⟩ := exists_disj_box (fun i => (B i).band) (sub_nonneg.mpr hs)
  let B' : Option ι → Box := fun o => o.elim C B
  let g' : Option ι → T.Color := fun o => o.elim 1 g
  have h' : Pairwise (fun i j => g' i = g' j → (B' i).band.Disj (B' j).band) := by
    rintro (_|i) (_|j) hij hg
    · exact (hij rfl).elim
    · exact hd j
    · exact (hd i).symm
    · exact h (fun he => hij (congrArg some he)) hg
  have hs' : ∑ i, (B' i).mass = absDeg T.K * w := by
    rw [Fintype.sum_option]
    change C.mass + ∑ i, (B i).mass = _
    rw [hC, sub_add_cancel]
  refine ⟨T.slot d w C 1, ?_, codisjoint_iff.mpr ?_⟩
  · apply (T.indep_slots d hw B' g' h' hs'.le none).symm.mono_left
    exact iSup_mono' fun i => ⟨some i, le_iSup_of_le (by simp) le_rfl⟩
  · have := T.slots_eq_top d hw B' g' h' hs'.ge
    rwa [iSup_option, sup_comm] at this

lemma complemented_slot (d : Dim T.M) (hw : 0 ≤ w) (B g) :
    IsComplemented (T.slot d w B g) := by
  simpa using T.complemented_slots d hw (fun _ : Unit => B) (fun _ => g)
    (fun _ _ h => False.elim (h (Subsingleton.elim ..)))

lemma complemented_iSup_slot (d : Dim T.M) (hw : 0 ≤ w) (B) :
    IsComplemented (⨆ g, T.slot d w B g) :=
  T.complemented_slots d hw (fun _ => B) (fun g => g) (fun _ _ h h' => (h h').elim)

lemma complemented_iSup_paint [Canvas T] (hw : B.mass ≤ w)
    {P : T.Color → ℝ → Row d} (hP : ∀ g, Portrait T.K B.h (P g)) :
    IsComplemented (⨆ g, T.paint w B g (P g)) :=
  (T.indep_slot d hw).complemented_iSup (T.complemented_iSup_slot d (B.mass_nonneg.trans hw) B)
    (fun g => T.paint_le hw g (hP g))
    (fun g => T.complemented_paint hw g (hP g))

end Complements

end OAI.NumberTheory.BSD.RADCOM.First

module
import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Seed
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Row
import OAI.NumberTheory.BSD.RADCOM.C04.First.Charge
import OAI.NumberTheory.BSD.RADCOM.C04.First.Factor
import OAI.NumberTheory.BSD.RADCOM.C04.First.Supplement

/-!
# Exact matrix rank for packet images
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter

variable (T : First) {d e f : Dim T.M} {A : IMat d e} {w u a : ℝ}

private def bracket (w : ℝ) (B : Box) (g : T.Color) (A : IMat d e) : T.L e w :=
  ⨆ (u) (_ : w ≤ u) (_ : A.Small T.K (u-w)), (T.mat A u w).map (T.slot d u B g)

variable [T.Seed]

omit [T.Seed] in
private lemma wider (hA : A.Small T.K a) (w m : ℝ) :
    ∃ u, w ≤ u ∧ A.Small T.K (u-w) ∧ m ≤ u := by
  obtain ⟨u,hw,hu⟩ := exists_ge_ge w (max (w+a) m)
  obtain ⟨ha,hm⟩ := max_le_iff.mp hu
  exact ⟨u,hw,hA.mono (by linarith),hm⟩

private lemma bracket_eq (hA : A.Small T.K (u-w)) (hw : 0 ≤ w) (hu : w ≤ u) (B g) :
    T.bracket w B g A = (T.mat A u w).map (T.slot d u B g) := by
  apply le_antisymm
  · refine iSup₂_le fun W hW => iSup_le fun hA' => ?_
    rcases le_total W u with h|h
    · rw [← Seed.drop_slot d (hw.trans hW) h, T.drop_mat hA' hw]
    · rw [← Seed.drop_slot d (hw.trans hu) h, T.drop_mat hA hw]
  · exact le_iSup₂_of_le u hu (le_iSup_of_le hA le_rfl)

private lemma map_bracket (hA : A.Small T.K a) {R : IMat e f} (hR : R.Small T.K (u-w))
    (hw : 0 ≤ w) (hu : w ≤ u) (B g) :
    (T.mat R u w).map (T.bracket u B g A) = T.bracket w B g (A.mul R) := by
  obtain ⟨W,hW,hA',-⟩ := T.wider hA u 0
  have h := (hA'.mul hR).mono (show _ ≤ W - w by linarith)
  rw [T.bracket_eq hA' (hw.trans hu) hW, mat_comp hA.toIntegral hR hw,
    T.bracket_eq h hw (hu.trans hW)]

/-- Upper local bound at one duration, with no need for the original widths
to reach precision: one can always widen then drop. -/
private lemma local_bracket (hA : A.Small T.K (u-w)) (hw : 0 ≤ w) (hu : w ≤ u)
    (v : T.Place) (hp : Unram T.K v.1) (B : Box) (g : T.Color) {t} (ht : 0 < t) :
    let x := ((T.mat A u w).loc v t).map (T.beta d u B g v t)
    x ≤ T.beta e w B g v t ∧ len x ≤ t * (A.row.ratio * B.mass) := by
  obtain ⟨W,h⟩ := exists_gt (max w (B.h * lg v.1 + t / B.nuLo))
  obtain ⟨hW,hprec⟩ := max_lt_iff.mp h
  have hactive : B.h * lg v.1 ≤ W :=
    (le_add_of_nonneg_right (div_nonneg ht.le B.nuLo_pos.le)).trans hprec.le
  obtain ⟨U,hU,hA',hu'⟩ := T.wider hA W u
  have hrad :
      ((T.mat A u w).loc v t).map (T.beta d u B g v t) =
      ((T.drop e W w).loc v t).map ((T.radial A W v t).map (T.beta d W B g v t)) := by
    rw [← map_beta_drop d v hp (hw.trans hu) hu', radial_mat v hp hprec hU hA']
    unfold drop
    rw [mat_comp_loc IMat.small_one.toIntegral hA hw, mat_comp_loc hA'.toIntegral
      (IMat.small_one.mono (sub_nonneg.mpr hW.le)) hw, IMat.one_mul, IMat.mul_one]
  dsimp only
  rw [hrad]
  have hint := hA.toIntegral.integralAt v.1
  constructor
  · rw [← map_beta_drop e v hp hw hW.le]
    exact Pull.map_mono _ (radial_beta v hp hprec hint g)
  · obtain ⟨f,S,R,hf,hS,hR,he⟩ := hint.factor
    rw [← radial_congr he, radial_mul v hS hR, ← hf, ← Seed.len_beta f v hp hactive g ht.le]
    exact (Pull.len_map_le ..).trans ((Pull.len_map_le ..).trans
      (len_mono (radial_beta v hp hprec hS g)))

variable [AngleAPI.{1,0}]

private lemma bracket_upper (hA : A.Small T.K a) (hw : 0 ≤ w) (B : Box) (g) :
    T.bracket w B g A ≤ T.slot e w B g ∧
    len (T.bracket w B g A) ≤ A.row.ratio * B.mass := by
  obtain ⟨p,hp⟩ := (cofinite_unram T.K).exists
  obtain ⟨v⟩ : Nonempty (FinEmb T.big p) := inferInstance
  let v' : T.Place := ⟨p,v⟩
  obtain ⟨u,hu,hA',hb⟩ := T.wider hA w (B.h * lg v'.1)
  rw [T.bracket_eq hA' hw hu]
  have hn := T.eht_slot_ne_top d (hw.trans hu) B g
  constructor
  · refine Arrow.map_le_test _ v' (tapeWeight_pos _) hn (T.eht_slot_ne_top e hw B g) ?_
    intro t ht
    rw [red_slot d v' hp hb]
    exact (T.local_bracket hA' hw hu v' hp B g ht).1.trans (beta_le e hw B g v' hp t)
  · refine Arrow.len_map_test _ v' (tapeWeight_pos _) hn ?_
    intro t ht
    rw [red_slot d v' hp hb]
    exact (T.local_bracket hA' hw hu v' hp B g ht).2

private lemma bracket_mul_le (hA : A.Small T.K a) {R : IMat f d} {b} (hR : R.Small T.K b)
    (hw : 0 ≤ w) (B g) :
    T.bracket w B g (R.mul A) ≤ T.bracket w B g A := by
  obtain ⟨u,hu,hA',-⟩ := T.wider hA w 0
  rw [← T.map_bracket hR hA' hw hu, T.bracket_eq hA' hw hu]
  exact Pull.map_mono _ (T.bracket_upper hR (hw.trans hu) B g).1

omit [AngleAPI.{1,0}] in
private lemma bracket_add_le (hA : A.Small T.K a) {R : IMat d e} (hR : R.Small T.K a)
    (hw : 0 ≤ w) (B g) :
    T.bracket w B g (A + R) ≤ T.bracket w B g A ⊔ T.bracket w B g R := by
  obtain ⟨u,hu,ha⟩ := exists_ge_ge w (w+a)
  have hx : a ≤ u-w := by linarith
  rw [T.bracket_eq ((hA.add hR).mono hx) hw hu,
      T.bracket_eq (hA.mono hx) hw hu, T.bracket_eq (hR.mono hx) hw hu]
  exact map_add_mat hA.toIntegral hR.toIntegral ..

private lemma bracket_stack (hA : A.Small T.K a) {R : IMat f e} {b} (hR : R.Small T.K b)
    (hw : 0 ≤ w) (B g) :
    T.bracket w B g (A.fromRows R) = T.bracket w B g A ⊔ T.bracket w B g R := by
  have hA' := hA.mono (le_max_left a b)
  have hR' := hR.mono (le_max_right a b)
  apply le_antisymm
  · rw [IMat.fromRows_split]
    exact (T.bracket_add_le (IMat.small_fst.mul hA') (IMat.small_snd.mul hR') hw B g).trans
      (sup_le_sup (T.bracket_mul_le hA IMat.small_fst hw B g)
        (T.bracket_mul_le hR IMat.small_snd hw B g))
  · have hs := hA'.fromRows hR'
    apply sup_le
    · simpa only [IMat.inl_mul_fromRows] using T.bracket_mul_le hs IMat.small_inl hw B g
    · simpa only [IMat.inr_mul_fromRows] using T.bracket_mul_le hs IMat.small_inr hw B g

variable [T.Slots] {B : Box}

private lemma len_bracket_width (hA : A.Small T.K a) (hw : B.mass ≤ w) (hu : w ≤ u) (g) :
    len (T.bracket w B g A) = len (T.bracket u B g A) := by
  have hw' := B.mass_nonneg.trans hw
  have h := T.map_bracket hA (IMat.small_one.mono (sub_nonneg.mpr hu)) hw' hu B g
  rw [IMat.mul_one] at h
  rw [← h]
  apply Pull.len_map_eq_of_le _ (T.bracket_upper hA (hw'.trans hu) B g).1
  rw [← drop, Seed.drop_slot e hw' hu, len_slot e hw, len_slot e (hw.trans hu)]

private lemma square_lower {A : IMat d d} (hA : A.Small T.K a) (hf : A.Full)
    (hw : B.mass ≤ w) (g) :
    d.ratio * B.mass ≤ len (T.bracket w B g A) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p,hp,hloss⟩ := ((cofinite_unram T.K).and (Seed.radial_loss hA hf hε)).exists
  obtain ⟨v'⟩ : Nonempty (FinEmb T.big p) := inferInstance
  let v : T.Place := ⟨p,v'⟩
  obtain ⟨W,h⟩ := exists_gt (max w (B.h * lg v.1 + 1 / B.nuLo))
  obtain ⟨hW,hprec⟩ := max_lt_iff.mp h
  have hW' := B.mass_nonneg.trans (hw.trans hW.le)
  have hact : B.h * lg v.1 ≤ W :=
    (le_add_of_nonneg_right (div_nonneg zero_le_one B.nuLo_pos.le)).trans hprec.le
  rw [T.len_bracket_width hA hw hW.le]
  rw [← sub_le_iff_le_add]
  apply le_trans _ (b := len ((T.radial A W v 1).map (T.beta d W B g v 1)))
  · obtain ⟨u,hu,hA',-⟩ := T.wider hA W 0
    rw [radial_mat v hp hprec hu hA', T.bracket_eq hA' hW' hu,
      ← red_slot d v hp (hact.trans hu)]
    apply (len_mono (Arrow.loc_red ..)).trans
    rw [Arith.len_red _ _ _ zero_le_one, one_mul]
  · rw [Pull.len_map, Seed.len_beta d v hp hact g zero_le_one, one_mul]
    exact sub_le_sub_left ((len_mono inf_le_right).trans (hloss hp v rfl W hW')) _

private lemma full_lower (hA : A.Small T.K a) (hf : A.Full) (hw : B.mass ≤ w) (g) :
    e.ratio * B.mass ≤ len (T.bracket w B g A) := by
  obtain ⟨R,hR,hf'⟩ := hf.exists_square T.K
  exact (T.square_lower (hR.mul hA) hf' hw g).trans
    (len_mono (T.bracket_mul_le hA hR (B.mass_nonneg.trans hw) B g))

private lemma len_bracket (hA : A.Small T.K a) (hw : B.mass ≤ w) (g) :
    len (T.bracket w B g A) = A.row.ratio * B.mass := by
  have hw' := B.mass_nonneg.trans hw
  apply (T.bracket_upper hA hw' B g).2.antisymm
  obtain ⟨f,R,hR,hs,hi,-⟩ := IMat.complement_row A.row T.K
  have hf : (A.fromRows R).Full := by
    rw [IMat.Full, IMat.row_fromRows, hs]
    exact .of_forall fun _ => rfl
  rw [← add_le_add_iff_right (R.row.ratio * B.mass),
    ← add_mul, ← Row.ratio_sup_add_inf, hs, hi, Row.ratio_bot, Row.ratio_top, add_zero]
  apply (T.full_lower ((hA.mono (le_max_left ..)).fromRows (hR.mono (le_max_right ..))) hf hw g).trans
  rw [T.bracket_stack hA hR hw']
  exact (len_add_sup ..).trans (add_le_add le_rfl (T.bracket_upper hR hw' B g).2)

private lemma bracket_mono (hA : A.Small T.K a) {R : IMat f e} {b} (hR : R.Small T.K b)
    (h : ∀ᶠ i in limFilter, A.row i ≤ R.row i) (hw : B.mass ≤ w) (g) :
    T.bracket w B g A ≤ T.bracket w B g R := by
  rw [← sup_eq_right]
  symm
  apply eq_of_len_eq le_sup_right
  rw [← T.bracket_stack hA hR (B.mass_nonneg.trans hw),
    T.len_bracket ((hA.mono (le_max_left ..)).fromRows (hR.mono (le_max_right ..))) hw,
    T.len_bracket hR hw, IMat.row_fromRows]
  congr 1
  exact Row.ratio_congr (h.mono fun _ hi => (sup_eq_right.mpr hi).symm)

variable {S S' : Row e}

private lemma cyl_eq (hA : A.Small T.K a) (he : ∀ᶠ i in limFilter, A.row i = S i)
    (hw : B.mass ≤ w) (g) :
    T.cyl w B g S = T.bracket w B g A := by
  apply le_antisymm
  · refine iSup₂_le fun f R => iSup₂_le fun u hu => iSup₂_le fun hR he' => ?_
    rw [← T.bracket_eq hR (B.mass_nonneg.trans hw) hu]
    exact T.bracket_mono hR hA ((he'.and he).mono fun _ h => (h.1.trans h.2.symm).le) hw g
  · refine iSup₂_le fun u hu => iSup_le fun hA' => ?_
    exact le_iSup₂_of_le d A (le_iSup₂_of_le u hu (le_iSup₂_of_le hA' he le_rfl))

public lemma as_cyl (hA : A.Small T.K (u-w)) (he : ∀ᶠ i in limFilter, A.row i = S i)
    (hw : B.mass ≤ w) (hu : w ≤ u) (g) :
    (T.mat A u w).map (T.slot d u B g) = T.cyl w B g S := by
  rw [T.cyl_eq hA he hw, T.bracket_eq hA (B.mass_nonneg.trans hw) hu]

public lemma raw_top (d : Dim T.M) (hw : B.mass ≤ w) (g) :
    T.cyl (d := d) w B g ⊤ = T.slot d w B g := by
  rw [← T.as_cyl (S := ⊤) (IMat.small_one.mono (sub_nonneg.mpr (le_refl w))) IMat.full_one hw le_rfl]
  exact map_drop_same _

public lemma raw_len (hw : B.mass ≤ w) (g) (hS : S.Good T.K) :
    len (T.cyl w B g S) = S.ratio * B.mass := by
  obtain ⟨d,A,a,hA,he⟩ := hS
  rw [T.cyl_eq hA he hw, T.len_bracket hA hw, Row.ratio_congr he]

public lemma raw_sup (hw : B.mass ≤ w) (g) (hS : S.Good T.K) (hS' : S'.Good T.K) :
    T.cyl w B g (S ⊔ S') = T.cyl w B g S ⊔ T.cyl w B g S' := by
  obtain ⟨d,A,a,hA,he⟩ := hS
  obtain ⟨f,R,b,hR,he'⟩ := hS'
  rw [T.cyl_eq hA he hw, T.cyl_eq hR he' hw, ← T.bracket_stack hA hR (B.mass_nonneg.trans hw)]
  refine T.cyl_eq ((hA.mono (le_max_left ..)).fromRows (hR.mono (le_max_right ..))) ?_ hw g
  rw [IMat.row_fromRows]
  filter_upwards [he, he'] with i hi hi'
  rw [Pi.sup_apply, hi, hi']
  rfl

public lemma raw_mono {B' : Box} (hb : B' ≤ B) (hw : B.mass ≤ w) (g)
    (hS : S.Good T.K) (hS' : S'.Good T.K) (h : ∀ᶠ i in limFilter, S i ≤ S' i) :
    T.cyl w B' g S ≤ T.cyl w B g S' := by
  rw [← T.cyl_congr w B g (S := S ⊔ S') (h.mono fun _ hi => sup_eq_right.mpr hi),
    T.raw_sup hw g hS hS']
  apply le_sup_of_le_left
  unfold cyl
  exact iSup_mono fun d => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun hu =>
    iSup_mono fun _ => iSup_mono fun _ =>
      Pull.map_mono _ (slot_mono d (B.mass_nonneg.trans (hw.trans hu)) hb g)

public lemma raw_le (hw : B.mass ≤ w) (g) (hS : S.Good T.K) :
    T.cyl w B g S ≤ T.slot e w B g := by
  rw [← T.raw_top e hw]
  exact T.raw_mono le_rfl hw g hS Row.good_top (.of_forall fun _ => le_top)

public lemma raw_map {R : IMat e f} (hR : R.Small T.K (u-w))
    (hw : B.mass ≤ w) (hu : w ≤ u) (g) (hS : S.Good T.K) :
    (T.mat R u w).map (T.cyl u B g S) = T.cyl w B g (S.image R) := by
  obtain ⟨d,A,a,hA,he⟩ := hS
  rw [T.cyl_eq hA he (hw.trans hu), T.map_bracket hA hR (B.mass_nonneg.trans hw) hu]
  refine (T.cyl_eq (hA.mul hR) ?_ hw g).symm
  rw [IMat.row_mul]
  filter_upwards [he] with i hi
  rw [Row.image, hi]
  rfl

omit [T.Seed] [AngleAPI.{1,0}] in
public lemma raw_subdivide (hw : B.mass ≤ w) (g) (S : Row e)
    {ι : Type} [Finite ι] {f : ι → Band} (hs : B.band.Subdivision f) :
    T.cyl w B g S = ⨆ i, T.cyl w (B.withBand (f i)) g S := by
  unfold cyl
  apply le_antisymm
  · refine iSup₂_le fun d A => iSup₂_le fun u hu => iSup₂_le fun hA he => ?_
    rw [← slot_subdivide d (hw.trans hu) g hs, Pull.map_iSup]
    exact iSup_mono fun _ => le_iSup₂_of_le d A (le_iSup₂_of_le u hu
      (le_iSup₂_of_le hA he le_rfl))
  · refine iSup_le fun i => iSup_mono fun d => iSup_mono fun A => iSup_mono fun u =>
      iSup_mono fun hu => iSup_mono fun _ => iSup_mono fun _ => Pull.map_mono _ ?_
    rw [← slot_subdivide d (hw.trans hu) g hs]
    exact le_iSup_of_le i le_rfl

public lemma raw_disjoint (hw : B.mass ≤ w) (g)
    (hS : S.Good T.K) (hS' : S'.Good T.K)
    (hd : S ⊓ S' = ⊥) :
    Disjoint (T.cyl w B g S) (T.cyl w B g S') := by
  rw [disjoint_iff]
  symm
  apply eq_of_len_eq bot_le
  rw [len_bot, ← add_left_inj (len (T.cyl w B g S ⊔ T.cyl w B g S')),
    zero_add, len_val, ← T.raw_sup hw g hS hS',
    T.raw_len hw g (hS.sup hS'), T.raw_len hw g hS, T.raw_len hw g hS',
    ← add_mul, ← Row.ratio_sup_add_inf, hd, Row.ratio_bot, add_zero]

public lemma raw_restrict {B' : Box} (hb : B' ≤ B) (hw : B.mass ≤ w) (g)
    (hS : S.Good T.K) :
    T.cyl w B g S ⊓ T.slot e w B' g = T.cyl w B' g S := by
  obtain ⟨f,R,hR,hs,hi,-⟩ := IMat.complement_row S T.K
  have hw' := (Box.mass_le_mass hb).trans hw
  have hle {Q : Row e} (hQ : Q.Good T.K) : T.cyl w B' g Q ≤ T.cyl w B g Q :=
    T.raw_mono hb hw g hQ hQ (.of_forall fun _ => le_rfl)
  have hd := (T.raw_disjoint hw g hS hR.good hi).mono_right (hle hR.good)
  rw [← T.raw_top e hw', ← hs, T.raw_sup hw' g hS hR.good,
    inf_comm, sup_inf_assoc_of_le _ (hle hS), disjoint_iff.mp hd.symm, sup_bot_eq]

public lemma raw_epi (hA : A.Small T.K (u-w)) (hf : A.Full) (hw : 0 ≤ w) (hu : w ≤ u) :
    (T.mat A u w).Epi := by
  obtain ⟨B,hB,-⟩ := exists_disj_box (fun i : Empty => i.elim) hw
  apply top_unique
  rw [← T.iSup_slot_eq_top e hB]
  refine iSup_le fun g => ?_
  rw [← T.raw_top e hB.le, ← T.as_cyl (S := ⊤) hA hf hB.le hu]
  exact Pull.map_mono _ le_top

end OAI.NumberTheory.BSD.RADCOM.First

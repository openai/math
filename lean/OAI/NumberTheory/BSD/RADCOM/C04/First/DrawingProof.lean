module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Stages
import OAI.NumberTheory.BSD.RADCOM.C04.First.Bracket
import OAI.NumberTheory.BSD.RADCOM.C04.First.Paint
import OAI.NumberTheory.BSD.RADCOM.C04.First.Pull
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxPartition
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Generation

/-!
# Building portraits
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory

variable (T : First) {d : Dim T.M} {A B : Box} {S S' : ℝ → Row d} {w u : ℝ}

variable {T} in
private def edge (P : ℝ → Row d) (x : ℝ) : Row d := if 0 < x then P x else ⊤

variable [T.Seed] [T.Slots] [AngleAPI.{1,0}]


omit [T.Seed] [T.Slots] [AngleAPI.{1,0}] in
private lemma end_good (hS : Portrait T.K B.h S) :
    (edge S B.h).Good T.K := by
  unfold edge
  split
  next h => exact hS.good ⟨h,le_rfl⟩
  next => exact Row.good_top

omit [T.Seed] [T.Slots] [AngleAPI.{1,0}] in
private lemma usable (hw : B.mass ≤ w) (h : u ≤ B.h) :
    (B.band.box u).mass ≤ w :=
  (Box.mass_le_mass (Box.band_box_le h)).trans hw

private lemma czero (hw : B.mass ≤ w) (g) (hz : B.h = 0)
    {R : Row d} (hR : R.Good T.K) :
    T.cyl w B g R = ⊥ := by
  rw [← len_eq_zero, T.raw_len hw g hR, Box.mass_eq_zero.mpr hz, mul_zero]

private lemma ending (hw : B.mass ≤ w) (g) (hS : Portrait T.K B.h S) :
    T.cyl w B g (edge S B.h) ≤ T.paint w B g S := by
  rcases B.h_nonneg.eq_or_lt with h | h
  · rw [T.czero hw g h.symm (T.end_good hS)]
    exact bot_le
  · refine le_iSup₂_of_le B.h ⟨h,le_rfl⟩ ?_
    rw [edge, ite_eq_left h, Box.box_h]

private lemma inside (hw : B.mass ≤ w) (g) (hS : Portrait T.K B.h S) :
    T.paint w B g S ≤ T.slot d w B g :=
  iSup₂_le fun _ hu => (T.raw_le (usable hw hu.2) g (hS.good hu)).trans
    (slot_mono d (B.mass_nonneg.trans hw) (Box.band_box_le hu.2) g)

private lemma incl (hab : A ≤ B) (hw : B.mass ≤ w) (g)
    (hS : Portrait T.K A.h S) (hS' : Portrait T.K B.h S')
    (hle : ∀ u ∈ Set.Ioc 0 A.h, ∀ᶠ i in limFilter, S u i ≤ S' u i) :
    T.paint w A g S ≤ T.paint w B g S' := by
  refine iSup₂_le fun u hu => ?_
  have hu' : u ∈ Set.Ioc 0 B.h := ⟨hu.1, hu.2.trans hab.2⟩
  exact le_iSup₂_of_le u hu' (T.raw_mono (Box.box_le_box hab.1 le_rfl)
    (usable hw hu'.2) g (hS.good hu) (hS'.good hu') (hle u hu))

private lemma slice (hab : A ≤ B) (he : A.band = B.band) (hw : B.mass ≤ w)
    (g) (hS : Portrait T.K B.h S) :
    T.paint w B g S ⊓ T.slot d w A g = T.paint w A g S ∧
    (edge S B.h).ratio * (B.mass - A.mass) ≤
      len (T.paint w B g S) - len (T.paint w A g S) ∧
    len (T.paint w B g S) - len (T.paint w A g S) ≤
      (edge S A.h).ratio * (B.mass - A.mass) := by
  have hA := hS.restrict hab.2
  have hw' := (Box.mass_le_mass hab).trans hw
  have ha := T.inside hw' g hA
  have hj : T.paint w B g S ≤ T.paint w A g S ⊔ T.cyl w B g (edge S A.h) := by
    refine iSup₂_le fun t ht => ?_
    rcases le_total t A.h with h | h
    · apply le_sup_of_le_left
      rw [← he]
      exact le_iSup₂_of_le t ⟨ht.1,h⟩ le_rfl
    · apply le_sup_of_le_right
      refine T.raw_mono (Box.band_box_le ht.2) hw g (hS.good ht) (T.end_good hA) ?_
      unfold edge
      split
      next hp => exact hS.anti hp h ht.2
      next => exact .of_forall fun _ => le_top
  have hi : T.paint w B g S ⊓ T.slot d w A g = T.paint w A g S := by
    apply le_antisymm
    · apply (inf_le_inf hj le_rfl).trans
      rw [sup_inf_assoc_of_le _ ha, T.raw_restrict hab hw g (T.end_good hA)]
      exact sup_le le_rfl (T.ending hw' g hA)
    · exact le_inf (T.incl hab hw g hA hS (fun _ _ => .of_forall fun _ => le_rfl)) ha
  have hg {R : Row d} (hR : R.Good T.K) :
      gap (T.cyl w B g R) (T.slot d w A g) = R.ratio * (B.mass - A.mass) := by
    rw [gap_eq, T.raw_restrict hab hw g hR, T.raw_len hw g hR, T.raw_len hw' g hR,
      mul_sub]
  refine ⟨hi,?_⟩
  rw [← hi, ← gap_eq, ← hg (T.end_good hS), ← hg (T.end_good hA)]
  refine ⟨gap_mono_left (T.ending hw g hS) _, ?_⟩
  apply (gap_mono_left (hj.trans (sup_le_sup ha le_rfl)) _).trans
  rw [gap_eq_sup, gap_eq_sup, sup_comm (T.slot ..), sup_assoc, sup_idem]

private lemma volume_len (hw : B.mass ≤ w) (g) (hS : Portrait T.K B.h S) :
    len (T.paint w B g S) = B.ell * ∫ u in Set.Ioc 0 B.h, (S u).ratio := by
  let F x := len (T.paint w (B.band.box x) g S)
  let f x := B.ell * (edge S (min x B.h)).ratio
  have hf : Antitone f := by
    intro x y h
    apply mul_le_mul_of_nonneg_left _ B.ell_pos.le
    apply Row.ratio_mono
    have h' := min_le_min h (le_refl B.h)
    by_cases hx : 0 < min x B.h
    · rw [edge, ite_eq_left (hx.trans_le h'), edge, ite_eq_left hx]
      exact hS.anti hx h' (min_le_right ..)
    · unfold edge
      rw [ite_eq_right hx]
      exact .of_forall fun _ => le_top
  have inc a b (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ B.h) :
      (b-a) * f b ≤ F b - F a ∧ F b - F a ≤ (b-a) * f a := by
    have he x (hx : x ≤ B.h) (h0 : 0 ≤ x) :
        (b-a) * f x = (edge S (B.band.box x).h).ratio *
          ((B.band.box b).mass - (B.band.box a).mass) := by
      simp only [f, min_eq_left hx, Box.mass, Band.h_box, max_eq_left ha,
        max_eq_left (ha.trans hab), max_eq_left h0, Band.band_box]
      ring
    rw [he b hb (ha.trans hab), he a (hab.trans hb) ha]
    exact (T.slice (Box.box_le_box le_rfl hab) rfl (usable hw hb) g
      (hS.restrict (Box.band_box_le hb).2)).2
  have eq : F B.h - F 0 = ∫ x in (0:ℝ)..B.h, f x :=
    le_antisymm (Jet.left_bound f F hf B.h_nonneg (fun a b ha h hb => (inc a b ha h hb).2))
      (right_bound f F hf B.h_nonneg (fun a b ha h hb => (inc a b ha h hb).1))
  have hz : F 0 = 0 := by simp [F, paint]
  rw [hz, sub_zero, intervalIntegral.integral_of_le B.h_nonneg] at eq
  unfold F at eq
  rw [Box.box_h] at eq
  rw [eq, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc
    (fun x hx => by unfold f; rw [min_eq_left hx.2, edge, ite_eq_left hx.1])

private lemma join_rule (hw : B.mass ≤ w) (g)
    (hS : Portrait T.K B.h S) (hS' : Portrait T.K B.h S') :
    T.paint w B g S ⊔ T.paint w B g S' = T.paint w B g (S ⊔ S') := by
  unfold paint
  rw [← iSup_sup_eq]
  refine iSup_congr fun u => ?_
  rw [← iSup_sup_eq]
  exact iSup_congr fun hu => (T.raw_sup (usable hw hu.2) g (hS.good hu) (hS'.good hu)).symm

private lemma meet_rule (hw : B.mass ≤ w) (g)
    (hS : Portrait T.K B.h S) (hS' : Portrait T.K B.h S')
    (h : Portrait T.K B.h (S ⊓ S')) :
    T.paint w B g S ⊓ T.paint w B g S' = T.paint w B g (S ⊓ S') := by
  symm
  apply eq_of_len_eq (le_inf
    (T.incl le_rfl hw g h hS (fun _ _ => .of_forall fun _ => inf_le_left))
    (T.incl le_rfl hw g h hS' (fun _ _ => .of_forall fun _ => inf_le_right)))
  have hs := hS.sup hS'
  rw [← add_left_inj (len (T.paint w B g S ⊔ T.paint w B g S')), len_val,
    T.join_rule hw g hS hS', T.volume_len hw g h, T.volume_len hw g hs,
    T.volume_len hw g hS, T.volume_len hw g hS', add_comm,
    ← mul_add, ← mul_add,
    ← integral_add hs.integrableOn h.integrableOn,
    ← integral_add hS.integrableOn hS'.integrableOn]
  simp only [Pi.sup_apply, Pi.inf_apply, Row.ratio_sup_add_inf]

omit [T.Seed] [AngleAPI.{1,0}] in
private lemma split_rule (hw : B.mass ≤ w) (g) (S : ℝ → Row d)
    {ι : Type} [Finite ι] {f : ι → Band} (hs : B.band.Subdivision f) :
    (⨆ i, T.paint w (B.withBand (f i)) g S) = T.paint w B g S := by
  unfold paint
  simp only [Box.h_withBand]
  rw [iSup_comm]
  refine iSup_congr fun u => ?_
  rw [iSup_comm]
  exact iSup_congr fun hu => (T.raw_subdivide (usable hw hu.2) g _ hs).symm

private lemma restrict_rule (hab : A ≤ B) (hw : B.mass ≤ w) (g)
    (hS : Portrait T.K B.h S) :
    T.paint w B g S ⊓ T.slot d w A g = T.paint w A g S := by
  obtain ⟨ι,_,f,hs,k,hk⟩ := Band.exists_subdivision_mem hab.1
  have hw' (i) : (B.withBand (f i)).mass ≤ w :=
    (Box.mass_le_mass (B.withBand_le (hs.le i))).trans hw
  have hi : iSupIndep (fun i => T.slot d w (B.withBand (f i)) g) := by
    rw [iSupIndep_iff_len, slot_subdivide d hw g hs]
    simp only [len_slot d hw, len_slot d (hw' _), ← Finset.mul_sum, hs.sum_withBand_mass]
  have h : T.paint w B g S ⊓ T.slot d w (B.withBand (f k)) g =
      T.paint w (B.withBand (f k)) g S := by
    rw [inf_comm, ← T.split_rule hw g S hs]
    exact hi.inf_iSup_component (fun i => T.inside (hw' i) g hS) k
  have ha : A ≤ B.withBand (f k) := ⟨hk.ge,hab.2⟩
  rw [← (T.slice ha hk.symm (hw' k) g hS).1, ← h, inf_assoc,
    inf_eq_right.mpr (slot_mono d (B.mass_nonneg.trans hw) ha g)]

private lemma flat (hw : B.mass ≤ w) (g)
    {R : Row d} (hR : R.Good T.K) :
    T.paint w B g (fun _ => R) = T.cyl w B g R := by
  apply le_antisymm
  · exact iSup₂_le fun _ hu =>
      T.raw_mono (Box.band_box_le hu.2) hw g hR hR (.of_forall fun _ => le_rfl)
  · rcases B.h_nonneg.eq_or_lt with h | h
    · rw [T.czero hw g h.symm hR]
      exact bot_le
    · refine le_iSup₂_of_le B.h ⟨h,le_rfl⟩ ?_
      rw [Box.box_h]

public theorem drawingStage : DrawingStage where
  drawing T _ _ := {
    epi_mat := T.raw_epi
    map_slot := fun hA => T.as_cyl hA (.of_forall fun _ => rfl)
    cyl_top := fun d _ _ hw => T.raw_top d hw
    paint_const := fun hw g _ h => T.flat hw g h
    len_paint := fun hw g _ h => T.volume_len hw g h
    paint_mono := fun h hw g _ _ hs => T.incl h hw g hs
    paint_sup := fun hw g _ _ hs => T.join_rule hw g hs
    paint_inf := fun hw g _ _ hs => T.meet_rule hw g hs
    paint_restrict := fun h hw g _ hs => T.restrict_rule h hw g hs
    paint_subdivide := fun hw g _ _ _ _ _ hs => T.split_rule hw g _ hs
    map_paint := by
      intro d e A w u B hA hu hw g S hS
      simp only [paint, Pull.map_iSup]
      exact iSup_congr fun _ => iSup_congr fun ht =>
        T.raw_map hA (usable hu ht.2) hw g (hS.good ht) }

end OAI.NumberTheory.BSD.RADCOM.First

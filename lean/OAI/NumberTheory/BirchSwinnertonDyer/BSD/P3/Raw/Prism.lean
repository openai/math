module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Notch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Dispatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Folio.Sends.Two

/-!
# Refraction

Split bands according to zones, using the Chinese remainder
axiom. Projectors are intrinsic by beam detection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits


namespace BSD.P3.Raw
open SharedCat P2 P4

variable {C : Context} {b : Cabin C} {D E : Sheet C} {a : Spokes}
    {M : FAb} {v : Place ℚ} {U V W : Zones v} {k l : ℝ}

namespace Cabin

lemma part_split (t : ℝ) (U V : Zones v) :
    part v (U ⊓ V) t + part v (U ⊓ Vᶜ) t = part v U t := by
  apply Subtype.ext
  change _ • _ + _ • _ = _ • _
  rw [← smul_add]
  congr 1
  ext x
  induction x using PlaceOver.lab_cases v with
  | onLab x =>
    rw [Pole.add_apply, Pole.sector_lab, Pole.sector_lab, Pole.sector_lab]
    have sp : ∀ w : Zones v, x ∈ U ⊓ w ↔ x ∈ U ∧ x ∈ w := fun _ => Iff.rfl
    have cn : x ∈ Vᶜ ↔ x ∉ V := Iff.rfl
    split_ifs <;> simp_all
  | off x hx => simp only [Pole.add_apply,Pole.sector_off _ _ hx,add_zero]

lemma stamp_add (b : Cabin C) (a) (p q) :
    b.stamp a p + b.stamp a q = b.stamp a (p+q) :=
  Subtype.ext (Twist.unary_add ..).symm

namespace Covers

variable (h : b.Covers D a) (M : FAb)

include h in
lemma split_zoom (U V : Zones v) (k l : ℝ) :
    IsIso (prod.lift
      (b.res M (b.zoom_le D a v (inf_le_left (b := V) (a := U)) k l))
      (b.res M (b.zoom_le D a v (inf_le_left (b := Vᶜ) (a := U)) k l))) := by
  apply Folio.Sends.split
  · rw [stamp_add,part_split]
  · exact h.fits.neutral_inc M (b.neutral_root M a
      (part_apart (disjoint_compl_right.mono inf_le_right inf_le_right) _ _))

variable (v : Place ℚ) (U : Zones v) (k l : ℝ)

lemma split_look :
    IsIso (prod.lift (h.look M v U k l) (h.look M v Uᶜ k l)) := by
  unfold look
  rw [← prod.comp_lift]
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ _ ?_
  apply Folio.Sends.split
  · rw [stamp_add,part_add_compl]
  · exact h.fits.neutral_inc M (b.neutral_root M a (part_apart disjoint_compl_right _ _))

lemma look_ext {Z : Curr C} {f g : Z ⟶ ((D.wide a M).band v).B k l}
    (e : f ≫ h.look M v U k l = g ≫ h.look M v U k l)
    (e' : f ≫ h.look M v Uᶜ k l = g ≫ h.look M v Uᶜ k l) :
    f = g := by
  have := h.split_look M v U k l
  rw [← cancel_mono (prod.lift (h.look M v U k l) (h.look M v Uᶜ k l))]
  rw [prod.comp_lift, prod.comp_lift,e,e']

def filter :
    ((D.wide a M).band v).B k l ⟶ ((D.wide a M).band v).B k l :=
  have := h.split_look M v U k l
  prod.lift (h.look M v U k l) 0 ≫ inv (prod.lift (h.look M v U k l) (h.look M v Uᶜ k l))

private lemma filter_both :
    h.filter M v U k l ≫ prod.lift (h.look M v U k l) (h.look M v Uᶜ k l) =
      prod.lift (h.look M v U k l) 0 := by
  have := h.split_look M v U k l
  rw [filter,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

@[reassoc] lemma filter_look :
    h.filter M v U k l ≫ h.look M v U k l = h.look M v U k l := by
  simpa only [Category.assoc,prod.lift_fst] using h.filter_both M v U k l =≫ prod.fst

@[reassoc] lemma filter_look_compl :
    h.filter M v U k l ≫ h.look M v Uᶜ k l = 0 := by
  simpa only [Category.assoc,prod.lift_snd] using h.filter_both M v U k l =≫ prod.snd

end Covers

lemma zoom_anti (b : Cabin C) (D a v U) {k l k' l' : ℝ} (hk : k' ≤ k) (hl : l' ≤ l) :
    b.zoom D a v U k l ≤ b.zoom D a v U k' l' := by
  have e := b.top_mono D a (a' := a) (le_refl D) (show a.root = a.root from rfl)
    ((Finsupp.single_le_single (i := v)).mpr (neg_le_neg hk))
  refine ⟨e, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · refine ⟨_,List.mem_cons_self, ?_⟩
    change (b.rect D + b.rise a _) - Twist.unary _ (part _ _ _).val ≤
      (b.rect D + b.rise a _) - Twist.unary _ (part _ _ _).val
    rw [add_sub_assoc,add_sub_assoc,add_le_add_iff_left]
    change Twist.unary _ (Pole.uniform _) - _ ≤ Twist.unary _ (Pole.uniform _) - _
    rw [← Twist.unary_sub,← Twist.unary_sub,Twist.unary_le_unary,Pole.uniform_single,
      Pole.uniform_single]
    rw [sub_le_sub_iff,add_comm,← sub_le_sub_iff,← sub_smul]
    change max _ _ • _ - max _ _ • _ ≤ _
    rw [← sub_smul]
    apply (smul_le_smul_of_nonneg_right _ (Pole.sector_nonneg _ _)).trans
      (smul_le_smul_of_nonneg_left (Pole.sector_le v U) (by linarith))
    grind
  · exact ⟨p,List.mem_cons_of_mem _ hp, sub_le_sub_right e _⟩

lemma zoom_spread {D E : Sheet C} (d : D ≤ E) (b : Cabin C) (a v U k l) :
    b.zoom D a v U k l ≤ b.zoom E a v U k l :=
  Folio.le_of_subset (b.top_mono D a d rfl le_rfl) fun _ => id

namespace Covers

variable (h : b.Covers D a) (h' : b.Covers E a) (M : FAb)
   (v : Place ℚ) (U : Zones v)

@[reassoc] lemma tr_look {k l k' l' : ℝ} (hk : k' ≤ k) (hl : l' ≤ l) :
    ((D.wide a M).band v).tr hk hl ≫ h.look M v U k' l' =
      h.look M v U k l ≫ b.res M (b.zoom_anti D a v U hk hl) := by
  rw [← cancel_epi (h.tape M v k l).hom,tape_tr_assoc,tape_look,tape_look_assoc,
    Folio.Sends.res_comp,Folio.Sends.res_comp]

@[reassoc] lemma filter_tr {k l k' l' : ℝ} (hk : k' ≤ k) (hl : l' ≤ l) :
    h.filter M v U k l ≫ ((D.wide a M).band v).tr hk hl =
      ((D.wide a M).band v).tr hk hl ≫ h.filter M v U k' l' := by
  apply h.look_ext M v U
  · rw [Category.assoc,tr_look,filter_look_assoc,Category.assoc,filter_look,tr_look]
  · rw [Category.assoc,tr_look,filter_look_compl_assoc,zero_comp,Category.assoc,
      filter_look_compl,comp_zero]

variable (k l : ℝ)

@[reassoc] lemma shine_look (d : D ≤ E) :
    Sheet.shine d h.valid M v k l ≫ h'.look M v U k l =
      h.look M v U k l ≫ b.res M (b.zoom_spread d a v U k l) := by
  rw [← cancel_epi (h.tape M v k l).hom]
  unfold Sheet.shine
  rw [h.tape_shift_assoc h' M v d le_rfl (b.reads_same M d rfl v le_rfl le_rfl),
    tape_look,tape_look_assoc,Folio.Sends.res_comp,Folio.Sends.res_comp]

end Covers
end Cabin

open Cabin

namespace Beam

variable {i t : ℝ} (p : Beam D E i U t)
include p

lemma covers (h : b.Covers D a) (hi : i ∈ b.range) :
    b.Covers E a := by
  refine { h with room := ?_ }
  intro j hj
  obtain rfl|ne := eq_or_ne j i
  · exact hi
  exact h.room (by simpa [p.off _ ne] using hj)

lemma top (hi : i ∈ b.range) (a : Spokes) (o) :
    b.top D a o + (b.nick i (part v U t)).val = b.top E a o := by
  rw [Cabin.top,Cabin.top,b.rect_add D hi p.center p.off, add_right_comm]
  simp [nick,part,unaryCut,p.nn]

lemma iso_zoom (h : b.Covers D a) (hi : i ∈ b.range)
    (hν : b.Neutral M a (part v V (l-k)) (b.nick i (part v U t))) :
    IsIso (b.res M (b.zoom_spread p.le a v V k l)) :=
  h.fits.notch_iso M hν _ (p.top hi a _)

variable (q : Beam D E a.root U t)
omit p
include q

lemma iso_zoom_root (h : b.Covers D a) (M : FAb) (k l : ℝ) (s : Disjoint V U) :
    IsIso (b.res M (b.zoom_spread q.le a v V k l)) :=
  q.iso_zoom h h.fits.hub (b.neutral_root M a (part_apart s _ _))

lemma zero_zoom (h : b.Covers D a) (M : FAb) (ht : l-k ≤ t) :
    b.res M (b.zoom_spread q.le a v U k l) = 0 := by
  refine (Folio.Sends.res_of_deg (ps := _ :: _) _).trans ?_
  change (sections ..).map ((b.Notch ..).map _) = 0
  have m := b.stamp_mono a (part_mono v U ht)
  rw [(QSlot.killed _ List.mem_cons_self).eq_zero _ ?_,Functor.map_zero]
  exact (add_le_add_right (show _ ≤ (_ : b.T) from m) _).trans (q.top h.fits.hub a _).le

end Beam

lemma Cabin.Covers.detects_filter (h : b.Covers D a) (M : FAb)
    (v : Place ℚ) (U : Zones v) (k l) :
    D.Detects a M v U k l (h.filter M v U k l) where
  dark _ _ _ p ht := by
    apply (p.covers h h.fits.hub).look_ext M v U
    · rw [Category.assoc,h.shine_look,p.zero_zoom h M ht,comp_zero,comp_zero,zero_comp]
    · rw [Category.assoc,h.shine_look,filter_look_compl_assoc,zero_comp,zero_comp]
  light _ _ _ p ht := by
    apply (p.covers h h.fits.hub).look_ext M v U
    · rw [Category.assoc,h.shine_look,filter_look_assoc]
    · rw [Category.assoc,h.shine_look,p.zero_zoom h M ht,comp_zero,comp_zero]

open Wide.Band in
/-- Characterization by reaction to sheet increase. -/
lemma Sheet.detects_shade (D : Sheet C) (a : Spokes) (M : FAb)
    (v : Place ℚ) (U : Zones v) (k l : ℝ) :
    D.Detects a M v U k l (D.shade a M v U k l) := by
  by_cases h : Valid C a
  · obtain ⟨b,hb⟩ := (Cabin.eventually_covers D h).exists
    apply detects_of_exists
    refine ⟨_,Rep.strict_fits (hb.filter M v U)
      (fun hk hl => (hb.filter_tr M v U hk hl).symm),fun i j => ?_⟩
    rw [Rep.strict_app]
    exact hb.detects_filter ..
  · constructor <;> intro hh <;> contradiction

lemma Cabin.Covers.eq_look_of_shine (h : b.Covers D a) (sep : Disjoint V U)
    {Z : Curr C} {x y : Z ⟶ ((D.wide a M).band v).B k l}
    (he : ∀ {E t} (p : Beam D E a.root U t), l-k ≤ t →
      x ≫ Sheet.shine p.le h.valid M v k l = y ≫ Sheet.shine p.le h.valid M v k l) :
    x ≫ h.look M v V k l = y ≫ h.look M v V k l := by
  obtain ⟨E,p⟩ := exists_beam D (b.block.subset h.fits.hub) U (le_max_right (l-k) 0)
  have := p.iso_zoom_root h M k l sep
  rw [← cancel_mono (b.res M (b.zoom_spread p.le a v V k l)),
    Category.assoc, Category.assoc,
    ← h.shine_look (p.covers h h.fits.hub), ← Category.assoc,he p (le_max_left ..),
    Category.assoc]

lemma Sheet.Detects.unique {x y}
    (hx : D.Detects a M v U k l x) (hy : D.Detects a M v U k l y)
    (h : Valid C a) : x = y := by
  obtain ⟨b,hb⟩ := (Cabin.eventually_covers D h).exists
  exact hb.look_ext M v U k l
    (hb.eq_look_of_shine disjoint_compl_right fun p ht =>
      (hx.light h p ht).trans (hy.light h p ht).symm)
    (hb.eq_look_of_shine disjoint_compl_left fun p ht =>
      (hx.dark h p ht).trans (hy.dark h p ht).symm)

namespace Cabin.Covers

variable {b : Cabin C} {D : Sheet C} {a : Spokes}
  (h : b.Covers D a) (M : FAb)
  (v : Place ℚ) (U : Zones v) (k l : ℝ)

lemma shade_eq :
    D.shade a M v U k l = h.filter M v U k l :=
  (D.detects_shade ..).unique (h.detects_filter ..) h.valid

@[reassoc] lemma shade_look :
    D.shade a M v U k l ≫ h.look M v U k l =
      h.look M v U k l := by
  rw [h.shade_eq,filter_look]

@[reassoc] lemma shade_look_compl :
    D.shade a M v U k l ≫ h.look M v Uᶜ k l = 0 := by
  rw [h.shade_eq,filter_look_compl]


variable {U} {V : Zones v}

@[reassoc] lemma shade_look_le (e : V ≤ U) :
    D.shade a M v U k l ≫ h.look M v V k l = h.look M v V k l := by
  rw [← h.look_zoom M v e, h.shade_look_assoc]

@[reassoc] lemma shade_look_disjoint (e : Disjoint V U) :
    D.shade a M v U k l ≫ h.look M v V k l = 0 := by
  rw [← h.look_zoom M v e.le_compl_right, h.shade_look_compl_assoc,zero_comp]
end Cabin.Covers

lemma Sheet.shade_add_compl (D : Sheet C) {a} (h : Valid C a)
    (M : FAb) (v : Place ℚ) (U : Zones v) (k l : ℝ) :
    D.shade a M v U k l + D.shade a M v Uᶜ k l = 𝟙 _ := by
  obtain ⟨b,h⟩ := (Cabin.eventually_covers D h).exists
  have hz := h.shade_look_compl M v Uᶜ k l
  rw [compl_compl] at hz
  apply h.look_ext M v U k l
  · rw [Preadditive.add_comp,hz,h.shade_look,add_zero,Category.id_comp]
  · rw [Preadditive.add_comp,h.shade_look_compl,h.shade_look,zero_add,Category.id_comp]


namespace Cabin.Covers

lemma look_ext_inf (h : b.Covers D a) (U V : Zones v)
    {Z : Curr C} {x y : Z ⟶ ((D.wide a M).band v).B k l}
    (e : x ≫ h.look M v (U ⊓ V) k l = y ≫ h.look M v (U ⊓ V) k l)
    (e' : x ≫ h.look M v (U ⊓ Vᶜ) k l = y ≫ h.look M v (U ⊓ Vᶜ) k l) :
    x ≫ h.look M v U k l = y ≫ h.look M v U k l := by
  have := h.split_zoom M U V k l
  rw [← cancel_mono (prod.lift
      (b.res M (b.zoom_le D a v (inf_le_left (b := V) (a := U)) k l))
      (b.res M (b.zoom_le D a v (inf_le_left (b := Vᶜ) (a := U)) k l)))]
  rw [prod.comp_lift,prod.comp_lift]
  simp only [Category.assoc]
  rw [h.look_zoom M v (inf_le_left (b := V)),h.look_zoom M v (inf_le_left (b := Vᶜ)),e,e']

@[reassoc] lemma coeff_look (h : b.Covers D a) {N : FAb} (f : M ⟶ N)
    (v : Place ℚ) (U : Zones v) (k l : ℝ) :
    ((D.coeff a f).localMap v).app ((D.coeff_fits a f v).refl k)
        ((D.coeff_fits a f v).refl l) ≫ h.look N v U k l =
      h.look M v U k l ≫ (b.zoom D a v U k l).map (b.change f) := by
  rw [← cancel_epi (h.tape M v k l).hom,tape_coeff_assoc,tape_look,tape_look_assoc]
  exact (Folio.Sends.res_nat ..).symm

end Cabin.Covers

namespace Sheet
open Wide.Band

variable (D) (ha : Valid C a) (M : FAb) (v : Place ℚ) (U V : Zones v)
include ha

@[reassoc] lemma shade_mul (k l) :
    D.shade a M v U k l ≫ D.shade a M v V k l = D.shade a M v (U ⊓ V) k l := by
  obtain ⟨b,h⟩ := (Cabin.eventually_covers D ha).exists
  apply h.look_ext M v V
  · apply h.look_ext_inf V U
    · rw [inf_comm V U,Category.assoc,h.shade_look_le M v k l inf_le_right,
        h.shade_look_le M v k l inf_le_left,h.shade_look]
    · have d : Disjoint (V ⊓ Uᶜ) U := disjoint_compl_left.mono_left inf_le_right
      rw [Category.assoc,h.shade_look_le M v k l inf_le_left,
        h.shade_look_disjoint M v k l d, h.shade_look_disjoint M v k l (d.mono_right inf_le_left)]
  · rw [Category.assoc,h.shade_look_compl,comp_zero,
      h.shade_look_disjoint M v k l (disjoint_compl_left.mono_right inf_le_right)]

@[reassoc] lemma eye_mul :
    D.eye a M v U ≫ D.eye a M v V = D.eye a M v (U ⊓ V) := by
  refine Hom.ext _ _ fun k l => ?_
  have e := D.shade_mul ha M v U V k l
  rw [Hom.app_app] at e
  exact ⟨_,_,_,_,_,_,e⟩

lemma eye_add_compl :
    D.eye a M v U + D.eye a M v Uᶜ = 𝟙 _ := by
  refine Hom.ext _ _ fun k l => ?_
  have e := D.shade_add_compl ha M v U k l
  rw [← Hom.app_add] at e
  exact ⟨_,_,_,_,_,_,e.trans (Hom.app_id_self ..).symm⟩

lemma eye_top : D.eye a M v ⊤ = 𝟙 _ := by
  obtain ⟨b,h⟩ := (Cabin.eventually_covers D ha).exists
  refine Hom.ext _ _ fun k l => ?_
  have := h.iso_look_top M v k l
  have e : D.shade a M v ⊤ k l = 𝟙 _ := by
    rw [← cancel_mono (h.look M v ⊤ k l),h.shade_look,Category.id_comp]
  exact ⟨_,_,_,_,_,_,e.trans (Hom.app_id_self ..).symm⟩

lemma eye_bot : D.eye a M v ⊥ = 0 := by
  simpa [D.eye_top ha] using D.eye_add_compl ha M v ⊥

lemma eye_sup (e : Disjoint U V) :
    D.eye a M v (U ⊔ V) = D.eye a M v U + D.eye a M v V := by
  calc
    _ = D.eye a M v (U ⊔ V) ≫ (D.eye a M v U + D.eye a M v Uᶜ) := by
      rw [D.eye_add_compl ha,Category.comp_id]
    _ = _ := by
      rw [Preadditive.comp_add,D.eye_mul ha,D.eye_mul ha,inf_eq_right.mpr le_sup_left,
        inf_sup_right,inf_compl_eq_bot,bot_sup_eq,inf_eq_left.mpr e.symm.le_compl_right]

@[reassoc] lemma eye_coeff {M N : FAb} (f : M ⟶ N) :
    D.eye a M v U ≫ (D.coeff a f).localMap v =
      (D.coeff a f).localMap v ≫ D.eye a N v U := by
  obtain ⟨b,h⟩ := (Cabin.eventually_covers D ha).exists
  refine Hom.ext _ _ fun k l => ?_
  have s := D.coeff_fits a f v
  let g := ((D.coeff a f).localMap v).app (s.refl k) (s.refl l)
  have e : D.shade a M v U k l ≫ g = g ≫ D.shade a N v U k l := by
    apply h.look_ext N v U
    · rw [Category.assoc,Category.assoc,h.shade_look,h.coeff_look,h.shade_look_assoc]
    · rw [Category.assoc,Category.assoc,h.shade_look_compl,comp_zero,h.coeff_look,
        h.shade_look_compl_assoc,zero_comp]
  rw [Hom.app_app,Hom.app_app] at e
  exact ⟨_,_,_,_,_,_,e⟩

end Sheet
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer

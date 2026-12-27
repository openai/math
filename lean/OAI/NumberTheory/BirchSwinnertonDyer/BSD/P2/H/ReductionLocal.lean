module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Reduction

/-!
# Local computations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

open Subobject

namespace RHom

variable [Bundle X] [Bundle Y]

lemma debt_from_zero (f : RHom X Y) (m : Meter A) (d : Depth A) :
    f.debt m 0 d = (f ≫ᵣ (d.turn Y).inv).pole m :=
  (Depth.turn_valid m 0 X m.cost_zero).pole_pre _

lemma image_feed_le_down {m : Meter A} {d e : Depth A} {C : A.C} {f : RHom X Y}
    (h : f.debt m 0 e = 0) (hm : d.zone ≤ m) (hk : d.Kills C) :
    imageSubobject (f.feed C) ≤ e.down (C⊗Y) := by
  rw [debt_from_zero] at h
  change Valid .. at h
  have hn := h.mono hm
  have k : (f ≫ᵣ (e.turn Y).inv) ≫ᵣ map (e.tr Y) = f := by
    change _ ≫ᵣ (e.turn Y).hom = _
    rw [assoc,RIso.inv_hom,comp_one]
  rw [← k, feed_comp hk hn (.map ..), feed_map, e.down_tensor, image_comp]
  exact push_le_image ..

lemma debt_formula (f : RHom X Y) (m : Meter A) (d : Depth A) :
    f.debt m 0 d =
      f.pole m + m.fee ((imageSubobject f.forth).push (d.π Y)) := by
  have le : (f ≫ᵣ (d.turn Y).inv).dom ≤ f.dom := by
    apply f.le_dom (q := (f ≫ᵣ (d.turn Y).inv).forth ≫ d.tr Y)
    rw [map_comp,map_forth,← d.turn_hom,assoc,assoc,RIso.inv_hom,comp_one]
  rw [debt_from_zero, pole_def,m.index_step (lift_dom _) le,dom_comp_pull,d.turn_inv_dom,
    m.index_pull]
  exact add_comm ..

variable {d : Depth A} {f : RHom X Y}

omit [Bundle Y] in
lemma image_red (hf : f.Valid d.zone) :
    imageSubobject (f.red d) = (imageSubobject f.forth).push (d.π Y) := by
  have := hf.isIso
  rw [← image_comp_epi (d.redMap f.dom.arrow), red_dom hf, Depth.redMap_image]

lemma debt_red {m : Meter A} (hm : d.zone ≤ m) (hf : f.Valid m) :
    f.debt m 0 d = size (imageSubobject (f.red d)) := by
  rw [debt_formula,hf.pole_eq,zero_add,← image_red (hf.mono hm),size_eq_subdeg]
  have hk := (d.kills_red Y).of_mono (imageSubobject (f.red d)).arrow
  exact le_antisymm (m.le_deg _) (hk.zone_fee.ge.trans (Meter.fee_mono hm _))

lemma red_zero_iff {m : Meter A} (hm : d.zone ≤ m) (hf : f.Valid m) :
    f.red d = 0 ↔ f.debt m 0 d = 0 := by
  rw [debt_red hm hf,size_eq_zero,image_eq_bot_iff]

lemma red_zero_of_debt {m : Meter A} (hm : d.zone ≤ m) (h : f.debt m 0 d = 0) :
    f.red d = 0 :=
  (red_zero_iff hm (valid_of_debt _ _ _ m.cost_zero h)).mpr h

lemma red_zero_of_carries {c : Depth A} (hc : d.Coprm c) (h : Carries c d f.gen) :
    f.red d = 0 := by
  apply red_zero_of_debt le_rfl
  rw [← debt_add_source _ _ _ _ hc.zone_cost, zero_add]
  exact debt_of_carries _ _ h

lemma valid_red_of_locates {p} (h : Locates d f.gen p) :
    f.Valid d.zone ∧ f.red d = p := by
  obtain ⟨c,hc,q,hq,hp⟩ := h
  have k : map q = map (c.tr X) ≫ᵣ f := RHom.ext hq
  have := hc.isIso_redMap_tr X
  have hf : f.Valid d.zone := .of_span k
  refine ⟨hf, ?_⟩
  rw [← cancel_epi (d.redMap (c.tr X)),red_span hf k,hp]

lemma locates_red {c : Depth A} (hc : d.Coprm c) (h : Carries c 0 f.gen) :
    Locates d f.gen (f.red d) := by
  obtain ⟨p,hp⟩ := h.exists_locates hc
  rw [(valid_red_of_locates hp).2]
  exact hp

lemma red_tensor [Bundle X'] [Bundle Y'] {g : RHom X' Y'}
    (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f.tensor g).red d = d.redTensorMap (f.red d) (g.red d) := by
  have eq : map (f.forth ⊗ₘ g.forth) =
      map (f.dom.arrow ⊗ₘ g.dom.arrow) ≫ᵣ f.tensor g := by
    rw [map_tensorHom,map_tensorHom,map_forth,map_forth,tensor_comp]
  have := hf.isIso
  have := hg.isIso
  have : IsIso (d.redMap (f.dom.arrow ⊗ₘ g.dom.arrow)) := by
    rw [Depth.redMap_tensorHom,Depth.redTensorMap]
    infer_instance
  rw [← cancel_epi (d.redMap (f.dom.arrow ⊗ₘ g.dom.arrow)),
    red_span (hf.tensor hg) eq,Depth.redMap_tensorHom,Depth.redMap_tensorHom,
    Depth.redTensorMap_comp,red_dom hf,red_dom hg]

lemma red_left (hf : f.Valid d.zone) (Z : A.C) [Bundle Z] :
    (f.left Z).red d = d.redTensorMap (𝟙 _) (f.red d) := by
  rw [left,red_tensor (.one _) hf,red_one]

lemma red_right (hf : f.Valid d.zone) (Z : A.C) [Bundle Z] :
    (f.right Z).red d = d.redTensorMap (f.red d) (𝟙 _) := by
  rw [right,red_tensor hf (.one _),red_one]

@[reassoc] lemma red_right_redLeft (hf : f.Valid d.zone) (Z : A.C) [Bundle Z] :
    (f.right Z).red d ≫ (d.redLeft Y Z).hom =
      (d.redLeft X Z).hom ≫ f.red d ▷ Z := by
  rw [red_right hf,Depth.redTensorMap_id_right]

@[reassoc] lemma red_left_redLeft (hf : f.Valid d.zone) (Z : A.C) [Bundle Z] :
    (f.left Z).red d ≫ (d.redLeft Z Y).hom =
      (d.redLeft Z X).hom ≫ f.feed (d.red Z) := by
  rw [← cancel_mono (d.red Z ◁ d.π Y),Category.assoc,Category.assoc,
    feed_π (d.kills_red Z) hf,← Category.assoc (d.redLeft Z X).hom]
  change _ ≫ (d.redTensor Z Y).hom = (d.redTensor Z X).hom ≫ _
  rw [red_left hf, Depth.redTensorMap]
  simp

@[reassoc] lemma red_left_redRight (hf : f.Valid d.zone) (Z : A.C) [Bundle Z] :
    (f.left Z).red d ≫ (d.redRight Z Y).hom =
      (d.redRight Z X).hom ≫ Z ◁ f.red d := by
  have k (W : A.C) : (d.redRight Z W).hom ≫ d.π Z ▷ d.red W = (d.redTensor Z W).hom := by
    rw [← cancel_epi (d.π _), Depth.π_redRight_hom_assoc,Depth.π_redTensor_hom,tensorHom_def']
  rw [← cancel_mono (d.π Z ▷ d.red Y),Category.assoc,k,Category.assoc,whisker_exchange,
    ← Category.assoc (d.redRight Z X).hom,k,red_left hf,Depth.redTensorMap]
  simp

@[reassoc] lemma feed_right {C : A.C} (hk : d.Kills C) (hf : f.Valid d.zone)
    (Z : A.C) [Bundle Z] :
    (f.right Z).feed C ≫ (α_ C Y Z).inv =
      (α_ C X Z).inv ≫ f.feed C ▷ Z := by
  have eq : map (f.forth ▷ Z) = map (f.dom.arrow ▷ Z) ≫ᵣ f.right Z := by
    rw [map_whiskerRight,map_whiskerRight,map_forth,right_comp]
  have := hf.isIso
  have : IsIso (d.redMap (f.dom.arrow ▷ Z)) := by
    rw [Depth.redMap_whiskerRight,Depth.redTensorMap]
    infer_instance
  have := hk.isIso_tensor_of_red (f.dom.arrow ▷ Z)
  rw [← cancel_epi (C ◁ (f.dom.arrow ▷ Z)),feed_span_assoc hk (hf.right Z) eq]
  rw [associator_inv_naturality_middle, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight,feed_dom hk hf]

@[reassoc] lemma feed_left {C : A.C} (hk : d.Kills C) (hf : f.Valid d.zone)
    (Z : A.C) [Bundle Z] :
    (f.left Z).feed C ≫ (α_ C Z Y).inv =
      (α_ C Z X).inv ≫ f.feed (C⊗Z) := by
  have eq : map (Z ◁ f.forth) = map (Z ◁ f.dom.arrow) ≫ᵣ f.left Z := by
    rw [map_whiskerLeft,map_whiskerLeft,map_forth,left_comp]
  have := hf.isIso
  have : IsIso (d.redMap (Z ◁ f.dom.arrow)) := by
    rw [Depth.redMap_whiskerLeft,Depth.redTensorMap]
    infer_instance
  have := hk.isIso_tensor_of_red (Z ◁ f.dom.arrow)
  rw [← cancel_epi (C ◁ (Z ◁ f.dom.arrow)),feed_span_assoc hk (hf.left Z) eq,
    associator_inv_naturality_right, associator_inv_naturality_right_assoc,
    feed_dom (hk.tensor_right Z) hf]

lemma spec_push_le (hf : f.Valid d.zone) {S : Cut X} (hs : Rational S) :
    (d.spec S).push (f.red d) ≤ d.spec (f.push S) := by
  let p := f.dom.arrow
  let T := pullCut p S
  have ht : Rational T := hs.pull p
  have eq : pushCut p T = S := pushCut_pullCut_of_epi ..
  have := hf.isIso
  have k : (d.spec T).push (d.redMap p) = d.spec S := by
    refine eq_of_le_of_size_eq ((d.spec_push_le ht p).trans_eq (congrArg d.spec eq)) ?_
    rw [size_eq_subdeg, subdeg_push_mono, ← size_eq_subdeg, d.size_spec ht, d.size_spec hs]
    have : size S = size T := (congrArg size eq).symm.trans (size_pushCut_mono ..)
    rw [this]
  have e : pushCut f.forth T = f.push S := by
    rw [pushCut,gen_forth,Subobject.push_comp]
    exact congrArg f.push eq
  rw [← k, ← Subobject.push_comp, red_dom hf, ← e]
  exact d.spec_push_le ht _

lemma image_red_le_spec (hf : f.Valid d.zone) :
    imageSubobject (f.red d) ≤ d.spec (f.push ⊤) := by
  simpa [push_top] using spec_push_le hf (rational_top X)

lemma rank_red_le (hf : f.Valid d.zone) :
    size (imageSubobject (f.red d)) ≤ f.rank * d.cost := by
  refine (size_mono (image_red_le_spec hf)).trans ?_
  rw [d.size_spec ((rational_top _).push_r f),size_push_top]

omit [Bundle Y] in
lemma valid_of_mono_red (h : Mono (f.red d)) :
    f.Valid d.zone := by
  by_contra hn
  have : f.red d = 0 := _root_.dite_eq_right (mt f.valid_zone_iff.mpr hn)
  have hz : IsZero (d.red X) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (f.red d), this]
    simp
  exact hn ((valid_zone_iff_epi _).mpr ⟨fun _ _ _ => hz.eq_of_src ..⟩)

lemma mono_of_mono_red (hd : 0 < d.cost) (h : Mono (f.red d)) : Mono f.gen := by
  have k := rank_red_le (valid_of_mono_red h)
  rw [size_eq_subdeg, imageSubobject_mono, subdeg_mk, d.deg_red] at k
  rw [← rk_eq_len_source_iff]
  exact le_antisymm f.rank_le_source (le_of_mul_le_mul_right k hd)

lemma epi_of_epi_red (hd : 0 < d.cost) (hf : f.Valid d.zone) (h : Epi (f.red d)) :
    Epi f.gen := by
  have k := rank_red_le hf
  rw [image_eq_top_iff.mpr h, Depth.size_top_red] at k
  rw [← rk_eq_len_target_iff]
  exact le_antisymm f.rank_le_target (le_of_mul_le_mul_right k hd)

lemma iso_of_iso_red (hd : 0 < d.cost) (h : IsIso (f.red d)) : IsIso f.gen := by
  have hf : f.Valid d.zone := valid_of_mono_red inferInstance
  have := epi_of_epi_red hd hf inferInstance
  have : Mono f.gen := mono_of_mono_red hd inferInstance
  exact isIso_of_mono_of_epi _

end RHom

namespace RIso
variable [Bundle X] [Bundle Y] {d : Depth A}

lemma valid_zone_iff (e : RIso X Y) :
    e.Valid d.zone ↔ IsIso (e.hom.red d) := by
  constructor
  · intro h
    exact (e.red d h).isIso_hom
  · intro _
    have hf : e.hom.Valid d.zone := RHom.valid_of_mono_red inferInstance
    refine ⟨hf, (d.zone_index_eq_zero e.inv.lift_dom).mpr ?_⟩
    rw [← e.image_forth, ← RHom.image_red hf, image_eq_top_iff]
    infer_instance

lemma spec_push {e : RIso X Y} (h : e.Valid d.zone) {S : Cut X} (hs : Rational S) :
    (d.spec S).push (e.hom.red d) = d.spec (e.push S) := by
  have := (valid_zone_iff e).mp h
  refine eq_of_le_of_size_eq (RHom.spec_push_le h.hom hs) ?_
  rw [size_eq_subdeg, subdeg_push_mono, ← size_eq_subdeg, Depth.size_spec _ hs,
    Depth.size_spec _ (hs.push_r _), e.size_push]

end RIso

namespace RHom
variable [Bundle X] [Bundle Y] {d : Depth A}

lemma iso_red_iff (hd : 0 < d.cost) (f : RHom X Y) :
    IsIso (f.red d) ↔ ∃ e : RIso X Y, e.hom = f ∧ e.Valid d.zone := by
  constructor
  · intro h
    have := iso_of_iso_red hd h
    exact ⟨f.asRIso, rfl, (RIso.valid_zone_iff _).mpr h⟩
  · rintro ⟨e,rfl,h⟩
    exact (RIso.valid_zone_iff e).mp h

/-- Loss of rank on reduction is bounded independently of depth. -/
lemma exists_rank_loss (f : RHom X Y) :
    ∃ b : ℝ, ∀ d : Depth A, f.Valid d.zone →
      f.rank * d.cost ≤ size (imageSubobject (f.red d)) + b := by
  let S := imageSubobject f.forth
  let T := sat (liftCut S)
  have le : S ≤ T := le_sat_liftCut _
  have eq : liftCut T = liftCut S := (rational_liftCut _).liftCut_sat
  have mass : mass (T : A.C) = f.rank := by
    rw [← size_liftCut, eq, size_liftCut]
    exact f.mass_image_forth
  refine ⟨subdeg T - subdeg S, ?_⟩
  intro d hf
  have cmp := subdeg_le (inf_le_inf le (le_refl (d.down Y))) (by simp [liftCut_inf,eq])
  rw [image_red hf, ← mass, ← d.size_push_π_sat (show Saturated T from saturated_sat _),
    d.size_push_π, d.size_push_π]
  linarith only [cmp]

lemma rank_le_of_red {v : Shift A} {f : RHom X Y} (hf : f.Valid v.zone)
    {r : ℝ} (h : ∀ t > 0, size (imageSubobject (f.red (v t))) ≤ r * (v t).cost) :
    f.rank ≤ r := by
  by_contra! lt
  obtain ⟨b, hb⟩ := f.exists_rank_loss
  obtain ⟨t, ht, k⟩ : ∃ t : ℝ, 0 < t ∧ b < t * ((f.rank - r) * v.weight) := by
    let a := (f.rank - r) * v.weight
    have ha : 0 < a := mul_pos (sub_pos.mpr lt) v.weight_pos
    obtain ⟨t,ht⟩ := exists_gt (max 0 (b/a))
    exact ⟨t, (le_max_left ..).trans_lt ht,
      (div_lt_iff₀ ha).mp ((le_max_right ..).trans_lt ht)⟩
  have i := (hb (v t) (hf.zone t)).trans (add_le_add (h t ht) le_rfl)
  rw [v.cost_apply ht.le] at i
  linarith only [i,k]

lemma shift_iso_red_iff {v : Shift A} {t : ℝ} (ht : 0 < t) (f : RHom X Y) :
    IsIso (f.red (v t)) ↔ ∃ e : RIso X Y, e.hom = f ∧ e.Valid v.zone := by
  rw [iso_red_iff, v.zone_eq ht]
  rw [v.cost_apply ht.le]
  exact mul_pos v.weight_pos ht

end RHom
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer

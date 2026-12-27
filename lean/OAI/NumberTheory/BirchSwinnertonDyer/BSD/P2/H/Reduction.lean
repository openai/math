module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Specialization and feed action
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

namespace Depth
variable (d : Depth A)

lemma zone_fee_eq_zero (X : A.C) [Torsion X] :
    d.zone.fee X = 0 ↔ d.down X = ⊤ := by
  constructor
  · intro h
    have le := d.bandFee_le_zone X
    rw [h, bandFee_eq, sub_nonpos] at le
    exact eq_of_subdeg_le le_top (by simp) (by simpa)
  · intro h
    refine le_antisymm ?_ (d.zone.nonneg _)
    apply le_of_tendsto' (d.tends_zone X)
    intro n
    have e : (n • d).down X = ⊤ := by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul, add_down, ih, onSub_top, h]
    rw [bandFee_eq, e, subdeg_top, sub_self]

lemma zone_index_eq_zero {S : Subobject X} (h : liftCut S = ⊤) :
    d.zone.index S = 0 ↔ S.push (d.π X) = ⊤ := by
  have := (liftCut_eq_top _).mp h
  rw [Meter.index, zone_fee_eq_zero,
    ← (pull_injective S.proj).eq_iff, ← (pull_injective (d.π X)).eq_iff,
    pull_push, ← d.push_down_of_epi S.proj, pull_push, kernel_π, kernel_proj,
    pull_top, pull_top, sup_comm]

lemma zone_index_image (p : X ⟶ Y) [Epi (A.η.map p)] :
    d.zone.index (imageSubobject p) = 0 ↔ Epi (d.redMap p) := by
  have h : liftCut (imageSubobject p) = ⊤ := by
    rw [liftCut_image, image_eq_top_iff]
    infer_instance
  rw [zone_index_eq_zero d h, ← redMap_image, image_eq_top_iff]

lemma zone_index_arrow {S : Subobject X} (h : liftCut S = ⊤) :
    d.zone.index S = 0 ↔ Epi (d.redMap S.arrow) := by
  rw [zone_index_eq_zero d h, ← image_eq_top_iff, redMap_image, image_arrow]

lemma zone_index_isogeny [Bundle X] [Bundle Y] (p : X ⟶ Y) [IsIso (A.η.map p)] :
    d.zone.index (imageSubobject p) = 0 ↔ IsIso (d.redMap p) := by
  rw [zone_index_image]
  constructor
  · intro _
    have h : mass X = mass Y := len_iso (asIso (A.η.map p))
    exact isIso_of_epi_of_deg_le _ ((Torsion.mass_zero inferInstance).trans
      (Torsion.mass_zero inferInstance).symm) (by simp [deg_red,h])
  · intro _; infer_instance

lemma zone_valid_mkIso [Bundle X] [Bundle Y] (p : X ⟶ Y) [IsIso (A.η.map p)] :
    (RIso.mkIso p).Valid d.zone ↔ IsIso (d.redMap p) := by
  rw [RIso.valid_mkIso_iff, zone_index_isogeny]

end Depth

namespace RHom

variable {d : Depth A}

lemma valid_zone_iff_epi (f : RHom X Y) :
    f.Valid d.zone ↔ Epi (d.redMap f.dom.arrow) :=
  d.zone_index_arrow f.lift_dom

/-- Pole-free iff denominator reduces to an iso. -/
lemma valid_zone_iff [Bundle X] (f : RHom X Y) :
    f.Valid d.zone ↔ IsIso (d.redMap f.dom.arrow) := by
  rw [← d.zone_index_isogeny, image_arrow]; rfl

lemma Valid.of_span {f : RHom X Y} {p : W ⟶ X} {q : W ⟶ Y} [Epi (d.redMap p)]
    (h : RHom.map q = RHom.map p ≫ᵣ f) :
    f.Valid d.zone := by
  rw [valid_zone_iff_epi, ← image_eq_top_iff, Depth.redMap_image, image_arrow]
  refine top_le_iff.mp ?_
  have e : imageSubobject (d.redMap p) = ⊤ := image_eq_top_iff.mpr inferInstance
  rw [Depth.redMap_image] at e
  exact e.ge.trans (push_mono _ (f.image_le_dom h))

variable [Bundle X]

lemma Valid.isIso {f : RHom X Y} (hf : f.Valid d.zone) :
    IsIso (d.redMap f.dom.arrow) := f.valid_zone_iff.mp hf

@[reassoc] lemma red_dom {f : RHom X Y} (hf : f.Valid d.zone) :
    d.redMap f.dom.arrow ≫ f.red d = d.redMap f.forth := by
  have := hf.isIso
  rw [red, _root_.dite_eq_left this, IsIso.hom_inv_id_assoc]

variable [Bundle Y]

/-- Characterizing identity of specialization. -/
@[reassoc] lemma red_span {f : RHom X Y} (hf : f.Valid d.zone)
    {p : W ⟶ X} {q : W ⟶ Y} (h : map q = map p ≫ᵣ f) :
    d.redMap p ≫ f.red d = d.redMap q := by
  let a := f.dom.factorThru p (image_le_iff.mp (f.image_le_dom h))
  have hp : a ≫ f.dom.arrow = p := factorThru_arrow ..
  have hq : a ≫ f.forth = q := by
    apply map_injective
    rw [map_comp, map_forth, ← assoc, ← map_comp, hp, h]
  rw [← hp, Depth.redMap_comp, Category.assoc, red_dom hf, ← Depth.redMap_comp, hq]

@[simp] lemma red_map (d : Depth A) (p : X ⟶ Y) :
    (map p).red d = d.redMap p := by
  simpa using red_span (d := d) (.map _ p) (map_comp (𝟙 X) p)

@[simp] lemma red_zero (d : Depth A) : (0 : RHom X Y).red d = 0 := by
  rw [← map_zero, red_map, Depth.redMap_zero]

@[simp] lemma red_one (d : Depth A) : (1 : RHom X X).red d = 𝟙 _ := by
  rw [← map_id, red_map, Depth.redMap_id]

omit [Bundle X] [Bundle Y] in
private lemma epi_meet {f : RHom X Y} {g : RHom X Z}
    (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    Epi (d.redMap (f.dom ⊓ g.dom).arrow) :=
  (d.zone_index_arrow (by simp [liftCut_inf])).mp
    (le_antisymm ((d.zone.index_inf_le f.lift_dom g.lift_dom).trans
      (add_nonpos hf.pole_eq.le hg.pole_eq.le)) (Meter.index_nonneg ..))

lemma red_add {f g : RHom X Y} (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f+g).red d = f.red d + g.red d := by
  have := epi_meet hf hg
  obtain ⟨p,hp⟩ := (f.le_dom_iff (f.dom ⊓ g.dom)).mp inf_le_left
  obtain ⟨q,hq⟩ := (g.le_dom_iff (f.dom ⊓ g.dom)).mp inf_le_right
  rw [← cancel_epi (d.redMap (f.dom ⊓ g.dom).arrow), Preadditive.comp_add,
    red_span hf hp, red_span hg hq, ← Depth.redMap_add]
  exact red_span (hf.add hg) (by rw [map_add,hp,hq,comp_add])

lemma red_neg {f : RHom X Y} (hf : f.Valid d.zone) :
    (-f).red d = -f.red d := by
  apply eq_neg_of_add_eq_zero_left
  rw [← red_add hf.neg hf, neg_add_cancel, red_zero]

lemma red_sub {f g : RHom X Y} (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f-g).red d = f.red d - g.red d := by
  rw [sub_eq_add_neg, sub_eq_add_neg, red_add hf hg.neg, red_neg hg]

lemma red_sum {ι : Type*} {s : Finset ι} {f : ι → RHom X Y}
    (h : ∀ i ∈ s, (f i).Valid d.zone) :
    (∑ i ∈ s, f i).red d = ∑ i ∈ s, (f i).red d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi, red_add h.1 (.sum h.2), ih h.2]

lemma red_comp [Bundle Z] {f : RHom X Y} {g : RHom Y Z}
    (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f ≫ᵣ g).red d = f.red d ≫ g.red d := by
  have := epi_meet hf (hf.comp hg)
  obtain ⟨p,hp⟩ := (f.le_dom_iff (f.dom ⊓ (f ≫ᵣ g).dom)).mp inf_le_left
  obtain ⟨q,hq⟩ := ((f ≫ᵣ g).le_dom_iff (f.dom ⊓ (f ≫ᵣ g).dom)).mp inf_le_right
  rw [← cancel_epi (d.redMap (f.dom ⊓ (f ≫ᵣ g).dom).arrow),
    red_span (hf.comp hg) hq, red_span_assoc hf hp]
  exact (red_span hg (by rw [hq,hp,assoc])).symm

lemma red_mul {f g : RHom X X} (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f*g).red d = g.red d ≫ f.red d :=
  red_comp hg hf

omit [Bundle Y] in
@[reassoc] lemma proj_red {e : Depth A} (h : d ≤ e)
    {f : RHom X Y} (hf : f.Valid e.zone) :
    Depth.proj h X ≫ f.red d = f.red e ≫ Depth.proj h Y := by
  have := hf.isIso
  rw [← cancel_epi (e.redMap f.dom.arrow), Depth.proj_naturality_assoc,
    red_dom (hf.mono (Depth.zone_mono h)), red_dom_assoc hf, Depth.proj_naturality]

end RHom

namespace RIso

variable [Bundle X] [Bundle Y] [Bundle Z] {d : Depth A}

/-- Specialization of a valid rational isomorphism. -/
def red (e : RIso X Y) (d : Depth A) (h : e.Valid d.zone) :
    d.red X ≅ d.red Y where
  hom := e.hom.red d
  inv := e.inv.red d
  hom_inv_id := by rw [← RHom.red_comp h.hom h.inv, e.hom_inv, RHom.red_one]
  inv_hom_id := by rw [← RHom.red_comp h.inv h.hom, e.inv_hom, RHom.red_one]

variable {e : RIso X Y}

@[simp] lemma red_hom (h : e.Valid d.zone) :
    (e.red d h).hom = e.hom.red d := rfl

@[simp] lemma red_inv (h : e.Valid d.zone) :
    (e.red d h).inv = e.inv.red d := rfl

lemma red_symm (h : e.Valid d.zone) :
    e.symm.red d h.symm = (e.red d h).symm := rfl

lemma red_trans {g : RIso Y Z} (he : e.Valid d.zone) (hg : g.Valid d.zone) :
    (e.trans g).red d (he.trans hg) = e.red d he ≪≫ g.red d hg :=
  Iso.ext (RHom.red_comp he.hom hg.hom)

lemma red_conj {f : RHom X X} (he : e.Valid d.zone) (hf : f.Valid d.zone) :
    (e.conj f).red d = e.inv.red d ≫ f.red d ≫ e.hom.red d := by
  rw [conj_apply, RHom.red_comp he.inv (hf.comp he.hom), RHom.red_comp hf he.hom]

end RIso

namespace RHom
variable {d : Depth A}

@[simp] lemma coeHom_redEnd (f : RHom X X) (d : Depth A) :
    (f.redEnd d).coeHom = f.red d := rfl

variable [Bundle X]

@[simp] lemma redEnd_zero : (0 : RHom X X).redEnd d = 0 :=
  End.coeHom_injective (red_zero ..)

@[simp] lemma redEnd_one : (1 : RHom X X).redEnd d = 1 :=
  End.coeHom_injective (red_one ..)

variable {f g : RHom X X}

lemma redEnd_mul (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f*g).redEnd d = f.redEnd d * g.redEnd d :=
  End.coeHom_injective (red_mul hf hg)

lemma redEnd_add (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f+g).redEnd d = f.redEnd d + g.redEnd d :=
  End.coeHom_injective (red_add hf hg)

lemma redEnd_neg (hf : f.Valid d.zone) : (-f).redEnd d = -f.redEnd d :=
  End.coeHom_injective (red_neg hf)

lemma redEnd_sub (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f-g).redEnd d = f.redEnd d - g.redEnd d :=
  End.coeHom_injective (red_sub hf hg)

lemma redEnd_sum {ι : Type*} {s : Finset ι} {f : ι → RHom X X}
    (h : ∀ i ∈ s, (f i).Valid d.zone) :
    (∑ i ∈ s, f i).redEnd d = ∑ i ∈ s, (f i).redEnd d := by
  apply End.coeHom_injective
  simp [red_sum h]

/-- Specialization as ring map on the pole-free ring. -/
def redRing (X : A.C) [Bundle X] (d : Depth A) :
    regular d.zone X →+* End (d.red X) where
  toFun a := a.1.redEnd d
  map_one' := redEnd_one
  map_mul' a b := redEnd_mul a.2 b.2
  map_zero' := redEnd_zero
  map_add' a b := redEnd_add a.2 b.2

/-- Specialization of a representation. -/
def redRep {R : Type*} [Semiring R] (r : R →+* RHom X X)
    (d : Depth A) (h : ∀ a, (r a).Valid d.zone) :
    R →+* End (d.red X) :=
  (redRing X d).comp (r.codRestrict _ h)

@[simp] lemma redRing_apply (a : regular d.zone X) :
    redRing X d a = a.1.redEnd d := rfl

@[simp] lemma redRep_apply {R : Type*} [Semiring R] (r : R →+* RHom X X)
    (h : ∀ a, (r a).Valid d.zone) (a : R) :
    redRep r d h a = (r a).redEnd d := rfl

end RHom

namespace Depth

variable {d : Depth A} {C : A.C}

lemma Kills.isIso_tensor_of_red (hk : d.Kills C) (p : X ⟶ Y)
    [IsIso (d.redMap p)] : IsIso (C ◁ p) := by
  have := hk.isIso_whiskerLeft_π X
  have := hk.isIso_whiskerLeft_π Y
  have : IsIso ((C ◁ p) ≫ C ◁ d.π Y) := by
    rw [← whiskerLeft_comp, ← π_redMap, whiskerLeft_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (C ◁ d.π Y)

end Depth

namespace RHom

variable [Bundle X] {d : Depth A} {C C' : A.C}

lemma Valid.isIso_tensor {f : RHom X Y} (hf : f.Valid d.zone) (hk : d.Kills C) :
    IsIso (C ◁ f.dom.arrow) := by
  have := hf.isIso
  exact hk.isIso_tensor_of_red _

@[reassoc] lemma feed_dom (hk : d.Kills C) {f : RHom X Y} (hf : f.Valid d.zone) :
    C ◁ f.dom.arrow ≫ f.feed C = C ◁ f.forth := by
  have := hf.isIso_tensor hk
  rw [feed, _root_.dite_eq_left this, IsIso.hom_inv_id_assoc]

/-- Formula for feed in terms of reduction. -/
@[reassoc] lemma feed_π (hk : d.Kills C) {f : RHom X Y} (hf : f.Valid d.zone) :
    f.feed C ≫ C ◁ d.π Y = C ◁ d.π X ≫ C ◁ f.red d := by
  have := hf.isIso_tensor hk
  rw [← cancel_epi (C ◁ f.dom.arrow), feed_dom_assoc hk hf,
    ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp,
    ← Depth.π_redMap, ← Depth.π_redMap_assoc, red_dom hf]

omit [Bundle X] in
lemma feed_dom' (f : RHom X Y) (C : A.C) [h : IsIso (C ◁ f.dom.arrow)] :
    C ◁ f.dom.arrow ≫ f.feed C = C ◁ f.forth := by
  rw [feed, _root_.dite_eq_left h, IsIso.hom_inv_id_assoc]

omit [Bundle X] in
lemma feed_natural' (f : RHom X Y) (p : C ⟶ C')
    [IsIso (C ◁ f.dom.arrow)] [IsIso (C' ◁ f.dom.arrow)] :
    f.feed C ≫ p ▷ Y = p ▷ X ≫ f.feed C' := by
  rw [← cancel_epi (C ◁ f.dom.arrow), whisker_exchange_assoc,
    feed_dom', ← Category.assoc, feed_dom', whisker_exchange]

@[reassoc] lemma feed_natural (hk : d.Kills C) (hk' : d.Kills C') {f : RHom X Y}
    (hf : f.Valid d.zone) (p : C ⟶ C') :
    f.feed C ≫ p ▷ Y = p ▷ X ≫ f.feed C' := by
  have := hf.isIso_tensor hk
  have := hf.isIso_tensor hk'
  exact feed_natural' f p

variable [Bundle Y]

@[reassoc] lemma feed_span (hk : d.Kills C) {f : RHom X Y} (hf : f.Valid d.zone)
    {p : W ⟶ X} {q : W ⟶ Y} (h : map q = map p ≫ᵣ f) :
    C ◁ p ≫ f.feed C = C ◁ q := by
  have := hk.isIso_whiskerLeft_π Y
  rw [← cancel_mono (C ◁ d.π Y), Category.assoc, feed_π hk hf,
    ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp,
    ← Depth.π_redMap_assoc, red_span hf h, Depth.π_redMap]

omit [Bundle X] in
@[simp] lemma feed_map (p : X ⟶ Y) (C : A.C) :
    (map p).feed C = C ◁ p := by
  have : IsIso (map p).dom.arrow := by rw [dom_map]; infer_instance
  have e : (map p).forth = (map p).dom.arrow ≫ p := by
    apply map_injective
    rw [map_comp, map_forth]
  rw [← cancel_epi (C ◁ (map p).dom.arrow), feed_dom', e, whiskerLeft_comp]

omit [Bundle X] in
@[simp] lemma feed_zero (C : A.C) : (0 : RHom X Y).feed C = 0 := by
  rw [← map_zero, feed_map]; simp

@[simp] lemma feed_one (C : A.C) : (1 : RHom X X).feed C = 𝟙 _ := by
  rw [← map_id, feed_map, whiskerLeft_id]

lemma feed_add (hk : d.Kills C) {f g : RHom X Y} (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f+g).feed C = f.feed C + g.feed C := by
  have := hk.isIso_whiskerLeft_π Y
  rw [← cancel_mono (C ◁ d.π Y), feed_π hk (hf.add hg), Preadditive.add_comp,
    feed_π hk hf, feed_π hk hg, red_add hf hg, ← Preadditive.comp_add]
  simp

lemma feed_neg (hk : d.Kills C) {f : RHom X Y} (hf : f.Valid d.zone) :
    (-f).feed C = -f.feed C := by
  apply eq_neg_of_add_eq_zero_left
  rw [← feed_add hk hf.neg hf, neg_add_cancel, feed_zero]

lemma feed_sub (hk : d.Kills C) {f g : RHom X Y} (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f-g).feed C = f.feed C - g.feed C := by
  rw [sub_eq_add_neg, sub_eq_add_neg, feed_add hk hf hg.neg, feed_neg hk hg]

lemma feed_sum (hk : d.Kills C) {ι : Type*} {s : Finset ι} {f : ι → RHom X Y}
    (h : ∀ i ∈ s, (f i).Valid d.zone) :
    (∑ i ∈ s, f i).feed C = ∑ i ∈ s, (f i).feed C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi, feed_add hk h.1 (.sum h.2), ih h.2]

lemma feed_comp [Bundle Z] (hk : d.Kills C) {f : RHom X Y} {g : RHom Y Z}
    (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f ≫ᵣ g).feed C = f.feed C ≫ g.feed C := by
  have := hk.isIso_whiskerLeft_π Z
  rw [← cancel_mono (C ◁ d.π Z), feed_π hk (hf.comp hg), Category.assoc,
    feed_π hk hg, feed_π_assoc hk hf, red_comp hf hg, whiskerLeft_comp]

lemma feed_mul (hk : d.Kills C) {f g : RHom X X} (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f*g).feed C = g.feed C ≫ f.feed C :=
  feed_comp hk hg hf

def feedEnd (f : RHom X X) (C : A.C) : End (C⊗X) := End.coeEnd (f.feed C)

omit [Bundle X] in
@[simp] lemma coeHom_feedEnd (f : RHom X X) (C : A.C) :
    (f.feedEnd C).coeHom = f.feed C := rfl

@[simp] lemma feedEnd_zero : (0 : RHom X X).feedEnd C = 0 :=
  End.coeHom_injective (feed_zero ..)

@[simp] lemma feedEnd_one : (1 : RHom X X).feedEnd C = 1 :=
  End.coeHom_injective (feed_one ..)

variable (hk : d.Kills C) {f g : RHom X X}
include hk

lemma feedEnd_mul (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f*g).feedEnd C = f.feedEnd C * g.feedEnd C :=
  End.coeHom_injective (feed_mul hk hf hg)

lemma feedEnd_add (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f+g).feedEnd C = f.feedEnd C + g.feedEnd C :=
  End.coeHom_injective (feed_add hk hf hg)

lemma feedEnd_neg (hf : f.Valid d.zone) : (-f).feedEnd C = -f.feedEnd C :=
  End.coeHom_injective (feed_neg hk hf)

lemma feedEnd_sub (hf : f.Valid d.zone) (hg : g.Valid d.zone) :
    (f-g).feedEnd C = f.feedEnd C - g.feedEnd C :=
  End.coeHom_injective (feed_sub hk hf hg)

lemma feedEnd_sum {ι : Type*} {s : Finset ι} {f : ι → RHom X X}
    (h : ∀ i ∈ s, (f i).Valid d.zone) :
    (∑ i ∈ s, f i).feedEnd C = ∑ i ∈ s, (f i).feedEnd C := by
  apply End.coeHom_injective
  simp [feed_sum hk h]

def feedRing (X : A.C) [Bundle X] (hk : d.Kills C) :
    regular d.zone X →+* End (C⊗X) where
  toFun a := a.1.feedEnd C
  map_one' := feedEnd_one
  map_mul' a b := feedEnd_mul hk a.2 b.2
  map_zero' := feedEnd_zero
  map_add' a b := feedEnd_add hk a.2 b.2

def feedRep {R : Type*} [Semiring R] (r : R →+* RHom X X)
    (hk : d.Kills C) (h : ∀ a, (r a).Valid d.zone) :
    R →+* End (C⊗X) :=
  (feedRing X hk).comp (r.codRestrict _ h)

@[simp] lemma feedRing_apply (a : regular d.zone X) :
    feedRing X hk a = a.1.feedEnd C := rfl

@[simp] lemma feedRep_apply {R : Type*} [Semiring R] (r : R →+* RHom X X)
    (h : ∀ a, (r a).Valid d.zone) (a : R) :
    feedRep r hk h a = (r a).feedEnd C := rfl

end RHom

namespace RIso

variable [Bundle X] [Bundle Y] [Bundle Z] {d : Depth A}

/-- Feed action of a valid rational isomorphism. -/
def feed (e : RIso X Y) (C : A.C) (d : Depth A) (hk : d.Kills C) (h : e.Valid d.zone) :
    C⊗X ≅ C⊗Y where
  hom := e.hom.feed C
  inv := e.inv.feed C
  hom_inv_id := by rw [← RHom.feed_comp hk h.hom h.inv, e.hom_inv, RHom.feed_one]
  inv_hom_id := by rw [← RHom.feed_comp hk h.inv h.hom, e.inv_hom, RHom.feed_one]

variable {C : A.C} (hk : d.Kills C) {e : RIso X Y}

@[simp] lemma feed_hom (h : e.Valid d.zone) :
    (e.feed C d hk h).hom = e.hom.feed C := rfl

@[simp] lemma feed_inv (h : e.Valid d.zone) :
    (e.feed C d hk h).inv = e.inv.feed C := rfl

lemma feed_symm (h : e.Valid d.zone) :
    e.symm.feed C d hk h.symm = (e.feed C d hk h).symm := rfl

lemma feed_trans {g : RIso Y Z} (he : e.Valid d.zone) (hg : g.Valid d.zone) :
    (e.trans g).feed C d hk (he.trans hg) = e.feed C d hk he ≪≫ g.feed C d hk hg :=
  Iso.ext (RHom.feed_comp hk he.hom hg.hom)

include hk in
lemma feed_conj {f : RHom X X} (he : e.Valid d.zone) (hf : f.Valid d.zone) :
    (e.conj f).feed C = e.inv.feed C ≫ f.feed C ≫ e.hom.feed C := by
  rw [conj_apply, RHom.feed_comp hk he.inv (hf.comp he.hom), RHom.feed_comp hk hf he.hom]

end RIso
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer

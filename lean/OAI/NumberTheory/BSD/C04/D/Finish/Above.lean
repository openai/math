module

public import OAI.NumberTheory.BSD.C04.D.Finish.Realization
import OAI.NumberTheory.BSD.C03.Strict

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual Function
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

namespace AC.Place

variable {A : AC} [A.Tensor] (v : A.Place) (d : ℝ) {B D : A.Bundle}

lemma dualOverlap_dcomap (f : B ⟶ᵦ D) (hi : Injective f.obj) (hs : f.IsStrict)
    (x y : B.DCut) :
    v.dualOverlap d D (f.fiber.dcomap x) (f.fiber.dcomap y) =
    v.dualOverlap d B x y + max d 0 * (D.rank - B.rank) := by
  have hr : Injective ((v.redL d).map f.obj) := v.red_injective_of_strict d hs hi
  have hg : Injective f.fiber := f.injective_iff.mpr hi
  have e (z : B.Cut) :
      ((v.redL d).map f.obj).map (v.specL d B z) = v.specL d D (f.fiber.map z) := by
    refine eq_of_len_eq (v.map_specL_le d f le_rfl) ?_
    rw [Hom.len_map_of_injective hr, len_specL, len_specL,
        Hom.len_map_of_injective hg]
  rw [dualOverlap_eq_len, dualOverlap_eq_len, DCut.len_def, DCut.len_def]
  simp only [ofDual_inf, ofDual_dspec, Hom.ofDual_dcomap,
    ← e, ← Hom.map_sup, Hom.len_map_of_injective hr, BarePlace.vol_RL]
  ring

lemma dualOverlap_dmap (f : B ⟶ᵦ D) (hs : Surjective f.obj)
    (x y : D.DCut) :
    v.dualOverlap d B (f.fiber.dmap x) (f.fiber.dmap y) =
    v.dualOverlap d D x y := by
  have hr : Surjective ((v.redL d).map f.obj) := (v.red d).map_surjective hs
  have hi := Hom.injective_dapply.mpr hr
  have hg := Hom.injective_dapply.mpr (f.surjective_fiber hs)
  have e (z : D.DCut) :
      ((v.redL d).map f.obj).dmap (v.dspec d D z) = v.dspec d B (f.fiber.dmap z) := by
    refine eq_of_len_eq (v.dmap_dspec_le d f le_rfl) ?_
    rw [Hom.len_dmap_of_injective hi, len_dspec, len_dspec,
        Hom.len_dmap_of_injective hg]
  rw [dualOverlap_eq_len, dualOverlap_eq_len, ← e, ← e,
      ← Hom.dmap_inf_dcomap, Hom.dcomap_dmap_of_injective hi,
      Hom.len_dmap_of_injective hi]

lemma dualOverlap_incl {z x y : B.DCut} (hz : B.DGood z) (hx : z ≤ x) (hy : z ≤ y) :
    let Z := ofDual z
    v.dualOverlap d (B.sub Z hz.good) (Z.incl.dmap x) (Z.incl.dmap y) =
      v.dualOverlap d B x y - max d 0 * len z := by
  intro Z
  have hr : B.rank - (B.sub Z hz.good).rank = len z := by
    rw [B.rank_sub, DCut.len_def]
    rfl
  have h := v.dualOverlap_dcomap d (B.incl Z hz.good)
    (B.sat Z).incl_injective (B.isStrict_incl hz.good)
    (Z.incl.dmap x) (Z.incl.dmap y)
  rw [eq_sub_iff_add_eq, ← hr, ← h, B.incl_fiber,
       Hom.dcomap_dmap, Hom.dcomap_dmap, Cut.dker_incl,
       show toDual Z = z from rfl, sup_eq_right.mpr hx, sup_eq_right.mpr hy]

lemma dualOverlap_proj {z x y : B.DCut} (hz : B.DGood z) (hx : x ≤ z) (hy : y ≤ z) :
    let Z := ofDual z
    v.dualOverlap d (B.quot Z hz.good) (Z.proj.dcomap x) (Z.proj.dcomap y) =
      v.dualOverlap d B x y := by
  intro Z
  rw [← v.dualOverlap_dmap d (B.proj Z hz.good) (B.sat Z).proj_surjective,
      B.proj_fiber, Hom.dmap_dcomap, Hom.dmap_dcomap, Cut.drange_proj,
      show toDual Z = z from rfl, inf_eq_right.mpr hx, inf_eq_right.mpr hy]

end AC.Place

namespace AC.Bundle

variable {A : AC} {B : A.Bundle}

lemma on_clear {z : B.DCut} (hz : B.DClear z) :
    let Z := ofDual z
    let D := B.sub Z hz.dgood.good
    D.Neutral ∧ ∀ x ≥ z, D.cost (Z.incl.dmap x) = B.cost x := by
  intro Z D
  have hm : D.mass = 0 :=
    (B.mass_sub Z _).trans ((B.deg_eq_zero).mp hz.clear.2).2
  refine ⟨⟨by rw [hm, zero_mul], fun U => ?_⟩, fun x hx => ?_⟩
  · rw [← B.deg_incl_map]
    simpa only [zero_mul] using hz.neutral.2 _
  · have hg : B.DGood x ↔ D.DGood (Z.incl.dmap x) := by
      rw [DGood, DGood, Hom.ofDual_dmap, B.good_incl_comap,
        inf_eq_right.mpr (show ofDual x ≤ Z from hx)]
    by_cases hxg : B.DGood x
    · rw [(hg.mp hxg).cost_eq, hxg.cost_eq, fee, fee,
        Hom.ofDual_dmap, B.price_incl_comap, hm,
        inf_eq_right.mpr (show ofDual x ≤ Z from hx), hz.neutral.1, zero_mul]
    · rw [(D.cost_eq_top _).mpr (mt hg.mpr hxg), (B.cost_eq_top _).mpr hxg]

end AC.Bundle

namespace C04.RawRealization

variable {A : AC} [A.Tensor] {V : Sector → A.Place}
  {a : Ambient Sector} (R : RawRealization A V a)

/-- Above a height-zero cut, use the corresponding (neutral)
subbundle. -/
def above (x : a.L) (hx : a.ht x = 0) :
    RawRealization A V (a.above x hx) where
  B := R.B.sub (ofDual (R.send x)) (R.dclear_send hx).dgood.good
  neutral := (AC.Bundle.on_clear (R.dclear_send hx)).1
  send y := (ofDual (R.send x)).incl.dmap (R.send y)
  map_bot := by
    rw [Hom.dmap_eq_bot, Cut.dker_incl]
    exact le_rfl
  map_top := by
    change (ofDual (R.send x)).incl.dmap (R.send ⊤) = _
    rw [map_top, Hom.dmap_top, Hom.drange_eq_top, Hom.surjective_dapply]
    exact Cut.incl_injective _
  map_inf y z := by
    rw [← Hom.dmap_inf_dcomap, Hom.dcomap_dmap, Cut.dker_incl,
        toDual_ofDual, sup_eq_right.mpr (R.mono z.prop), ← R.map_inf]
    rfl
  map_sup y z := by
    rw [← Hom.dmap_sup, ← R.map_sup]
    rfl
  cost_le y := ((AC.Bundle.on_clear (R.dclear_send hx)).2 _
    (R.mono y.prop)).trans_le (R.cost_le _)
  overlap_send s d y z := by
    rw [AC.Place.dualOverlap_incl _ _ (R.dclear_send hx).dgood (R.mono y.prop)
          (R.mono z.prop), Ambient.above_overlap, R.overlap_send, len_send]
  len_send y := by
    rw [len_Ici, ← len_send R, ← len_send R]
    rw [eq_sub_iff_add_eq, ← Hom.drank (ofDual (R.send x)).incl (R.send y),
        Cut.dker_incl, toDual_ofDual, inf_eq_right.mpr (R.mono y.prop)]

lemma above_send (x : a.L) (hx : a.ht x = 0) (y : Set.Ici x) :
    (R.above x hx).send y = (ofDual (R.send x)).incl.dmap (R.send y) :=
  rfl

lemma map_above_send (x : a.L) (hx : a.ht x = 0) (y : Set.Ici x) :
    (ofDual (R.send x)).incl.map (ofDual ((R.above x hx).send y)) = ofDual (R.send y) := by
  have e : (ofDual (R.send x)).incl.dcomap ((R.above x hx).send y) = R.send y := by
    rw [above_send, Hom.dcomap_dmap, Cut.dker_incl, toDual_ofDual,
        sup_eq_right.mpr (R.mono y.prop)]
  exact congrArg ofDual e

end C04.RawRealization
end OAI.NumberTheory.BSD

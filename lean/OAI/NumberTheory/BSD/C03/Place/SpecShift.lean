module
public import OAI.NumberTheory.BSD.C03.Place.Loss
public import OAI.NumberTheory.BSD.C03.Place.Prefix
import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-!
# Specialization under shift and subdivision

We deduce shift compatibility from suffix compatibility and the integral
arrow rule. This applies also to nondense extended specialization.

The trick is to characterize what the two versions of the prefix injection
do to specialization by local length.

* With `earlier` we can calculate using *only* a coherent system of cuts of
  the right lengths at all durations; the map reduces to the natural
  incoming transition.
* With `initial` we use also compatibility with the transition as an arrow.
* Since the images agree, we recover shift compatibility.
-/

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC
variable {A : AC}
namespace BarePlace

/-- A family of local cuts, consistent with suffix projection, of fixed rate. -/
structure Consistent (v : A.BarePlace) (B : A.Bundle) (c : ℝ)
    (U : (s : ℝ) → (v.R s B).Cut) : Prop where
  shorter {s t} (h : s ≤ t) : (v.shorter h B.obj).map (U t) = U s
  dlen (s) : A.dlen (U s) = v.n * (max s 0) * c

namespace Consistent

variable {v : A.BarePlace} {B : A.Bundle} {s r t c : ℝ}
  {U : (s : ℝ) → (v.R s B).Cut}

theorem dlen_inf_ideal (h : v.Consistent B c U)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r) :
    A.dlen (U t ⊓ v.ideal s (v.R t B)) = A.dlen (U r) := by
  have hst : s ≤ t := e.symm ▸ le_add_of_nonneg_right hr
  have p := A.dlen_rank (v.shorter hst B.obj) (U t)
  rw [ker_shorter, h.shorter] at p
  rw [← add_right_inj (A.dlen (U s)), p, e, h.dlen, h.dlen, h.dlen,
    max_eq_left hs, max_eq_left hr, max_eq_left (add_nonneg hs hr), mul_add, add_mul]

theorem earlier (h : v.Consistent B c U)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r) :
    (v.earlier hs hr e B.obj).map ((v.SH (-s)).cut (U r)) =
      U t ⊓ v.ideal s (v.R t B) := by
  apply v.red_eq_of_dlen
  · refine le_inf ?_ (by rw [← v.range_earlier hs hr e]; exact Hom.map_le_range ..)
    rw [← h.shorter (show r ≤ t from e.symm ▸ le_add_of_nonneg_left hs),
      AddFun.cut_map, ← Hom.comp_map, earlier_shorter,
      AddFun.cut, ← Hom.range_comp, enter_natural,
      Hom.range_comp]
    exact (Hom.map_le_range ..).trans (U t).range_incl.le
  · rw [A.dlen_map_of_injective (v.earlier_injective hs hr e B.free),
      h.dlen_inf_ideal hs hr e, dlen_SH, v.len_red, mul_zero, add_zero]

theorem comap_earlier (h : v.Consistent B c U)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r) :
    (v.earlier hs hr e B.obj).comap (U t) = (v.SH (-s)).cut (U r) := by
  rw [← Hom.comap_map_of_injective (v.earlier_injective hs hr e B.free)
    ((v.SH (-s)).cut _), h.earlier hs hr e, ← v.range_earlier hs hr e, inf_comm,
    ← Hom.map_comap, Hom.comap_map_of_injective (v.earlier_injective hs hr e B.free)]

theorem shift_neg (h : v.Consistent B c U) (hs : 0 ≤ s)
    {W : (r : ℝ) → (v.R r (v.tw (-s) B)).Cut}
    (h' : v.Consistent (v.tw (-s) B) c W)
    (he : ∀ t, ((v.red t).map (v.enter (neg_nonpos.mpr hs) B.obj)).map (W t) ≤ U t)
    (r : ℝ) :
    W r = (v.shiftRedIso (-s) r B.obj).hom.map ((v.SH (-s)).cut (U r)) := by
  refine v.red_eq_of_dlen ?_ ?_
  · rcases le_total r 0 with hr|hr
    · intro x _
      rw [(v.subsingleton_red hr _).elim x 0]
      exact Cut.zero_mem _
    rw [← h.comap_earlier hs hr rfl, BarePlace.earlier, Hom.comp_comap,
      Hom.map_comap_of_surjective (v.shiftRedIso _ _ _).bijective.2, ← Hom.gc,
      ← h'.shorter (show r ≤ s + r from le_add_of_nonneg_left hs),
      ← Hom.comp_map]
    erw [initial_shorter]
    exact he _
  · rw [A.dlen_iso_map, dlen_SH, v.len_red, mul_zero, add_zero, h.dlen, h'.dlen]

end Consistent

variable (v : A.BarePlace)

/-! ## Undoing shifts -/

private theorem shift_proj (s r) (X) (U : X.Cut) :
    (v.shiftRedIso s r X).hom.map ((v.SH s).cut ((v.proj r X).map U)) =
      (v.proj r _).map ((v.SH s).cut U) := by
  rw [AddFun.cut_map, ← Hom.comp_map, shiftRedIso_comp_proj]

private theorem unshift (s) (X) (U : X.Cut) :
    ((v.shUndo s).app X).hom.map ((v.SH (-s)).cut ((v.SH s).cut U)) = U := by
  rw [← AddFun.comp_cut, AddFun.cut, ← Hom.range_comp, (v.shUndo s).naturality,
    Hom.range_comp, Iso.range_hom, Hom.map_top]
  exact U.range_incl

theorem unshift_red (s r) (X) (U : ((v.red r).obj X).Cut) :
    ((v.red r).map ((v.shUndo s).app X).hom).map
      ((v.shiftRedIso (-s) r _).hom.map ((v.SH (-s)).cut
        ((v.shiftRedIso s r X).hom.map ((v.SH s).cut U)))) = U := by
  rw [← Hom.map_comap_of_surjective (v.proj_surjective r X) U,
    shift_proj, shift_proj, ← Hom.comp_map, red_map_comp_proj, Hom.comp_map, unshift]
  rfl

@[expose] def twUndo (s) (B : A.Bundle) : v.tw (-s) (v.tw s B) ≅ᵦ B :=
  (v.twAdd (neg_add_cancel s).symm B).symm.trans (v.twZero B)

theorem twUndo_obj (s) (B : A.Bundle) :
    (v.twUndo s B).obj = (v.shUndo s).app B.obj := rfl

theorem twUndo_fiber (s) (B : A.Bundle) : (v.twUndo s B).fiber = .refl B.fiber := by
  rw [twUndo, Bundle.Iso.trans_fiber, Bundle.Iso.symm_fiber, twAdd_fiber, twZero_fiber]
  erw [Iso.symm_refl]
  rfl

theorem eq_shift_red (s r) (B : A.Bundle) (U : (v.R r B).Cut)
    (V : (v.R r (v.tw s B)).Cut)
    (h : ((v.red r).map (v.twUndo s B).obj.hom).map
      ((v.shiftRedIso (-s) r _).hom.map ((v.SH (-s)).cut V)) = U) :
    V = (v.shiftRedIso s r B.obj).hom.map ((v.SH s).cut U) := by
  apply (v.SH (-s)).injective_cut
  apply (Function.LeftInverse.injective
    (Hom.comap_map_of_injective (v.shiftRedIso (-s) r _).injective))
  apply (Function.LeftInverse.injective
    (Hom.comap_map_of_injective ((v.red r).mapIso (v.twUndo s B).obj).injective))
  exact h.trans (v.unshift_red s r B.obj U).symm

/-! ## Rational specialization -/

theorem sp_of_not_good (t) {B : A.Bundle} {X : B.Cut} (hx : ¬ B.Good X) :
    v.sp t B X = ⊥ := by
  rw [sp, B.sat_of_not_good hx, AddFun.cut_bot]

theorem consistent_sp (B : A.Bundle) {X : B.Cut} (hx : B.Good X) :
    v.Consistent B (len X) (fun t => v.sp t B X) :=
  ⟨fun h => v.shorter_sp h B X, fun t => v.dlen_sp t hx⟩

private theorem any_sp (B : A.Bundle) (X : B.Cut) :
    ∃ c, v.Consistent B c (fun t => v.sp t B X) := by
  by_cases hx : B.Good X
  · exact ⟨_, v.consistent_sp B hx⟩
  · exact ⟨0, fun h => v.shorter_sp h B X,
      fun t => by rw [v.sp_of_not_good t hx, A.dlen_bot, mul_zero]⟩

private theorem sp_neg {s} (hs : 0 ≤ s) (t) (B : A.Bundle) (X : B.Cut) :
    v.sp t (v.tw (-s) B) X =
      (v.shiftRedIso (-s) t B.obj).hom.map ((v.SH (-s)).cut (v.sp t B X)) := by
  by_cases hx : B.Good X
  · have h := (v.good_tw (-s) B X).mpr hx
    refine (v.consistent_sp B hx).shift_neg hs (v.consistent_sp _ h) (fun r => ?_) t
    exact v.map_sp_le r (v.enterHom _ B) h hx (Hom.id_map _).le
  · rw [v.sp_of_not_good t hx,
      v.sp_of_not_good t (mt (v.good_tw (-s) B X).mp hx), AddFun.cut_bot, Hom.map_bot]

theorem sp_tw (t s) (B : A.Bundle) (X : B.Cut) :
    v.sp t (v.tw s B) X =
      (v.shiftRedIso s t B.obj).hom.map ((v.SH s).cut (v.sp t B X)) := by
  rcases le_total s 0 with h|h
  · rw [← neg_neg s]
    exact v.sp_neg (neg_nonneg.mpr h) ..
  · apply v.eq_shift_red
    erw [← v.sp_neg h t (v.tw s B), ← v.sp_map_iso, v.twUndo_fiber, Iso.refl_hom, Hom.id_map]

section
variable {s r t : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r) (B : A.Bundle) (X : B.Cut)

theorem earlier_sp :
    (v.earlier hs hr e B.obj).map ((v.SH (-s)).cut (v.sp r B X)) =
      v.sp t B X ⊓ v.ideal s (v.R t B) :=
  (v.any_sp B X).choose_spec.earlier hs hr e

theorem earlier_comap_sp :
    (v.earlier hs hr e B.obj).comap (v.sp t B X) =
      (v.SH (-s)).cut (v.sp r B X) :=
  (v.any_sp B X).choose_spec.comap_earlier hs hr e

theorem initial_sp :
    (v.initial hs hr e B.obj).map (v.sp r (v.tw (-s) B) X) =
      v.sp t B X ⊓ v.ideal s (v.R t B) := by
  rw [v.sp_tw r (-s) B X, ← Hom.comp_map]
  exact v.earlier_sp hs hr e B X

theorem initial_comap_sp :
    (v.initial hs hr e B.obj).comap (v.sp t B X) = v.sp r (v.tw (-s) B) X := by
  rw [v.sp_tw r (-s) B X, ← v.earlier_comap_sp hs hr e B X,
    BarePlace.earlier, Hom.comp_comap,
    Hom.map_comap_of_surjective (v.shiftRedIso _ _ _).bijective.2]

end


/-- The relative loss is unchanged if one uses a shifted picture. This
gives the loss estimates for arbitrary intervals. -/
theorem altLoss_tw (t s) {B D : A.Bundle} (f : B ⟶ᵦ D) (X : B.Cut) (Y : D.Cut) :
    v.altLoss t (v.twHom s f) X Y = v.altLoss t f X Y := by
  rw [altLoss, altLoss, v.sp_tw t s D, v.sp_tw t s D Y, v.sp_tw t s B X,
    twHom_obj, twHom_fiber]
  rw [← Hom.comp_map, ← v.shiftRedIso_natural, Hom.comp_map, ← AddFun.cut_map,
    ← Hom.map_sup, ← AddFun.cut_sup,
    A.dlen_iso_map, A.dlen_iso_map, dlen_SH, dlen_SH,
    v.len_red, v.len_red, mul_zero, add_zero, add_zero]

end BarePlace

/-! ## Extended specialization -/

namespace Place
variable [A.Tensor] (v : A.Place)

theorem consistent_spec (B : A.Bundle) (X : B.Cut) :
    v.Consistent B (len X) (fun t => v.spec t B X) :=
  ⟨fun h => v.shorter_spec h B X, fun t => v.dlen_spec t B X⟩

private theorem spec_neg {s} (hs : 0 ≤ s) (t) (B : A.Bundle) (X : B.Cut) :
    v.spec t (v.tw (-s) B) X =
      (v.shiftRedIso (-s) t B.obj).hom.map ((v.SH (-s)).cut (v.spec t B X)) :=
  (v.consistent_spec B X).shift_neg hs (v.consistent_spec (v.tw (-s) B) X)
    (fun r => v.map_spec_le r (v.enterHom _ B) (Hom.id_map _).le) t

theorem spec_tw (t s) (B : A.Bundle) (X : B.Cut) :
    v.spec t (v.tw s B) X =
      (v.shiftRedIso s t B.obj).hom.map ((v.SH s).cut (v.spec t B X)) := by
  rcases le_total s 0 with h|h
  · rw [← neg_neg s]
    exact v.spec_neg (neg_nonneg.mpr h) ..
  · apply v.eq_shift_red
    erw [← v.spec_neg h t (v.tw s B), ← v.spec_map_iso, v.twUndo_fiber, Iso.refl_hom, Hom.id_map]

section
variable {s r t : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r) (B : A.Bundle) (X : B.Cut)

theorem earlier_spec :
    (v.earlier hs hr e B.obj).map ((v.SH (-s)).cut (v.spec r B X)) =
      v.spec t B X ⊓ v.ideal s (v.R t B) :=
  (v.consistent_spec B X).earlier hs hr e

theorem earlier_comap_spec :
    (v.earlier hs hr e B.obj).comap (v.spec t B X) =
      (v.SH (-s)).cut (v.spec r B X) :=
  (v.consistent_spec B X).comap_earlier hs hr e

theorem initial_spec :
    (v.initial hs hr e B.obj).map (v.spec r (v.tw (-s) B) X) =
      v.spec t B X ⊓ v.ideal s (v.R t B) := by
  rw [v.spec_tw r (-s) B X, ← Hom.comp_map]
  exact v.earlier_spec hs hr e B X

theorem initial_comap_spec :
    (v.initial hs hr e B.obj).comap (v.spec t B X) = v.spec r (v.tw (-s) B) X := by
  rw [v.spec_tw r (-s) B X, ← v.earlier_comap_spec hs hr e B X,
    BarePlace.earlier, Hom.comp_comap,
    Hom.map_comap_of_surjective (v.shiftRedIso _ _ _).bijective.2]

end

end Place
end OAI.NumberTheory.BSD.AC

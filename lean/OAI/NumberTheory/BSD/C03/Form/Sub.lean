module

public import OAI.NumberTheory.BSD.C03.Form.Join
public import OAI.NumberTheory.BSD.C03.Sat

/-!
# Prices and subquotients for forms

* `L.price`, `L.sub`, `L.quot`.
* Compatible with `Bundle` operations (`Bundle.form_price`, `sub_form`, etc.).
* Good invariant throughout close forms.
* Initial/final properties for subobjects and quotients.
* Price increment monotonicity for ordered forms.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} {X Y : A.G.Obj}

@[expose] public section

namespace Form

section good

variable (L : A.Form X)

@[simp] theorem good_bot : L.Good ⊥ := L.bundle.good_bot

@[simp] theorem good_top : L.Good ⊤ := L.bundle.good_top

variable {L} {U V : X.Cut}

theorem Good.inf (hu : L.Good U) (hv : L.Good V) : L.Good (U ⊓ V) :=
  Bundle.Good.inf hu hv

theorem Good.sup (hu : L.Good U) (hv : L.Good V) : L.Good (U ⊔ V) :=
  Bundle.Good.sup hu hv

namespace Integral

variable {M : A.Form Y} {f : X ⟶ₒ Y}

theorem good_map (h : L.Integral M f) (hu : L.Good U) : M.Good (f.map U) :=
  Bundle.Good.map hu h.lift

theorem good_comap (h : L.Integral M f) {V : Y.Cut} (hv : M.Good V) : L.Good (f.comap V) :=
  Bundle.Good.comap hv h.lift

theorem good_ker (h : L.Integral M f) : L.Good f.ker := h.lift.good_ker

theorem good_range (h : L.Integral M f) : M.Good f.range := h.lift.good_range

theorem good_map_iff (h : L.Integral M f) (hf : Injective f) :
    M.Good (f.map U) ↔ L.Good U :=
  h.lift.good_map_iff hf

theorem good_comap_iff (h : L.Integral M f) (hf : Surjective f) {V : Y.Cut} :
    L.Good (f.comap V) ↔ M.Good V :=
  h.lift.good_comap_iff hf

end Integral

theorem good_iff_of_le {M : A.Form X} (h : L ≤ M) : L.Good U ↔ M.Good U := by
  have e := (le_def.mp h).good_map_iff (U := U) injective_id
  rw [Hom.id_map] at e
  exact e.symm

theorem Close.good_iff {M : A.Form X} (h : L.Close M) : L.Good U ↔ M.Good U :=
  let ⟨_, hl, hm⟩ := h
  (good_iff_of_le hl).trans (good_iff_of_le hm).symm

end good

section prices

variable (L : A.Form X)

def price (U : X.Cut) : ℝ := L.bundle.price U

@[simp] theorem price_bot : L.price ⊥ = 0 := L.bundle.price_bot

@[simp] theorem price_top : L.price ⊤ = L.mass := L.bundle.price_top

@[simp] theorem deg_bot : L.deg ⊥ = 0 := L.bundle.deg_bot

@[simp] theorem deg_top : L.deg ⊤ = L.mass := L.bundle.deg_top

@[simp] theorem deg_eq_bot (U : X.Cut) : L.deg U = ⊥ ↔ ¬L.Good U := L.bundle.deg_eq_bot U

@[simp] theorem deg_ne_bot (U : X.Cut) : L.deg U ≠ ⊥ ↔ L.Good U := L.bundle.deg_ne_bot U

theorem deg_super (U V : X.Cut) :
    L.deg U + L.deg V ≤ L.deg (U ⊔ V) + L.deg (U ⊓ V) :=
  L.bundle.deg_super U V

variable {U : X.Cut}

theorem deg_of_not_good (h : ¬L.Good U) : L.deg U = ⊥ := L.bundle.deg_of_not_good h

theorem price_of_not_good (h : ¬L.Good U) : L.price U = 0 := L.bundle.price_of_not_good h

theorem deg_eq (h : L.Good U) : L.deg U = L.price U := L.bundle.deg_eq h

theorem Good.deg_eq {L : A.Form X} (h : L.Good U) : L.deg U = L.price U := L.deg_eq h

theorem price_super {V : X.Cut} (h : L.Good U) (k : L.Good V) :
    L.price U + L.price V ≤ L.price (U ⊔ V) + L.price (U ⊓ V) :=
  L.bundle.price_super h k

end prices

end Form

namespace Bundle

variable (B : A.Bundle)

@[simp] theorem form_good (U : B.Cut) : B.form.Good U ↔ B.Good U := by
  have h := B.bundleIso.hom.good_map_iff (X := U) injective_id
  rw [Iso.hom_fiber, bundleIso_fiber, Obj.Iso.refl_hom, Obj.Hom.id_map] at h
  exact h

theorem map_lower_sat {L : A.Form B.fiber} (h : L ≤ B.form) (U : B.Cut) :
    (B.lower L h).obj.map (L.bundle.sat U) = B.observe L ⊓ B.sat U := by
  by_cases g : B.Good U
  · have e := (B.lower L h).sat_comap g
    change L.bundle.sat U = _ at e
    rw [e, Obj.Hom.map_comap, range_lower]
  · have g' : ¬L.bundle.Good U := mt ((B.form_good U).mp ∘ (Form.good_iff_of_le h).mp) g
    rw [sat_of_not_good _ g', sat_of_not_good _ g, Obj.Hom.map_bot, inf_bot_eq]

/-- Price in a smaller form via intersection in the ambient bundle. -/
theorem dlen_observe_inf_sat {L : A.Form B.fiber} (h : L ≤ B.form) (U : B.Cut) :
    A.dlen (B.observe L ⊓ B.sat U) = L.price U := by
  rw [← B.map_lower_sat h U]
  exact A.dlen_map_of_injective (B.lower_injective L h) _

theorem dlen_observe_sup_sat {L : A.Form B.fiber} (h : L ≤ B.form) (U : B.Cut) :
    A.dlen (B.observe L ⊔ B.sat U) = L.mass + B.price U - L.price U := by
  rw [eq_sub_iff_add_eq, ← B.dlen_observe_inf_sat h, dlen_mod, B.dlen_observe h]
  rfl

@[simp] theorem form_price (U : B.Cut) : B.form.price U = B.price U := by
  rw [← B.dlen_observe_inf_sat le_rfl, observe_form, top_inf_eq]
  rfl

@[simp] theorem form_deg (U : B.Cut) : B.form.deg U = B.deg U := by
  by_cases g : B.Good U
  · rw [Form.deg_eq _ ((B.form_good U).mpr g), form_price, g.deg_eq]
  · rw [Form.deg_of_not_good _ (mt (B.form_good U).mp g), deg_of_not_good _ g]

end Bundle

namespace Form

section mono

variable {L M : A.Form X}

/-- Price increments along nested good cuts increase with the form.
Only the larger cut needs to be good (bad cuts have price convention zero). -/
theorem price_sub_le (h : L ≤ M) {U V : X.Cut} (hv : M.Good V) (huv : U ≤ V) :
    L.price V - L.price U ≤ M.price V - M.price U := by
  let B := M.bundle
  have h' : L ≤ B.form := h.trans M.bundle_form.ge
  have full (W : X.Cut) : HeckeWeil.AR.len (B.observe L ⊔ B.sat W) = B.rank :=
    B.generic_eq_top_iff_len.mp (B.generic_eq_top_mono (B.generic_observe h') le_sup_left)
  have d := A.dlen_le (sup_le_sup_left (B.sat_mono hv huv) (B.observe L))
    ((full U).trans (full V).symm)
  rw [B.dlen_observe_sup_sat h', B.dlen_observe_sup_sat h'] at d
  change L.mass + M.price U - L.price U ≤ L.mass + M.price V - L.price V at d
  linarith only [d]

theorem price_mono (h : L ≤ M) (U : X.Cut) : L.price U ≤ M.price U := by
  by_cases g : M.Good U
  · simpa only [price_bot, sub_zero] using price_sub_le h g bot_le
  · rw [price_of_not_good _ (mt (good_iff_of_le h).mp g), price_of_not_good _ g]

theorem mass_sub_price_mono (h : L ≤ M) (U : X.Cut) :
    L.mass - L.price U ≤ M.mass - M.price U := by
  simpa only [price_top] using price_sub_le h M.good_top (le_top : U ≤ ⊤)

theorem deg_mono (h : L ≤ M) (U : X.Cut) : L.deg U ≤ M.deg U := by
  by_cases g : L.Good U
  · rw [g.deg_eq, deg_eq _ ((good_iff_of_le h).mp g)]
    exact WithBot.coe_le_coe.mpr (price_mono h U)
  · rw [deg_of_not_good _ g]
    exact bot_le

end mono

end Form

namespace Form

section

variable (L : A.Form X) (U : X.Cut) (h : L.Good U)

/-- Form of a saturated subobject. -/
def sub (h : L.Good U) : A.Form U.sub :=
  (L.bundle.sub U h).form

/-- Form of the quotient by a saturated subobject. -/
def quot (h : L.Good U) : A.Form U.quot :=
  (L.bundle.quot U h).form

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem mass_sub : (L.sub U h).mass = L.price U := by
  rw [sub, Bundle.form_mass, Bundle.mass_sub]; rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem mass_quot : (L.quot U h).mass = L.mass - L.price U := by
  rw [quot, Bundle.form_mass, Bundle.mass_quot]; rfl

theorem integral_incl : (L.sub U h).Integral L U.incl := by
  have g := (L.bundle.incl U h).formIntegral
  rw [bundle_form] at g
  exact g

theorem integral_proj : L.Integral (L.quot U h) U.proj := by
  have g := (L.bundle.proj U h).formIntegral
  rw [bundle_form] at g
  exact g

variable {L U}

set_option backward.isDefEq.respectTransparency false in
/-- Universal property of restriction: it is initial along the inclusion. -/
theorem integral_sub_iff {N : A.Form Y} {f : Y ⟶ₒ U.sub} :
    N.Integral (L.sub U h) f ↔ N.Integral L (U.incl.comp f) := by
  refine ⟨fun g => (L.integral_incl U h).comp g, fun g => ?_⟩
  rw [sub, ← N.bundle_form, Bundle.form_integral]
  rw [(L.bundle.incl U h).integral_iff_range_le (L.bundle.sat U).incl_injective g.lift rfl]
  rw [Bundle.incl_obj, Cut.range_incl, Bundle.le_sat_iff _ h,
      Bundle.Hom.generic_range, Integral.lift_fiber, Hom.range_comp]
  exact (Hom.map_le_range ..).trans U.range_incl.le

/-- Universal property of quotient: it is final along the projection. -/
theorem quot_integral_iff {N : A.Form Y} {f : U.quot ⟶ₒ Y} :
    (L.quot U h).Integral N f ↔ L.Integral N (f.comp U.proj) := by
  refine ⟨fun g => g.comp (L.integral_proj U h), fun g => ?_⟩
  rw [quot, ← N.bundle_form, Bundle.form_integral]
  exact (L.bundle.proj U h).integral_desc (L.bundle.sat U).proj_surjective g

theorem le_sub_iff {N : A.Form U.sub} :
    N ≤ L.sub U h ↔ N.Integral L U.incl :=
  integral_sub_iff (f := U.sub.id) h

theorem quot_le_iff {N : A.Form U.quot} :
    L.quot U h ≤ N ↔ L.Integral N U.proj :=
  quot_integral_iff (f := U.quot.id) h

theorem sub_mono {M : A.Form X} (hle : L ≤ M) {hl : L.Good U} {hm : M.Good U} :
    L.sub U hl ≤ M.sub U hm :=
  (le_sub_iff hm).mpr ((L.integral_incl U hl).mono le_rfl hle)

theorem quot_mono {M : A.Form X} (hle : L ≤ M) {hl : L.Good U} {hm : M.Good U} :
    L.quot U hl ≤ M.quot U hm :=
  (quot_le_iff hl).mpr ((M.integral_proj U hm).mono hle le_rfl)

theorem Integral.sub_of_comm {M : A.Form Y} {V : Y.Cut} {f : X ⟶ₒ Y} {g : U.sub ⟶ₒ V.sub}
    (hf : L.Integral M f) (e : V.incl.comp g = f.comp U.incl)
    {hu : L.Good U} {hv : M.Good V} :
    (L.sub U hu).Integral (M.sub V hv) g := by
  rw [integral_sub_iff, e]
  exact hf.comp (L.integral_incl U hu)

theorem Integral.quot_of_comm {M : A.Form Y} {V : Y.Cut} {f : X ⟶ₒ Y} {g : U.quot ⟶ₒ V.quot}
    (hf : L.Integral M f) (e : g.comp U.proj = V.proj.comp f)
    {hu : L.Good U} {hv : M.Good V} :
    (L.quot U hu).Integral (M.quot V hv) g := by
  rw [quot_integral_iff, e]
  exact (M.integral_proj V hv).comp hf

end

end Form

namespace Bundle

variable (B : A.Bundle) (U : B.Cut) (h : B.Good U)

@[simp] theorem sub_form : (B.sub U h).form = B.form.sub U ((B.form_good U).mpr h) := by
  apply Form.eq_of_le_of_mass_le
  · exact (Form.le_sub_iff _).mpr (B.incl U h).formIntegral
  · rw [Form.mass_sub, form_price, form_mass, mass_sub]

@[simp] theorem quot_form : (B.quot U h).form = B.form.quot U ((B.form_good U).mpr h) := by
  symm
  apply Form.eq_of_le_of_mass_le
  · exact (Form.quot_le_iff _).mpr (B.proj U h).formIntegral
  · rw [Form.mass_quot, form_price, form_mass, form_mass, mass_quot]

end Bundle

namespace Form

theorem Integral.price_le {L : A.Form X} {M : A.Form Y} {f : X ⟶ₒ Y}
    (h : L.Integral M f) (hf : Injective f) (U : X.Cut) :
    L.price U ≤ M.price (f.map U) := by
  by_cases hu : L.Good U
  · have hv := h.good_map hu
    let e := (f.comp U.incl).subIso (hf.comp U.incl_injective)
      (u := f.map U) (by rw [Hom.range_comp, Cut.range_incl])
    rw [← L.mass_sub U hu, ← M.mass_sub _ hv]
    exact (h.sub_of_comm (g := e.hom) rfl).mass_le e.bijective
  · rw [price_of_not_good _ hu, price_of_not_good _ (mt (h.good_map_iff hf).mp hu)]

theorem Integral.deg_le {L : A.Form X} {M : A.Form Y} {f : X ⟶ₒ Y}
    (h : L.Integral M f) (hf : Injective f) (U : X.Cut) :
    L.deg U ≤ M.deg (f.map U) := by
  by_cases hu : L.Good U
  · rw [hu.deg_eq, (h.good_map hu).deg_eq]
    exact WithBot.coe_le_coe.mpr (h.price_le hf U)
  · rw [deg_of_not_good _ hu]
    exact bot_le

variable (L : A.Form X) (e : X ≅ₒ Y)

theorem good_transport (V : Y.Cut) :
    (L.transport e).Good V ↔ L.Good (e.hom.comap V) :=
  ((L.integral_transport e).good_comap_iff e.surjective).symm

@[simp] theorem good_transport_map (U : X.Cut) :
    (L.transport e).Good (e.hom.map U) ↔ L.Good U :=
  (L.integral_transport e).good_map_iff e.injective

@[simp] theorem price_transport_map (U : X.Cut) :
    (L.transport e).price (e.hom.map U) = L.price U := by
  apply le_antisymm _ ((L.integral_transport e).price_le e.injective U)
  have h := (L.integral_transport_symm e).price_le e.symm.injective (e.hom.map U)
  rwa [Iso.symm_hom_map] at h

@[simp] theorem deg_transport_map (U : X.Cut) :
    (L.transport e).deg (e.hom.map U) = L.deg U := by
  apply le_antisymm _ ((L.integral_transport e).deg_le e.injective U)
  have h := (L.integral_transport_symm e).deg_le e.symm.injective (e.hom.map U)
  rwa [Iso.symm_hom_map] at h

theorem price_transport (V : Y.Cut) :
    (L.transport e).price V = L.price (e.hom.comap V) := by
  rw [← price_transport_map L e, Hom.map_comap_of_surjective e.surjective]

theorem deg_transport (V : Y.Cut) :
    (L.transport e).deg V = L.deg (e.hom.comap V) := by
  rw [← deg_transport_map L e, Hom.map_comap_of_surjective e.surjective]

theorem sub_congr {L L' : A.Form X} (h : L = L') {U : X.Cut}
    {hu : L.Good U} {hu' : L'.Good U} :
    L.sub U hu = L'.sub U hu' := by cases h; rfl

theorem quot_congr {L L' : A.Form X} (h : L = L') {U : X.Cut}
    {hu : L.Good U} {hu' : L'.Good U} :
    L.quot U hu = L'.quot U hu' := by cases h; rfl

end Form

end
end OAI.NumberTheory.BSD.AC

module

public import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Intervals of forms

For fixed `B : A.Bundle`, forms under `B.form` are equivalently full-rank subobjects.
This section develops the correspondence, including naturality and integral-map
criteria under this equivalence.

* `B.reflect U h`: the form of the full-rank subobject `U`
  (`h : B.generic U = ⊤`).
* `B.observe L`: the subobject corresponding to the form `L`.
  Use when `L ≤ B.form`.
* `B.lower L h`: the inclusion of that subobject, with source `L.bundle`.

Later this is specialized to intervals above a chosen incoming transition at a place.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC}

@[expose] public section

section Full

variable (B : A.Bundle)

theorem generic_eq_top_iff_len {U : B.obj.Cut} :
    B.generic U = ⊤ ↔ len U = B.rank := by
  rw [← B.len_generic U, rank, ← Obj.len_top]
  exact ⟨fun h => congrArg len h, fun h =>
    Classical.byContradiction fun g => (strictMono_len (lt_of_le_of_ne le_top g)).ne h⟩

theorem generic_eq_top_mono {U V : B.obj.Cut} (h : B.generic U = ⊤) (hUV : U ≤ V) :
    B.generic V = ⊤ := by
  rw [generic_eq_top_iff_len] at h ⊢
  refine le_antisymm ?_ (h.ge.trans (len_mono hUV))
  rw [← vol_obj, ← Obj.len_top]
  exact len_mono le_top

theorem generic_inf_eq_top {U V : B.obj.Cut} (h : B.generic U = ⊤) (g : B.generic V = ⊤) :
    B.generic (U ⊓ V) = ⊤ := by
  have k : B.generic (U ⊔ V) = ⊤ := B.generic_eq_top_mono h le_sup_left
  rw [generic_eq_top_iff_len] at h g k ⊢
  have e := len_val U V
  rw [h, g, k] at e
  exact add_right_cancel e

/-- A full-rank subobject is also a bundle with the same generic fiber. -/
@[implicit_reducible] def fullSub (U : B.obj.Cut) (h : B.generic U = ⊤) : A.Bundle where
  obj := U.sub
  fiber := B.fiber
  link := ⟨B.fiberIso.hom.comp (A.η.map U.incl), by
    constructor
    · exact B.fiberIso.injective.comp (A.η.map_injective U.incl_injective)
    · rw [← Obj.Hom.range_eq_top, Obj.Hom.range_comp]
      exact h⟩
  free := B.free.sub U

def fullIncl (U : B.obj.Cut) (h : B.generic U = ⊤) : B.fullSub U h ⟶ᵦ B where
  obj := U.incl
  fiber := B.fiber.id
  comm := by rw [AddFun.Link.relHom_iff]; rfl

@[simp] theorem fullIncl_obj (U : B.obj.Cut) (h : B.generic U = ⊤) :
    (B.fullIncl U h).obj = U.incl := rfl

@[simp] theorem fullIncl_fiber (U : B.obj.Cut) (h : B.generic U = ⊤) :
    (B.fullIncl U h).fiber = B.fiber.id := rfl

/-- Form corresponding to a full-rank subobject. -/
def reflect (U : B.obj.Cut) (h : B.generic U = ⊤) : A.Form B.fiber :=
  (B.fullSub U h).form

@[simp] theorem form_fullSub (U : B.obj.Cut) (h : B.generic U = ⊤) :
    (B.fullSub U h).form = B.reflect U h := rfl

theorem reflect_le (U : B.obj.Cut) (h : B.generic U = ⊤) :
    B.reflect U h ≤ B.form :=
  (B.fullIncl U h).formIntegral

@[simp] theorem mass_reflect (U : B.obj.Cut) (h : B.generic U = ⊤) :
    (B.reflect U h).mass = A.dlen U :=
  (B.fullSub U h).form_mass

end Full

section Observe

variable (B : A.Bundle)

/-- Lift an inequality of forms to a bundle inclusion. -/
def lower (L : A.Form B.fiber) (h : L ≤ B.form) : L.bundle ⟶ᵦ B :=
  Integral.lift ((form_integral ..).mp
    (by rw [Form.bundle_form]; exact Form.le_def.mp h) :
      L.bundle.Integral B B.fiber.id)

@[simp] theorem lower_fiber (L : A.Form B.fiber) (h : L ≤ B.form) :
    (B.lower L h).fiber = B.fiber.id := rfl

theorem lower_injective (L : A.Form B.fiber) (h : L ≤ B.form) :
    Injective (B.lower L h).obj :=
  (B.lower L h).injective_iff.mp injective_id

open Classical in
/-- Realize a form under `B` as a subobject. Use when `L ≤ B.form`. -/
def observe (L : A.Form B.fiber) : B.obj.Cut :=
  if h : L ≤ B.form then (B.lower L h).obj.range else ⊥

@[simp] theorem range_lower (L : A.Form B.fiber) (h : L ≤ B.form) :
    (B.lower L h).obj.range = B.observe L := by rw [observe, dite_eq_left h]

theorem generic_observe {L : A.Form B.fiber} (h : L ≤ B.form) :
    B.generic (B.observe L) = ⊤ := by
  rw [generic_eq_top_iff_len, ← range_lower _ _ h]
  exact (Obj.Hom.rk_of_injective (B.lower_injective L h)).trans L.bundle.vol_obj

theorem dlen_observe {L : A.Form B.fiber} (h : L ≤ B.form) :
    A.dlen (B.observe L) = L.mass := by
  rw [← range_lower _ _ h]
  exact A.dlen_range (B.lower_injective L h)

variable {B} {D : A.Bundle}

theorem Hom.integral_observe_iff (f : B ⟶ᵦ D)
    {L : A.Form B.fiber} {M : A.Form D.fiber} (hL : L ≤ B.form) (hM : M ≤ D.form) :
    L.Integral M f.fiber ↔ f.obj.map (B.observe L) ≤ D.observe M := by
  rw [Form.integral_iff, (D.lower M hM).integral_iff_range_le (D.lower_injective M hM)
    (f ∘ᵦ B.lower L hL) rfl, comp_obj, Obj.Hom.range_comp, range_lower, range_lower]

theorem observe_le_observe {L M : A.Form B.fiber} (hL : L ≤ B.form) (hM : M ≤ B.form) :
    B.observe L ≤ B.observe M ↔ L ≤ M := by
  have h := B.id.integral_observe_iff hL hM
  rw [id_obj, Obj.Hom.id_map] at h
  exact h.symm

theorem observe_inj {L M : A.Form B.fiber} (hL : L ≤ B.form) (hM : M ≤ B.form) :
    B.observe L = B.observe M ↔ L = M := by
  rw [le_antisymm_iff, observe_le_observe hL hM, observe_le_observe hM hL, ← le_antisymm_iff]

/-- Observation is independent of the choice of representative. -/
theorem Hom.observe_eq_range (f : B ⟶ᵦ D) (e : B.fiber ≅ₒ D.fiber)
    (he : f.fiber = e.hom) :
    D.observe (B.form.transport e) = f.obj.range := by
  let g := B.transportFormIso (B.form.transport e).bundle e (by rw [Form.bundle_form])
  have h : B.form.transport e ≤ D.form := by
    rw [Form.transport_le_iff, ← he]
    exact f.formIntegral
  have eq : (D.lower _ h) ∘ᵦ g.hom = f := ext_fiber he.symm
  calc
    _ = (D.lower _ h).obj.range := (range_lower ..).symm
    _ = ((D.lower _ h) ∘ᵦ g.hom).obj.range := by
      rw [comp_obj, Obj.Hom.range_comp, Iso.hom_obj, Obj.Iso.range_hom, Obj.Hom.map_top]
    _ = _ := congrArg (fun k => k.obj.range) eq

@[simp] theorem observe_reflect (B : A.Bundle) (U : B.obj.Cut) (h : B.generic U = ⊤) :
    B.observe (B.reflect U h) = U := by
  have eq := (B.fullIncl U h).observe_eq_range (.refl _) rfl
  rw [Form.transport_refl, fullIncl_obj, Obj.Cut.range_incl] at eq
  exact eq

@[simp] theorem observe_form (B : A.Bundle) : B.observe B.form = ⊤ := by
  have h := B.id.observe_eq_range (.refl _) rfl
  rwa [Form.transport_refl, id_obj, Obj.Hom.range_id] at h

theorem reflect_observe (B : A.Bundle) {L : A.Form B.fiber} (h : L ≤ B.form) :
    B.reflect (B.observe L) (B.generic_observe h) = L :=
  (observe_inj (B.reflect_le ..) h).mp (B.observe_reflect ..)

@[simp] theorem reflect_top (B : A.Bundle) (h : B.generic ⊤ = ⊤) :
    B.reflect ⊤ h = B.form := by
  rw [← observe_inj (B.reflect_le ..) le_rfl, observe_reflect, observe_form]

@[simp] theorem reflect_le_reflect {U V : B.obj.Cut}
    (hU : B.generic U = ⊤) (hV : B.generic V = ⊤) :
    B.reflect U hU ≤ B.reflect V hV ↔ U ≤ V := by
  rw [← observe_le_observe (B.reflect_le ..) (B.reflect_le ..), observe_reflect, observe_reflect]

theorem Hom.integral_reflect_iff (f : B ⟶ᵦ D) (U : B.obj.Cut) (V : D.obj.Cut)
    (hU : B.generic U = ⊤) (hV : D.generic V = ⊤) :
    (B.reflect U hU).Integral (D.reflect V hV) f.fiber ↔ f.obj.map U ≤ V := by
  rw [integral_observe_iff f (B.reflect_le ..) (D.reflect_le ..),
      observe_reflect, observe_reflect]

/-- If `f` is a generic iso, `f` carries observations in the source to
observations of the transported forms in the target. This applies in
particular to changing the "ceiling" bundle to a larger form, with
`e` the identity. -/
theorem Hom.map_observe (f : B ⟶ᵦ D) (e : B.fiber ≅ₒ D.fiber)
    (he : f.fiber = e.hom) {L : A.Form B.fiber} (hL : L ≤ B.form) :
    f.obj.map (B.observe L) = D.observe (L.transport e) := by
  have h := (f ∘ᵦ B.lower L hL).observe_eq_range e he
  rw [Form.bundle_form, comp_obj, Obj.Hom.range_comp, range_lower] at h
  exact h.symm

theorem map_lower_observe {L M : A.Form B.fiber} (h : L ≤ M) (g : M ≤ B.form) :
    (B.lower M g).obj.map (M.bundle.observe L) = B.observe L := by
  have h' : L ≤ M.bundle.form := by rwa [Form.bundle_form]
  have eq := (B.lower M g).map_observe (.refl _) rfl h'
  rwa [Form.transport_refl] at eq

/-- Integrality into a subform, in terms of a lifted range in the ambient bundle. -/
theorem integral_iff_range_le_observe {X : A.G.Obj} {L : A.Form X} {M : A.Form B.fiber}
    (hM : M ≤ B.form) (f : L.bundle ⟶ᵦ B) :
    L.Integral M f.fiber ↔ f.obj.range ≤ B.observe M := by
  rw [Form.integral_iff, (B.lower M hM).integral_iff_range_le (B.lower_injective M hM) f rfl,
      range_lower]

/-- Full-rank arithmetic subobjects are the forms below the ambient one. -/
def observeOrderIso (B : A.Bundle) :
    Set.Iic B.form ≃o {U : B.obj.Cut // B.generic U = ⊤} where
  toFun L := ⟨B.observe L.1, B.generic_observe L.2⟩
  invFun U := ⟨B.reflect U.1 U.2, B.reflect_le ..⟩
  left_inv L := Subtype.ext (B.reflect_observe L.2)
  right_inv _ := Subtype.ext (B.observe_reflect ..)
  map_rel_iff' {L M} := observe_le_observe L.2 M.2

@[simp] theorem observeOrderIso_apply (B : A.Bundle) (L : Set.Iic B.form) :
    (B.observeOrderIso L).1 = B.observe L.1 := rfl

@[simp] theorem observeOrderIso_symm_apply (B : A.Bundle)
    (U : {U : B.obj.Cut // B.generic U = ⊤}) :
    (B.observeOrderIso.symm U).1 = B.reflect U.1 U.2 := rfl

end Observe

end
end OAI.NumberTheory.BSD.AC.Bundle

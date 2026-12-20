module

public import OAI.NumberTheory.BSD.C03.Coord.More
public import OAI.NumberTheory.BSD.C03.Form.TwistMaps
public import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Twisting by a budget: maps, integrality, prices

`c.tw d B` is the twist by `c.line d`. Also useful: for any bundle
arrow or iso `f`, `f.tw (c.line d)` is an arrow or iso on the twists.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Coord
open Lit

variable {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω)
variable (d e : Budget Ω) (B D : A.Bundle)
variable {X Y : A.G.Obj} (M : A.Form X) (N : A.Form Y)

/-! ## Cancellation laws -/

@[simp] theorem twist_neg_twist :
    (c.line (-d)).twist ((c.line d).twist M) = M := by
  rw [← Form.twist_assoc, ← c.line_add, neg_add_cancel, c.line_zero, Form.unit_twist]

@[simp] theorem twist_twist_neg :
    (c.line d).twist ((c.line (-d)).twist M) = M := by
  rw [Form.twist_left_comm, twist_neg_twist]

@[simp] theorem integral_twist_twist (f : X ⟶ₒ Y) :
    ((c.line d).twist M).Integral ((c.line d).twist N) f ↔ M.Integral N f := by
  refine ⟨fun h => ?_, fun h => h.twist _⟩
  simpa only [twist_neg_twist] using h.twist (c.line (-d))

@[simp] theorem twist_le_twist (M' : A.Form X) :
    (c.line d).twist M ≤ (c.line d).twist M' ↔ M ≤ M' :=
  c.integral_twist_twist ..

theorem form_tw : (c.tw d B).form = (c.line d).twist B.form :=
  Form.form_tw _ _

theorem form_tw_unit : (c.tw d A.unit).form = c.line d := by
  rw [form_tw, Form.twist_unit]

theorem form_tw_zero : (c.tw 0 B).form = B.form := by
  rw [form_tw, c.line_zero, Form.unit_twist]

theorem form_tw_add :
    (c.tw (d+e) B).form = (c.tw d (c.tw e B)).form := by
  rw [form_tw, form_tw, form_tw, c.line_add, Form.twist_assoc]

@[simp] theorem integral_tw_tw (f : B.fiber ⟶ₒ D.fiber) :
    (c.tw d B).Integral (c.tw d D) f ↔ B.Integral D f := by
  rw [← Bundle.form_integral, form_tw, form_tw, integral_twist_twist, Bundle.form_integral]

theorem integral_tw_tw_iff (f : B.fiber ⟶ₒ D.fiber) :
    (c.tw d B).Integral (c.tw e D) f ↔ B.Integral (c.tw (e-d) D) f := by
  rw [← c.integral_tw_tw (-d), ← Bundle.form_integral, ← form_tw_add, ← form_tw_add,
    neg_add_cancel, form_tw_zero, Bundle.form_integral, add_comm (-d), sub_eq_add_neg]

/-! ## The matrix rule -/

section
variable {X' Y' : Space} {f : X'.Mat Y'}

theorem integral_map_tw (h : X'.grade = Y'.grade) (hf : f.Cost (e-d)) :
    (c.tw d (c.obj X')).Integral (c.tw e (c.obj Y')) (c.map f) :=
  (c.integral_tw_tw_iff ..).mpr (c.integral h hf)

theorem integral_map (h : X'.grade = Y'.grade) (hf : f.Cost (0 : Budget Ω)) :
    (c.obj X').Integral (c.obj Y') (c.map f) := by
  rw [← Bundle.form_integral, ← c.form_tw_zero (c.obj Y'), Bundle.form_integral]
  exact c.integral h hf

theorem integral_scalar_tw {s : ℕ+ → ℂ}
    (h : (Space.Mat.scalar .unit s).Cost (e-d)) :
    (c.tw d A.unit).Integral (c.tw e A.unit) (c.scalar s) := by
  rw [scalar_def]
  exact (c.unitIso.hom.integral.tw _).comp ((c.integral_map_tw d e rfl h).comp
    (c.unitIso.symm.hom.integral.tw _))

theorem integral_scalar_line {s : ℕ+ → ℂ}
    (h : (Space.Mat.scalar .unit s).Cost (e-d)) :
    (c.line d).Integral (c.line e) (c.scalar s) := by
  rw [← c.form_tw_unit d, ← c.form_tw_unit e, Bundle.form_integral]
  exact c.integral_scalar_tw d e h

theorem integral_scalar {s : ℕ+ → ℂ}
    (h : (Space.Mat.scalar .unit s).Cost (0 : Budget Ω)) :
    A.unit.Integral A.unit (c.scalar s) := by
  rw [scalar_def]
  exact c.unitIso.hom.integral.comp ((c.integral_map rfl h).comp c.unitIso.symm.hom.integral)

end

/-! ## Some bundle isomorphisms -/

def twZero : c.tw 0 B ≅ᵦ B :=
  Bundle.transportFormIso _ _ (.refl B.fiber)
    (by erw [Form.transport_refl, form_tw_zero])

@[simp] theorem twZero_fiber :
    (c.twZero B).fiber = .refl B.fiber := rfl

def twUndo : c.tw (-d) (c.tw d B) ≅ᵦ B :=
  Bundle.transportFormIso _ _ (.refl B.fiber)
    (by erw [Form.transport_refl, form_tw, form_tw, twist_neg_twist])

@[simp] theorem twUndo_fiber :
    (c.twUndo d B).fiber = .refl B.fiber := rfl

section
variable {d e} {b : Budget Ω}

def twAdd (h : b = d + e) (B : A.Bundle) :
    c.tw b B ≅ᵦ c.tw d (c.tw e B) :=
  Bundle.transportFormIso _ _ (.refl B.fiber)
    (by erw [Form.transport_refl]; subst b; exact c.form_tw_add ..)

@[simp] theorem twAdd_fiber (h : b = d + e) :
    (c.twAdd h B).fiber = .refl B.fiber := rfl

theorem twist_tens (h : b = d + e) :
    (c.line b).twist (M.tens N) = ((c.line d).twist M).tens ((c.line e).twist N) := by
  rw [h, c.line_add, Form.twist_assoc, Form.twist_tens', Form.twist_tens]

def twTens (h : b = d + e) (B D : A.Bundle) :
    c.tw b (B ⊗ᵦ D) ≅ᵦ (c.tw d B ⊗ᵦ c.tw e D) :=
  Bundle.transportFormIso _ _ (.refl (B.fiber ⊗ₒ D.fiber)) (by
    erw [Form.transport_refl, form_tw, Bundle.tens_form, Bundle.tens_form, form_tw, form_tw,
      twist_tens _ _ _ h])

@[simp] theorem twTens_fiber (h : b = d + e) :
    (c.twTens h B D).fiber = .refl (B.fiber ⊗ₒ D.fiber) := rfl

/-! ## Transitions -/

def twUp (h : d ≤ e) (B : A.Bundle) :
    c.tw d B ⟶ᵦ c.tw e B where
  obj := (Form.le_def.mp (c.line_mono h)).lift.obj ⊗ₕ B.obj.id
  fiber := B.fiber.id
  comm := Bundle.gen_tw_eq _ rfl B.id

@[simp] theorem twUp_obj (h : d ≤ e) :
    (c.twUp h B).obj = (Form.le_def.mp (c.line_mono h)).lift.obj ⊗ₕ B.obj.id :=
  rfl

@[simp] theorem twUp_fiber (h : d ≤ e) :
    (c.twUp h B).fiber = B.fiber.id := rfl

def toTw (h : 0 ≤ d) (B : A.Bundle) :
    B ⟶ᵦ c.tw d B :=
  Bundle.Integral.lift (f := B.fiber.id) (by
    rw [← Bundle.form_integral, ← Form.le_def, form_tw]
    exact le_trans (by rw [c.line_zero, Form.unit_twist]) (Form.twist_le_twist (c.line_mono h) le_rfl))

def ofTw (h : d ≤ 0) (B : A.Bundle) :
    c.tw d B ⟶ᵦ B :=
  (c.twZero B).hom ∘ᵦ c.twUp h B

@[simp] theorem toTw_fiber (h : 0 ≤ d) :
    (c.toTw h B).fiber = B.fiber.id := rfl

@[simp] theorem ofTw_fiber (h : d ≤ 0) :
    (c.ofTw h B).fiber = B.fiber.id := rfl

end

/-! ## Prices -/

theorem rank_tw :
    (c.tw d B).rank = B.rank := rfl

theorem mass_tw :
    (c.tw d B).mass = d.degree * B.rank + B.mass := by
  rw [tw, Form.mass_tw, c.mass_line]

private theorem good_tw_of {U : B.Cut} (h : B.Good U) :
    (c.tw d B).Good U := by
  have g := ((B.incl U h).tw (c.line d)).good_range
  change (c.tw d B).Good U.incl.range at g
  rwa [Cut.range_incl] at g

@[simp] theorem good_tw (U : B.Cut) :
    (c.tw d B).Good U ↔ B.Good U := by
  refine ⟨fun h => ?_, c.good_tw_of d B⟩
  have g := (c.good_tw_of (-d) _ h).map (c.twUndo d B).hom
  change B.Good (B.fiber.id.map U) at g
  rwa [Hom.id_map] at g

theorem price_tw {U : B.Cut} (h : B.Good U) :
    (c.tw d B).price U = d.degree * len U + B.price U := by
  let i := (B.incl U h).tw (c.line d)
  let p := (B.proj U h).tw (c.line d)
  have he : i.obj.Short p.obj := (B.short U h).id_tens (c.line d).bundle.flat
  have hs := (i.isStrict_of_exact he.exact).mass_eq
  change (c.tw d (B.sub U h)).mass = (c.tw d (B.sub U h)).price U.incl.ker
    + (c.tw d B).price U.incl.range at hs
  rw [Hom.ker_eq_bot.mpr U.incl_injective, Bundle.price_bot, zero_add, Cut.range_incl,
    c.mass_tw, Bundle.rank_sub, Bundle.mass_sub] at hs
  exact hs.symm

theorem deg_tw (U : B.Cut) :
    (c.tw d B).deg U = ↑(d.degree * len U) + B.deg U := by
  by_cases h : B.Good U
  · rw [((c.good_tw d B _).mpr h).deg_eq, c.price_tw d B h, h.deg_eq, WithBot.coe_add]
  · rw [(c.tw d B).deg_of_not_good ((c.good_tw d B _).not.mpr h), B.deg_of_not_good h,
      WithBot.add_bot]

end OAI.NumberTheory.BSD.AC.Coord

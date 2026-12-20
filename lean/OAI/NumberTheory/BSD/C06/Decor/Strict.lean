module

public import OAI.NumberTheory.BSD.C06.Decor.Basic
import OAI.NumberTheory.BSD.C03.Zero
import OAI.NumberTheory.BSD.Cat.Arrow.Proj
public import OAI.NumberTheory.BSD.C03.Strict
public import OAI.NumberTheory.BSD.C03.Form.Transport
import OAI.NumberTheory.BSD.C03.Form.Maps

/-!
# Strictness for forms

A strict map of forms is exactly an integral map with strict lift
on bundles. Likewise, embeddings and projections correspond to
saturated injections and surjections of bundles.

They enjoy cancellation as needed e.g. to detect integrality.

Kernels, cokernels and idempotent splitting for decorations.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Function

namespace OAI.NumberTheory.BSD.AC

variable {A : AC}

namespace Bundle.Hom

variable {B D E : A.Bundle} (f : B ⟶ᵦ D)

theorem lexact_iff (g : D ⟶ᵦ E) :
    f.obj.LExact g.obj ↔ f.IsStrict ∧ f.fiber.LExact g.fiber := by
  rw [Obj.Hom.LExact, Obj.Hom.LExact, f.injective_iff, f.exact_iff, and_left_comm]

theorem form_strict_iff :
    B.form.IsStrict D.form f.fiber ↔ f.IsStrict := by
  have aux (C : A.Bundle) (U : C.fiber.Cut) : C.form.deg U = C.deg U :=
    (congrArg C.form.deg (Obj.Hom.id_map U).symm).trans (C.bundleIso.deg_map U)
  rw [f.isStrict_iff_deg, ← aux B, ← aux D, ← B.form_mass]
  exact ⟨fun h => h.balance.symm, fun h => ⟨f.formIntegral, h.symm⟩⟩

theorem form_embeds_iff :
    B.form.Embeds D.form f.fiber ↔ f.IsStrict ∧ Injective f.obj := by
  rw [← f.form_strict_iff, ← f.injective_iff]
  exact ⟨fun h => ⟨h.strict,h.injective⟩, fun h => ⟨h.1,h.2⟩⟩

theorem form_projects_iff :
    B.form.Projects D.form f.fiber ↔ Surjective f.obj := by
  rw [f.surjective_iff, ← f.form_strict_iff]
  exact ⟨fun h => ⟨h.strict,h.surjective⟩, fun h => ⟨h.1,h.2⟩⟩

end Bundle.Hom

namespace Form

variable {X Y Z : A.G.Obj} {L : A.Form X} {M : A.Form Y} {N : A.Form Z}
variable {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}

section lift

variable (i : L.bundle ⟶ᵦ M.bundle)

theorem strict_iff : L.IsStrict M i.fiber ↔ i.IsStrict := by
  rw [← i.form_strict_iff, bundle_form, bundle_form]

theorem embeds_iff : L.Embeds M i.fiber ↔ i.IsStrict ∧ Injective i.obj := by
  rw [← i.form_embeds_iff, bundle_form, bundle_form]

theorem projects_iff : L.Projects M i.fiber ↔ Surjective i.obj := by
  rw [← i.form_projects_iff, bundle_form, bundle_form]

end lift

theorem IsStrict.lift (h : L.IsStrict M f) : h.integral.lift.IsStrict :=
  (strict_iff _).mp h

theorem Embeds.integral (h : L.Embeds M f) : L.Integral M f := h.strict.integral

theorem Projects.integral (h : L.Projects M f) : L.Integral M f := h.strict.integral

theorem Embeds.injective_lift (h : L.Embeds M f) : Injective h.integral.lift.obj :=
  ((embeds_iff h.integral.lift).mp h).2

theorem Projects.surjective_lift (h : L.Projects M f) : Surjective h.integral.lift.obj :=
  (projects_iff _).mp h

@[simp] theorem IsStrict.id (L : A.Form X) : L.IsStrict L X.id :=
  (strict_iff L.bundle.id).mpr (Bundle.Hom.id_isStrict _)

@[simp] theorem Embeds.id (L : A.Form X) : L.Embeds L X.id := ⟨.id _, injective_id⟩

@[simp] theorem Projects.id (L : A.Form X) : L.Projects L X.id := ⟨.id _, surjective_id⟩

@[simp] theorem IsStrict.zero (L : A.Form X) (M : A.Form Y) : L.IsStrict M 0 :=
  (strict_iff (0 : L.bundle ⟶ᵦ M.bundle)).mpr Bundle.Hom.zero_isStrict

namespace Embeds

variable (hg : M.Embeds N g)
include hg

theorem cancel_integral (h : L.Integral N (g.comp f)) : L.Integral M f := by
  apply (hg.integral.lift.integral_iff_range_le hg.injective_lift h.lift rfl).mpr
  apply (hg.strict.lift.range_le _).mpr
  intro x hx; obtain ⟨x,rfl⟩ := Obj.Hom.mem_range.mp hx
  exact Obj.Hom.mem_range.mpr ⟨f x,rfl⟩

theorem integral_comp_iff : L.Integral N (g.comp f) ↔ L.Integral M f :=
  ⟨hg.cancel_integral, hg.integral.comp⟩

theorem strict_comp_iff : L.IsStrict N (g.comp f) ↔ L.IsStrict M f := by
  by_cases hf : L.Integral M f
  · let i := hg.integral.lift
    change L.IsStrict N (i ∘ᵦ hf.lift).fiber ↔ L.IsStrict M hf.lift.fiber
    rw [strict_iff, strict_iff]
    exact ⟨fun h => h.of_comp_mono hg.injective_lift,
      fun h => hg.strict.lift.comp_mono h hg.injective_lift⟩
  · exact iff_of_false (fun h => hf (hg.cancel_integral h.integral)) (fun h => hf h.integral)

theorem comp (hf : L.Embeds M f) : L.Embeds N (g.comp f) :=
  ⟨hg.strict_comp_iff.mpr hf.strict, hg.injective.comp hf.injective⟩

theorem comp_iff : L.Embeds N (g.comp f) ↔ L.Embeds M f :=
  ⟨fun h => ⟨hg.strict_comp_iff.mp h.strict, fun _ _ e => h.injective (congrArg g e)⟩, hg.comp⟩

end Embeds

namespace Projects

variable (hf : L.Projects M f)
include hf

theorem cancel_integral (h : L.Integral N (g.comp f)) : M.Integral N g :=
  hf.integral.lift.integral_desc hf.surjective_lift h

theorem integral_comp_iff : L.Integral N (g.comp f) ↔ M.Integral N g :=
  ⟨hf.cancel_integral, fun h => h.comp hf.integral⟩

theorem strict_comp_iff : L.IsStrict N (g.comp f) ↔ M.IsStrict N g := by
  by_cases hg : M.Integral N g
  · let p := hf.integral.lift
    change L.IsStrict N (hg.lift ∘ᵦ p).fiber ↔ M.IsStrict N hg.lift.fiber
    rw [strict_iff, strict_iff, p.isStrict_comp_of_surjective hf.surjective_lift]
  · exact iff_of_false (fun h => hg (hf.cancel_integral h.integral)) (fun h => hg h.integral)

omit hf in
theorem comp (hg : M.Projects N g) (hf : L.Projects M f) : L.Projects N (g.comp f) :=
  ⟨hf.strict_comp_iff.mpr hg.strict, hg.surjective.comp hf.surjective⟩

theorem comp_iff : L.Projects N (g.comp f) ↔ M.Projects N g :=
  ⟨fun h => ⟨hf.strict_comp_iff.mp h.strict, fun z =>
    (h.surjective z).elim fun x e => ⟨f x,e⟩⟩, fun h => h.comp hf⟩

end Projects

namespace Integral

theorem embeds {r : Y ⟶ₒ X} (h : L.Integral M f) (hr : M.Integral L r)
    (eq : r.comp f = X.id) : L.Embeds M f :=
  ⟨(strict_iff h.lift).mpr (h.lift.isStrict_of_leftInverse hr.lift
      (Bundle.Hom.ext_fiber eq)),
    (show LeftInverse r f from fun x => DFunLike.congr_fun eq x).injective⟩

theorem projects {s : Y ⟶ₒ X} (h : L.Integral M f) (hs : M.Integral L s)
    (eq : f.comp s = Y.id) : L.Projects M f := by
  have e : h.lift ∘ᵦ hs.lift = M.bundle.id := Bundle.Hom.ext_fiber eq
  exact (projects_iff h.lift).mpr fun y =>
    ⟨hs.lift.obj y, congrArg (fun u => u.obj y) e⟩

end Integral

/-! ## Transport -/

theorem transport_eq_iff_strict {e : X ≅ₒ Y} :
    L.transport e = M ↔ L.IsStrict M e.hom := by
  rw [transport_eq_iff]
  constructor
  · rintro ⟨h,h'⟩
    exact (h.embeds h' (by simp)).strict
  · intro h
    refine ⟨h.integral, (Projects.mk h e.surjective).cancel_integral ?_⟩
    simpa using Integral.id L

theorem strict_transport (L : A.Form X) (e : X ≅ₒ Y) :
    L.IsStrict (L.transport e) e.hom :=
  transport_eq_iff_strict.mp rfl

theorem strict_transport_symm (L : A.Form X) (e : X ≅ₒ Y) :
    (L.transport e).IsStrict L e.symm.hom := by
  rw [← transport_eq_iff_strict]
  simp

theorem embeds_transport (L : A.Form X) (e : X ≅ₒ Y) :
    L.Embeds (L.transport e) e.hom :=
  ⟨L.strict_transport _, e.injective⟩

theorem embeds_transport_symm (L : A.Form X) (e : X ≅ₒ Y) :
    (L.transport e).Embeds L e.symm.hom :=
  ⟨L.strict_transport_symm _, e.symm.injective⟩

theorem projects_transport (L : A.Form X) (e : X ≅ₒ Y) :
    L.Projects (L.transport e) e.hom :=
  ⟨L.strict_transport _, e.surjective⟩

theorem projects_transport_symm (L : A.Form X) (e : X ≅ₒ Y) :
    (L.transport e).Projects L e.symm.hom :=
  ⟨L.strict_transport_symm _, e.symm.surjective⟩

theorem Embeds.deg_map (h : L.Embeds M f) (U : X.Cut) :
    M.deg (f.map U) = L.deg U :=
  h.integral.lift.deg_map h.strict.lift h.injective_lift U

theorem Embeds.mass_eq (h : L.Embeds M f) : ↑L.mass = M.deg f.range :=
  (L.bundle.deg_top.symm.trans (h.deg_map ⊤).symm)

theorem Embeds.good_map (h : L.Embeds M f) (U : X.Cut) :
    M.Good (f.map U) ↔ L.Good U :=
  h.integral.lift.good_map_iff h.injective

theorem Projects.deg_comap (h : L.Projects M f) (V : Y.Cut) :
    L.deg (f.comap V) = L.deg f.ker + M.deg V :=
  h.integral.lift.deg_comap h.surjective_lift V

theorem Projects.good_comap (h : L.Projects M f) (V : Y.Cut) :
    L.Good (f.comap V) ↔ M.Good V :=
  h.integral.lift.good_comap_iff h.surjective

theorem Embeds.eq {L' : A.Form X} (h : L.Embeds M f) (h' : L'.Embeds M f) : L = L' :=
  eq_of_integral (h'.cancel_integral h.integral) (h.cancel_integral h'.integral)

theorem Projects.eq {M' : A.Form Y} (h : L.Projects M f) (h' : L.Projects M' f) : M = M' :=
  eq_of_integral (h.cancel_integral h'.integral) (h'.cancel_integral h.integral)

theorem Integral.strict_of_idem {e : X ⟶ₒ X} (h : L.Integral L e) (he : e.comp e = e) :
    L.IsStrict L e := by
  have hi : h.lift ∘ᵦ h.lift = h.lift := Bundle.Hom.ext_fiber he
  have proj : h.lift.obj.IsProj h.lift.obj.range := ⟨congrArg Bundle.Hom.obj hi, rfl⟩
  exact (strict_iff h.lift).mpr (h.lift.isStrict_of_exact (g := L.bundle.id - h.lift)
    proj.ker_one_sub.symm)

end Form

namespace Decor.Mark

variable {D : A.Decor} [D.Lawful]
variable {X Y Z : A.G.Obj} {x : D.Mark X} {y : D.Mark Y} {z : D.Mark Z}
variable {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}

theorem eq_of_embeds {x' : D.Mark X}
    (h : x.Allows y f) (i : x.form.Embeds y.form f)
    (h' : x'.Allows y f) (i' : x'.form.Embeds y.form f) : x = x' :=
  eq_of_allows (h'.cancel_mono i' h) (h.cancel_mono i h')

theorem eq_of_projects {y' : D.Mark Y}
    (h : x.Allows y f) (p : x.form.Projects y.form f)
    (h' : x.Allows y' f) (p' : x.form.Projects y'.form f) : y = y' :=
  eq_of_allows (h.cancel_epi p h') (h'.cancel_epi p' h)

theorem eq_of_allows_strict {x' : D.Mark X}
    (h : x.Allows x' X.id) (i : x.form.IsStrict x'.form X.id) : x = x' :=
  eq_of_embeds h ⟨i, injective_id⟩ (.id _) (.id _)

theorem eq_of_form_of_allows {x' : D.Mark X}
    (e : x.form = x'.form) (h : x.Allows x' X.id) : x = x' :=
  eq_of_allows_strict h (by rw [e]; exact .id _)

theorem form_strictMono : StrictMono (form : D.Mark X → A.Form X) :=
  fun _ _ h => lt_of_le_of_ne (form_mono h.le) fun e => h.ne (eq_of_form_of_allows e h.le)

/-! ## Transport -/

@[simp] theorem form_transport (x : D.Mark X) (e : X ≅ₒ Y) :
    (x.transport e).form = x.form.transport e :=
  (Form.transport_eq_iff.mpr
    ⟨(x.allows_transport e).integral, (x.transport_allows e).integral⟩).symm

theorem transport_eq_of_allows {e : X ≅ₒ Y}
    (h : x.Allows y e.hom) (i : x.form.IsStrict y.form e.hom) :
    x.transport e = y :=
  eq_of_form_of_allows ((form_transport ..).trans (Form.transport_eq_iff_strict.mpr i))
    ((transport_le_iff ..).mpr h)

/-! ## Kernel and cokernel decoration -/

theorem Allows.exists_ker (h : y.Allows z g) (s : y.form.IsStrict z.form g)
    (e : f.LExact g) :
    ∃ x : D.Mark X, x.Allows y f ∧ x.form.Embeds y.form f := by
  obtain ⟨d,hd,i⟩ := Lawful.ker h.good s
  let u := (f.subIso e.injective e.exact.range).symm
  refine ⟨(D.mark d).transport u, ?_⟩
  have hu : g.ker.incl.comp u.symm.hom = f := by
    unfold u; rw [Obj.Iso.symm_symm]; rfl
  rw [← hu]
  refine ⟨?_, ?_⟩
  · have hd' : (D.mark d).Allows y g.ker.incl := by simpa using hd.allows
    exact hd'.comp ((D.mark d).transport_allows u)
  · rw [form_transport, form_mark]
    exact i.comp (Form.embeds_transport_symm ..)

theorem Allows.exists_coker (h : x.Allows y f) (s : x.form.IsStrict y.form f)
    (e : f.RExact g) :
    ∃ z : D.Mark Z, y.Allows z g ∧ y.form.Projects z.form g := by
  obtain ⟨d,hd,p⟩ := Lawful.coker h.good s
  let u := g.quotIso e.surjective e.exact.range.symm
  refine ⟨(D.mark d).transport u, ?_⟩
  have hu : u.hom.comp f.range.proj = g :=
    Obj.Hom.ext (g.quotIso_proj e.surjective e.exact.range.symm)
  rw [← hu]
  refine ⟨?_, ?_⟩
  · have hd' : y.Allows (D.mark d) f.range.proj := by simpa using hd.allows
    exact ((D.mark d).allows_transport u).comp hd'
  · rw [form_transport, form_mark]
    exact (Form.projects_transport ..).comp p

theorem Allows.exists_retract {i : Y ⟶ₒ X} {p : X ⟶ₒ Y}
    (h : x.Allows x (i.comp p)) (e : p.comp i = Y.id) :
    ∃ y : D.Mark Y, y.Allows x i ∧ x.Allows y p := by
  have hc := (Allows.id x).sub h
  have he := Obj.Hom.IsProj.of_comp e
  obtain ⟨y,hy,k⟩ := hc.exists_ker (hc.integral.strict_of_idem he.one_sub.sq)
    (f := i) ⟨LeftInverse.injective (g := p) (DFunLike.congr_fun e), he.ker_one_sub.symm⟩
  exact ⟨y,hy,hy.cancel_mono k h⟩

end Decor.Mark

/-! ## No decorations -/

/-- Bare forms with no extra structure. -/
@[expose, reducible] def plain (A : AC) : A.Decor where
  Raw := A.Form
  form := fun L => L
  Good := Form.Integral

instance : A.plain.Lawful where
  integral h := h
  good_id := Form.Integral.id
  good_comp := Form.Integral.comp
  good_zero := Form.Integral.zero
  good_sub := Form.Integral.sub
  transport {_ _} L e := ⟨L.transport e, L.integral_transport e, L.integral_transport_symm e⟩
  zero X _ :=
    let i : (0 : A.Bundle).fiber ≅ₒ X :=
      ⟨0, ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩⟩
    ⟨(0 : A.Bundle).form.transport i⟩
  prod {X Y} L M := by
    change Form .. at L M
    refine ⟨(L.bundle ×ᵦ M.bundle).form, ?_, ?_, ?_, ?_⟩
    · have h := (L.bundle.fst M.bundle).formIntegral
      rw [L.bundle_form] at h; exact h
    · have h := (L.bundle.snd M.bundle).formIntegral
      rw [M.bundle_form] at h; exact h
    · have h := (L.bundle.inl M.bundle).formIntegral
      rw [L.bundle_form] at h; exact h
    · have h := (L.bundle.inr M.bundle).formIntegral
      rw [M.bundle_form] at h; exact h
  ker {X Y L M f} h _ := by
    change A.Form _ at L M
    change L.Integral M f at h
    have k : L.bundle.Good f.ker := h.lift.good_ker
    have e : (L.bundle.sub f.ker k).form.Embeds L.bundle.form f.ker.incl :=
      ⟨(L.bundle.incl f.ker k).form_strict_iff.mpr (L.bundle.isStrict_incl k),
        f.ker.incl_injective⟩
    rw [L.bundle_form] at e
    exact ⟨_, e.integral, e⟩
  coker {X Y L M f} h _ := by
    change A.Form _ at L M
    change L.Integral M f at h
    have k : M.bundle.Good f.range := h.lift.good_range
    have e : M.bundle.form.Projects (M.bundle.quot f.range k).form f.range.proj :=
      ⟨(M.bundle.proj f.range k).form_strict_iff.mpr (M.bundle.isStrict_proj k),
        f.range.proj_surjective⟩
    rw [M.bundle_form] at e
    exact ⟨_, e.integral, e⟩
  cancel_mono _ h := h.cancel_integral
  cancel_epi _ h := h.cancel_integral

variable {X Y : A.G.Obj}

@[simp] theorem plain_allows (x : A.plain.Mark X) (y : A.plain.Mark Y) (f : X ⟶ₒ Y) :
    x.Allows y f ↔ x.form.Integral y.form f := Iff.rfl

noncomputable section

def Form.mark (L : A.Form X) : A.plain.Mark X := A.plain.mark L

@[simp] theorem Form.form_mark (L : A.Form X) : L.mark.form = L :=
  A.plain.form_mark L

@[simp] theorem plain_mark_form (x : A.plain.Mark X) : x.form.mark = x := x.mark_raw

namespace Decor

@[expose] def forget (D : A.Decor) : D.Push A.plain where
  map x := x.form.mark

@[simp] theorem forget_map (D : A.Decor) (x : D.Mark X) :
    D.forget.map x = x.form.mark := rfl

instance (D : A.Decor) [D.Lawful] : D.forget.Lawful where
  map_allows h := by simpa using h.integral
  map_strict _ h := by simpa using h

end Decor
end
end OAI.NumberTheory.BSD.AC

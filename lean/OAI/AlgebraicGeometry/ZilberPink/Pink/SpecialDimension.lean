module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DefectTransfer

/-!
# Dimension formula for the smallest special through a point
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge
variable {G H : QGrp} (h : Hodge G)

/-- Negative MT Lie part. -/
abbrev tone := h.mumfordTate.skin ⊓ h.night

lemma tone_localize :
    h.localize.night.map h.mumfordTate.inc.d.toLinearMap = h.tone := by
  rw [tone,h.mumfordTate.skin_eq_range]
  exact h.localize.map_adj_part _ _ (fun _ => rfl) _

lemma tone_map (f : G.Hom H) (k : Hodge H) (e : ∀ t, k t = f (h t)) :
    h.tone.map f.d.toLinearMap = k.tone := by
  have l : (f.comp h.mumfordTate.inc).im = k.mumfordTate := h.pigment_push _ _ e
  rw [← h.tone_localize, ← Submodule.map_comp, ←
    (LinearMap.ext (h.mumfordTate.inc.d_comp f) :
      (f.comp h.mumfordTate.inc).d.toLinearMap = f.d.toLinearMap.comp _),
    tone, ← l,QGrp.Hom.skin_im]
  exact h.localize.map_adj_part _ _ e _

/-- Relative tone. -/
abbrev pitch (f : G.Hom H) := h.tone ⊓ LinearMap.ker f.d.toLinearMap

lemma finrank_pitch (f : G.Hom H) (k : Hodge H) (e : ∀ t, k t = f (h t)) :
    finrank ℂ k.tone + finrank ℂ (h.pitch f) = finrank ℂ h.tone := by
  have m := (f.d.toLinearMap.domRestrict h.tone).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,h.tone_map f k e,
    ← Submodule.finrank_map_subtype_eq h.tone,LinearMap.ker_domRestrict,
    Submodule.map_comap_subtype] at m
  exact m

end Hodge

namespace QuotientComponent
open PointedDomain
variable {s : System} {Y Z : Type} [Var Y] [Var Z]
    {p : QuotientComponent s Y} {q : QuotientComponent s Z} {n : PointedDomain}

lemma dim_dot (p : QuotientComponent s Y) (x) : dimZ (p.dot x) = finrank ℂ (p.m.h x).tone := by
  obtain ⟨n,f,h,e,rfl,k⟩ := p.dot_shoot x
  have a := f.map_black n.pt
  rw [e] at a
  rw [← k, dim_camp h n.pt, ← show _ = (p.m.h _).tone from a]
  exact (Submodule.equivMapOfInjective _ (f.φ.inj_d h.1) _).finrank_eq

lemma amp_singleton (p : QuotientComponent s Y) (x) :
    p.amp {p.π x} = finrank ℂ (p.m.h x).tone := by rw [amp_eq, ← p.dot_eq,dim_dot]

lemma Arrow.width_dot {f} (r : Arrow p q f) (x) :
    width f (p.dot x) = finrank ℂ ((p.m.h x).pitch r.hom.φ) := by
  rw [width,r.image_dot,dim_dot,dim_dot, ← (p.m.h x).finrank_pitch _ _ (r.hom.hue x),
    Nat.add_sub_cancel_left]

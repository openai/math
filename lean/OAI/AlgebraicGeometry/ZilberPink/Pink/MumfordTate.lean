module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeightRealityMap
import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumCentral

/-!
# MT groups of Hodge maps; smallest rational subgroups

Generalize OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum.Central.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G H : QGrp}

namespace Hodge
variable (h : Hodge G)

lemma ext_fun {h k : Hodge G} (e : ∀ t, h t = k t) : h = k :=
  Hodge.ext (MonoidHom.ext e)

lemma regular_rep : Regular h.rep := h.regular.subtype_val

lemma mem_mt (t) : (h t).val ∈ h.mt := OAI.NumberTheory.Transcendence.MixedTate.Jets.mem_mt h.rep t

lemma pigment_props : ZClosed (h.mt : Set (GL G.n ℂ)) ∧
    DefinedOver ℚ (h.mt : Set (GL G.n ℂ)) ∧ h.mt ≤ G.sub :=
  ⟨OAI.NumberTheory.Transcendence.MixedTate.Jets.closed_mt,OAI.NumberTheory.Transcendence.MixedTate.Jets.rational_mt,OAI.NumberTheory.Transcendence.MixedTate.Jets.mt_le G.closed G.rational (fun _ => (h _).property)⟩

/-- MT as rational subgroup. -/
abbrev mumfordTate : G.QSub where
  sub := h.mt
  closed := h.pigment_props.1
  rational := h.pigment_props.2.1
  le := h.pigment_props.2.2

lemma conn_pigment : h.mumfordTate.Conn :=
  OAI.NumberTheory.Transcendence.MixedTate.Jets.connected_mt h.regular_rep (map_one _)

lemma pigment_le (S : G.QSub) : h.mumfordTate ≤ S ↔ ∀ t, h t ∈ S.inside :=
  ⟨fun hle _ => hle (h.mem_mt _), fun hm =>
    (QSub.le_iff ..).mpr (OAI.NumberTheory.Transcendence.MixedTate.Jets.mt_le S.closed S.rational hm)⟩

lemma pigment_push (f : G.Hom H) (k : Hodge H) (e : ∀ t, k t = f (h t)) :
    f.push h.mumfordTate = k.mumfordTate := by
  have eq (T : H.QSub) : f.push h.mumfordTate ≤ T ↔ k.mumfordTate ≤ T := by
    rw [f.push_le,h.pigment_le,k.pigment_le]; simp only [e,f.mem_pull]
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

def into (S : G.QSub) (hle : h.mumfordTate ≤ S) : Hodge S.group where
  hom := h.rep.codRestrict _ ((h.pigment_le S).mp hle)
  regular := h.regular_rep.subtype_mk _

abbrev localize := h.into h.mumfordTate le_rfl

/-- Full MT in G. -/
def Rich : Prop := h.mumfordTate = ⊤

lemma rich_localize : h.localize.Rich := by
  let S := h.mumfordTate
  have e := h.localize.pigment_push S.inc h (fun _ => rfl)
  rw [Rich,← S.inc.pull_push S.injective h.localize.mumfordTate,e]
  exact top_unique (fun x _ => (S.inc.mem_pull ..).mpr x.property)

lemma Rich.push {h : Hodge G} (hr : h.Rich) (f : G.Hom H) (k : Hodge H)
    (e : ∀ t, k t = f (h t)) (hf : Function.Surjective f) :
    k.Rich := by
  rw [Rich,← h.pigment_push f k e,hr, f.push_top,f.im_top]; exact hf

end Hodge

namespace QGrp

abbrev Tor (G : QGrp) : Prop := IsTorus G.sub

lemma Hom.tor_im (f : G.Hom H) (ht : G.Tor) : f.im.group.Tor :=
  ht.range f.rep f.regular_rep

lemma Hom.tor (f : G.Hom H) (ht : G.Tor) (hf : Function.Surjective f) : H.Tor := by
  have := f.tor_im ht
  rw [f.im_top.mpr hf] at this
  exact this

lemma Hom.tor_of_im (f : G.Hom H) (hf : Function.Injective f) (ht : f.im.group.Tor) : G.Tor :=
  let ⟨j,e,_⟩ := f.toIm.inverse ⟨fun _ _ h => hf (congrArg f.im.inc.hom h), f.surj_toIm⟩
  j.tor ht (fun g => ⟨_,e g⟩)

def inner {g : G} (hg : g ∈ G.pts ℚ) : G.Hom G where
  hom := (MulAut.conj g).toMonoidHom
  regular := regular_mulAut_conj _
  gal σ x := by
    change g * _ * g⁻¹ = G.gal σ (g * x * g⁻¹)
    rw [G.gal_mul,G.gal_mul,G.gal_inv,mem_pts_iff.mp hg σ (.rat _)]

end QGrp

namespace Hodge

lemma toric_iff (h : Hodge G) : h.Toric ↔ h.mumfordTate.group.Tor := Iff.rfl

lemma Toric.push {h : Hodge G} (ht : h.Toric) (f : G.Hom H) (k : Hodge H)
    (e : ∀ t, k t = f (h t)) : k.Toric := by
  rw [k.toric_iff, ← h.pigment_push f k e]
  exact (f.comp h.mumfordTate.inc).tor_im ht

lemma toric_iff_inj (h : Hodge G) (f : G.Hom H) (k : Hodge H)
    (e : ∀ t, k t = f (h t)) (hf : Function.Injective f) : h.Toric ↔ k.Toric := by
  refine ⟨fun ht => ht.push f k e, ?_⟩
  rw [k.toric_iff, ← h.pigment_push f k e]
  exact (f.comp h.mumfordTate.inc).tor_of_im (hf.comp h.mumfordTate.injective)

lemma toric_iff_conj (h k : Hodge G) {g : G} (hg : g ∈ G.pts ℚ)
    (e : ∀ t, k t = g * h t * g⁻¹) : h.Toric ↔ k.Toric :=
  h.toric_iff_inj (inner hg) k e (MulAut.conj g).injective

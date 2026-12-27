module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.Represent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro.WebAlgebra

/-!
# Representability criterion and descent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function BSD Common Plate

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Web R} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
variable {b b' : R →+* ℂ}
variable {U : Type} [CommRing U]

namespace BSD.Plate.Web

namespace Descent

variable {f : R →+* S} {g : S →+* T} {hg : g.IsEtCover}
    (e : hg.web ≅ X.bc f)

def label (x : T →+* ℂ) : Σ b, X.F b :=
  ⟨_,e.hom.app (x.comp g) ⟨x,rfl⟩⟩

lemma label_eq {c : S →+* ℂ} (x : hg.web.F c) :
    label e x.1 = ⟨c.comp f,e.hom.app c x⟩ := by
  obtain ⟨x,rfl⟩ := x
  rfl

private lemma labels : Retro.Labels g (label e) := by
  suffices ∀ (c) (x y : hg.web.F c), label e x.1 = label e y.1 → x.1 = y.1 from
    fun x y h => this _ ⟨x,h⟩ ⟨y,rfl⟩
  intro c x y h
  rw [label_eq,label_eq] at h
  have hh := sigma_mk_injective h
  exact congrArg Subtype.val ((iso_bijective e c).1 hh)

lemma inv_label (c : S →+* ℂ) (v : X.F (c.comp f)) :
    label e (e.inv.app c v).1 = ⟨_,v⟩ := by
  rw [label_eq, show e.hom.app _ (e.inv.app c v) = v from hom_inv_app e.symm c v]

lemma sigma_cast (X : Web R) (h : b = b') (v : X.F b) :
    (⟨b', X.cast h v⟩ : Σ d, X.F d) = ⟨b,v⟩ := by subst_vars; rfl

private lemma switches (ht : Ardy T) (hf : f.Etale) :
    Retro.Switches f g (label e) := by
  intro U _ i j sq
  let s := hg.taut.map (e.hom.bc g)
  have w := sq.comm
  let s' : (hg.web.bc i).Section :=
    (Section.pull (X := X) (i := g.comp f) s j w.symm).map (e.inv.bc i)
  obtain ⟨d,hd,he⟩ := hg.bc_section_algebraic (ht.of_etale (sq.etale_ET hf)) i s'
  refine ⟨d, hd, fun x => ?_⟩
  rw [← he]
  exact (inv_label e _ _).trans (sigma_cast X (congrArg x.comp w.symm) (s.app (x.comp j)))

include e
private lemma descend_core (ht : Ardy T) (hf : f.Etale) (ff : f.FaithfullyFlat) :
    X.Representable := by
  obtain ⟨A,_,a,b,sq,h⟩ :=
    Retro.descend_labels hf ht (labels e) (switches e ht hf)
  have ha := hg.descend ff sq
  let u := e.symm ≪≫ ha.webPushout sq
  have cov := ff.lift_point (K := ℂ) hf.smooth_ET.finiteType_ET
  have glue : ∃ v : X ⟶ ha.web, v.bc f = u.hom := by
    apply glueOne f hf cov
    intro c d w x
    rw [ha.web_cast]
    let y := e.inv.app c x
    let z := e.inv.app d (X.cast w x)
    apply Subtype.ext
    apply h y.1 z.1
    · rw [← RingHom.comp_assoc,y.2,← RingHom.comp_assoc,z.2,w]
    · exact (inv_label e c x).trans
        ((sigma_cast X w x).symm.trans (inv_label e d _).symm)
  obtain ⟨v,hv⟩ := glue
  refine ⟨_,_,_,ha,⟨v.iso (fun b => ?_)⟩⟩
  obtain ⟨c,rfl⟩ := cov b
  change Bijective ((v.bc f).app c)
  rw [hv]
  exact iso_bijective u c

end Descent

/-- Étale descent for representability. -/
theorem Representable.descend (hr : Ardy R) {f : R →+* S} (hf : f.Etale)
    (ff : f.FaithfullyFlat) (h : (X.bc f).Representable) : X.Representable := by
  obtain ⟨_,_,_,hg,⟨e⟩⟩ := h
  exact Descent.descend_core e.symm ((hr.of_etale hf).of_etale hg.etale) hf ff

/-- Main criterion. At points valued in a fixed algebraically closed field,
over a fixed embedding of the ground field, suppose fibers are finite and
every member extends as a web-section on some étale neighborhood. -/
theorem representable_of_goodAt_ac {k : Type} [Field k]
    {a : k →+* R} (ha : a.Smooth) (σ : k →+* Ω) (τ : Ω →+* ℂ)
    (h : ∀ x : R →+* Ω, x.comp a = σ → X.GoodAt (τ.comp x)) :
    X.Representable := by
  have hr : Ardy R := .of_embedding (τ.comp σ) a ha
  obtain ⟨S,_,_,hf,ff,J,_,v,hv⟩ := embedding_of_goodAt ha σ τ h
  exact .descend hr hf ff ((representable_const S J).of_injective (hr.of_etale hf) v hv)

theorem representable_of_goodAt (hr : Ardy R) (h : ∀ b, X.GoodAt b) :
    X.Representable := by
  obtain ⟨σ,_,ha⟩ := hr
  exact representable_of_goodAt_ac ha σ (.id ℂ) (fun _ _ => h _)

theorem representable_iff_goodAt (hr : Ardy R) :
    X.Representable ↔ ∀ b, X.GoodAt b :=
  ⟨Representable.goodAt, representable_of_goodAt hr⟩

theorem Representable.of_surjective (h : X.Representable) (hr : Ardy R)
    (u : X ⟶ Y) (hu : ∀ b, Surjective (u.app b)) :
    Y.Representable :=
  representable_of_goodAt hr (fun b => (h.goodAt b).of_surjective u (hu b))

theorem representable_pi (hr : Ardy R) {I : Type} [Finite I] {W : I → Web R}
    (h : ∀ i, (W i).Representable) : (pi W).Representable :=
  representable_of_goodAt hr (fun b => .pi (fun i => (h i).goodAt b))

theorem Representable.prod (hx : X.Representable) (hy : Y.Representable)
    (hr : Ardy R) : (prod X Y).Representable :=
  representable_of_goodAt hr (fun b => .prod (hx.goodAt b) (hy.goodAt b))

end BSD.Plate.Web

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.PuncturedPlane
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor
import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
Taylor coordinates for punctured planes.
Adaptations of HodgeBounds.Jet.MetricFlow, Slide.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Plane

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
  {G : Type} [Group G] {F : Torsor P.A G}

open PowerSeries
variable {R S : Type} [CommRing R] [CommRing S]

structure Lit (σ : E →+* R) (x y : R) (f : F →+* R) : Prop where
  fk (a) : f (algebraMap _ _ (P.k a)) = σ a
  fs : f (algebraMap _ _ P.s) = x
  fw : f (algebraMap _ _ P.w) = y

lemma lit (f : F →+* R) :
    Lit ((f.comp (algebraMap P.A F)).comp P.k) (f (algebraMap _ _ P.s))
      (f (algebraMap _ _ P.w)) f := ⟨fun _ => rfl,rfl,rfl⟩

variable {σ : E →+* R} {x y : R} {f g : F →+* R}

lemma Lit.base (h : Lit σ x y f) (h' : Lit σ x y g) :
    f.comp (algebraMap P.A F) = g.comp (algebraMap P.A F) :=
  P.ext (fun a => (h.fk a).trans (h'.fk a).symm)
    (h.fs.trans h'.fs.symm) (h.fw.trans h'.fw.symm)

lemma Lit.map (h : Lit σ x y f) (j : R →+* S) :
    Lit (j.comp σ) (j x) (j y) (j.comp f) :=
  ⟨fun a => congrArg j (h.fk a),congrArg j h.fs,congrArg j h.fw⟩

lemma Lit.push (h : Lit σ x y f) (a : G) :
    Lit σ x y (F.push a f) := by
  constructor <;> simp [Torsor.push_apply,h.fk,h.fs,h.fw]

lemma series_exists (h : Lit σ x y f) :
    ∃ t : F →+* R⟦X⟧,
      Lit (C.comp σ) (C x) (C y + X) t ∧ constantCoeff.comp t = f := by
  let b := f.comp (algebraMap P.A F)
  have q := P.value_map b
  rw [show b.comp P.k = σ from RingHom.ext h.fk,show b P.s = x from h.fs,
    show b P.w = y from h.fw] at q
  let e := P.pt (C.comp σ) (C x) (C y + X) (by
    rw [isUnit_iff_constantCoeff,map_value,
      show constantCoeff.comp (C.comp σ) = σ from RingHom.ext (by simp)]
    simpa)
  have be : constantCoeff.comp e = f.comp (algebraMap P.A F) :=
    P.ext (by simp [e,pt_k,h.fk]) (by simp [e,pt_s,h.fs]) (by simp [e,pt_w,h.fw])
  obtain ⟨t,k,a⟩ := Curves.Taylor.exists_lift e f (RingHom.congr_fun be)
  exact ⟨t,⟨fun _ => (k _).trans (pt_k ..),(k _).trans (pt_s ..),(k _).trans (pt_w ..)⟩,
    RingHom.ext a⟩

def slide (f : F →+* R) := (series_exists (lit f)).choose

lemma Lit.slides (h : Lit σ x y f) :
    Lit (C.comp σ) (C x) (C y + X) (slide f) := by
  rw [← h.fs,← h.fw,
    ← show (f.comp (algebraMap P.A F)).comp P.k = σ from RingHom.ext h.fk]
  exact (series_exists (lit f)).choose_spec.1

lemma center_slide (f : F →+* R) (a) : constantCoeff (slide f a) = f a :=
  RingHom.congr_fun (series_exists (lit f)).choose_spec.2 a

lemma Lit.identify (h : Lit σ x y f) {t}
    (j : Lit (C.comp σ) (C x) (C y + X) t)
    (k : ∀ a, constantCoeff (t a) = f a) :
    slide f = t :=
  Curves.Taylor.ext P.A (RingHom.congr_fun (h.slides.base j))
    (fun a => (center_slide _ a).trans (k a).symm)

lemma slide_push (f : F →+* R) (a : G) :
    slide (F.push a f) = F.push a (slide f) :=
  ((lit f).push a).identify ((lit f).slides.push a) fun _ => center_slide ..

lemma slide_map (f : F →+* R) (j : R →+* S) :
    slide (j.comp f) = (map j).comp (slide f) := by
  refine ((lit f).map j).identify ?_ (fun a => ?_)
  · have h := (lit f).slides.map (map j)
    simp only [map_add,map_C,map_X,← RingHom.comp_assoc,
      show (map j).comp C = C.comp j by ext; simp] at *
    exact h
  · rw [RingHom.comp_apply,← coeff_zero_eq_constantCoeff_apply,coeff_map,
      coeff_zero_eq_constantCoeff_apply,center_slide]
    rfl

lemma slide_coeff (f : F →+* R) (a) (n) :
    coeff n (slide f a) = f (coeff n (slide (RingHom.id F) a)) := by
  rw [← show f.comp (RingHom.id _) = f from rfl,slide_map,RingHom.comp_apply,coeff_map]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.Transport.Plane

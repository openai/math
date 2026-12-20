module
public import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
Point helpers for use with the Segre embedding into relative projective space.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open PSpace

variable {σ τ R : Type} [CommRing R] {X Y Z : Scheme.{0}}

def joinP (p : X ⟶ PSpace σ) (q : X ⟶ PSpace τ) : X ⟶ PSpace (σ × τ) :=
  prod.lift p q ≫ segre σ τ

def joinPt (p : (PSpace σ).pt R) (q : (PSpace τ).pt R) :
    (PSpace (σ × τ)).pt R := ⟨joinP p.hom q.hom⟩

lemma pt_joinP (p : X ⟶ PSpace σ) (q : X ⟶ PSpace τ) (x : X.pt R) :
    (joinP p q).pt x = joinPt (p.pt x) (q.pt x) :=
  Scheme.pt.ext (by
    change _ ≫ _ ≫ _ = _
    rw [← Category.assoc, prod.comp_lift]
    rfl)

lemma joinPt_injective : Function.Injective2 (joinPt (σ := σ) (τ := τ) (R := R)) := by
  intro p p' q q' e
  have := segre_mono σ τ
  have h := (cancel_mono (segre σ τ)).mp (congrArg Scheme.pt.hom e)
  exact ⟨Scheme.pt.ext (by simpa only [prod.lift_fst] using h =≫ prod.fst),
    Scheme.pt.ext (by simpa only [prod.lift_snd] using h =≫ prod.snd)⟩

lemma prod_mono (f : X ⟶ Y) (g : X ⟶ Z) :
    Mono (prod.lift f g) ↔
    ∀ {R : Type} [CommRing R] {x y : X.pt R},
      f.pt x = f.pt y → g.pt x = g.pt y → x = y := by
  constructor
  · intro h _ _ x y a b
    apply Scheme.pt.ext
    rw [← cancel_mono (prod.lift f g), prod.comp_lift, prod.comp_lift]
    exact congrArg₂ _ (congrArg Scheme.pt.hom a) (congrArg Scheme.pt.hom b)
  · intro h
    refine Scheme.Hom.mono_of_pt _ fun e => ?_
    apply h
    · simpa only [← Scheme.pt.pt_comp,prod.lift_fst] using congrArg (Scheme.Hom.pt prod.fst) e
    · simpa only [← Scheme.pt.pt_comp,prod.lift_snd] using congrArg (Scheme.Hom.pt prod.snd) e

lemma closed_of_mono (π : X ⟶ Y) [IsProper π] [Finite σ] (p : X ⟶ PSpace σ)
    (m : Mono (prod.lift π p)) :
    IsClosedImmersion (prod.lift π p) := by
  rw [IsClosedImmersion.iff_isProper_and_mono, ← IsProper.comp_iff (g := prod.fst),
    prod.lift_fst]
  exact ⟨inferInstance,m⟩

open SFT (fst snd)
variable {D : SFT X}

def twin (p : D.X ⟶ PSpace σ) : (D.prod D).X ⟶ PSpace (σ × σ) :=
  joinP ((fst _ _).hom ≫ p) ((snd _ _).hom ≫ p)

lemma pt_twin (p : D.X ⟶ PSpace σ) (x : (D.prod D).X.pt R) :
    (twin p).pt x =
      joinPt (p.pt ((fst _ _).hom.pt x)) (p.pt ((snd _ _).hom.pt x)) := by
  simp [twin,pt_joinP]

lemma closed_twin [Finite σ] (p : D.X ⟶ PSpace σ) [IsClosedImmersion (prod.lift D.π p)] :
    IsClosedImmersion (prod.lift (D.prod D).π (twin p)) := by
  have : IsProper D.π := by
    rw [← prod.lift_fst D.π p]
    infer_instance
  have : IsProper (D.prod D).π := by
    have : IsProper (fst D D).hom :=
      MorphismProperty.of_isPullback (SFT.prod_pb D D).flip inferInstance
    rw [← (fst D D).over]
    infer_instance
  apply closed_of_mono
  rw [prod_mono]
  intro _ _ x y h e
  rw [pt_twin,pt_twin] at e
  obtain ⟨a,b⟩ := joinPt_injective e
  exact (SFT.prod_pb D D).pt_ext
    ((prod_mono D.π p).mp inferInstance (by rwa [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,
      SFT.Hom.over]) a)
    ((prod_mono D.π p).mp inferInstance (by rwa [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,
      SFT.Hom.over]) b)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

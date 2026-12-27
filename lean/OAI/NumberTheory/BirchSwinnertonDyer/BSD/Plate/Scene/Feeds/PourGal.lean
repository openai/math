module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.One
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalAlt

/-!
# Coefficient and Galois action wrappers on push
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
open Sing CategoryTheory AlgebraicGeometry
open scoped Common.Analytic

section Inflate

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
variable {A : Scene X} {B : Scene E} {t : ℕ} {e : E} {f : X → E}
variable (h : A.Feeds B t e f) (K : Type) [Field K] [CharZero K]

theorem inflate_pourL (x) :
    inflate E K ((h.pourL ℚ).baseChange K x) =
      h.pourL K (inflate X K x) :=
  inflate_linear K _ _ (fun z => (h.pour_bCoeff _ z).symm) x

theorem inflateN_pourOne (x) :
    inflateN E K 1 ((h.pourOne ℚ).baseChange K x) =
      h.pourOne K (inflate X K x) := by
  rw [h.pourOne_eq, h.pourOne_eq, LinearMap.baseChange_comp, LinearMap.comp_apply,
    ← proj_inflate, h.inflate_pourL]
  rfl

end Inflate

variable {k : Type} [Field k]
variable {X E : QP k} {f : X ⟶ E} {t : ℕ}

section GalAt

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
variable (r : k →+* Ω) (σ τ : Ω →+* ℂ)
variable {a b : k →+* ℂ} {e : E.space.pt a} {e' : E.space.pt b}

theorem galAt_pour (ha : σ.comp r = a) (hb : τ.comp r = b)
    (h : (X.scene a).Feeds (E.scene a) t e (f.pt a))
    (h' : (X.scene b).Feeds (E.scene b) t e' (f.pt b))
    (proj : E.Proj) (e₀ : E.space.pt (.id k))
    (he : E.space.map a rfl e₀ = e) (he' : E.space.map b rfl e₀ = e')
    {A : Type} [CommRing A] [GalTag A] (x : Betti (X.space.pt a) A) :
    E.galAt A r σ τ ha hb (h.pour A x) =
      (cycl A (swapGal σ τ)).val ^ t • h'.pour A (X.galAt A r σ τ ha hb x) := by
  subst a b
  exact h.gal_pour h' proj e₀ he he' x

end GalAt

variable {b : k →+* Qbar} {e : E.space.pt (arch b)}

theorem gact_pour
    (h : (X.scene (arch b)).Feeds (E.scene (arch b)) t e (f.pt (arch b)))
    (proj : E.Proj) (e₀ : E.space.pt (.id k)) (he : E.space.map (arch b) rfl e₀ = e)
    {g : GalAbs ℚ} (hg : g ∈ fixer b)
    {A : Type} [CommRing A] [GalTag A] (x : Betti (X.space.pt (arch b)) A) :
    E.gact b A g (h.pour A x) =
      (cycl A g).val ^ t • h.pour A (X.gact b A g x) := by
  have geq : swapGal qbarComplex.toRingHom (arch g.toAlgHom.toRingHom) = g :=
    swapGal_qbar g
  rw [← X.galAt_eq_gact _ _ hg, ← E.galAt_eq_gact _ _ hg,
    h.galAt_pour _ _ _ _ _ h proj e₀ he he, geq]

theorem gact_pourOne
    (h : (X.scene (arch b)).Feeds (E.scene (arch b)) t e (f.pt (arch b)))
    (proj : E.Proj) (e₀ : E.space.pt (.id k)) (he : E.space.map (arch b) rfl e₀ = e)
    {g : GalAbs ℚ} (hg : g ∈ fixer b)
    {A : Type} [CommRing A] [GalTag A] (x : Betti (X.space.pt (arch b)) A) :
    (E.gact b A g).slice 1 (h.pourOne A x) =
      (cycl A g).val ^ t • h.pourOne A (X.gact b A g x) :=
  Subtype.ext (h.gact_pour proj e₀ he hg x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds

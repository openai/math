module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.GKit.Grades

/-!
# Base change of geometric cords

A diagram can be base changed, and its rational systems then agree via
the natural mesh map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Dia
open Mesh

namespace Iso

variable {D E : Dia TopCat.{0}} (e : D.Iso E)

/-- Betti isomorphism on rational spaces (contravariant). -/
@[instance_reducible] def ribbon : E.B ℚ ≃ₗ[ℚ] D.B ℚ :=
  _root_.LinearEquiv.ofLinearMap (e.hom.B ℚ).overQ (e.inv.B ℚ).overQ
    (LinearMap.ext (e.ev_hom_inv _)) (LinearMap.ext (e.ev_inv_hom _))

@[instance_reducible] def ribbonN (n : ℤ) :
    (E.B ℚ).slice n ≃ₗ[ℚ] (D.B ℚ).slice n :=
  _root_.LinearEquiv.ofLinearMap ((e.hom.B ℚ).sliceQ n) ((e.inv.B ℚ).sliceQ n)
    (LinearMap.ext fun x => Subtype.ext (e.ev_hom_inv (Sing ℚ) x.val))
    (LinearMap.ext fun x => Subtype.ext (e.ev_inv_hom (Sing ℚ) x.val))

theorem ribbon_apply (x) : e.ribbon x = e.hom.B ℚ x := rfl

theorem ribbon_symm_apply (x) : e.ribbon.symm x = e.inv.B ℚ x := rfl

@[simp] theorem coe_ribbonN (n x) :
    (e.ribbonN n x : D.B ℚ) = e.ribbon x := rfl

end Iso

theorem Iso.ribbon_refl (D : Dia TopCat.{0}) :
    (Iso.refl D).ribbon = LinearEquiv.refl _ _ := by
  ext x : 1
  change D.id.ev (Sing ℚ) x = x
  simp

variable {R S V W : Type} [CommRing R] [CommRing S]
variable (D : Dia (QP R)) (φ : R →+* S)

/-- Canonical comparison of spaces across base change (`ptTransport`). -/
abbrev seam {r s} (h : r.comp φ = s) :
    ((D.bc φ).pt (arch r)).Iso (D.pt (arch s)) :=
  D.ptTransport (congrArg arch h)

theorem seam_rfl (r) :
    D.seam φ (r := r) rfl = Iso.refl _ :=
  ptTransport_rfl D (arch (r.comp φ))

section

variable {r r' : S →+* Qbar} {s s' : R →+* Qbar}
  (h : r.comp φ = s) (h' : r'.comp φ = s')
  {g : GalAbs ℚ} {k : ℂˣ} (a : Actor g k)
  (hr : (placeAlg g).comp r = r') (hs : (placeAlg g).comp s = s')

theorem cross_seam (x) :
    (D.seam φ h').hom.B ℂ (a.cross hs D x) =
      a.cross hr (D.bc φ) ((D.seam φ h).hom.B ℂ x) := by
  subst s s' r'
  rw [seam_rfl, seam_rfl]
  simp only [Iso.refl, Hom.B, Hom.ev_id]
  rw [Actor.cross_bc]
  rfl

private theorem inflate_ribbon {D E : Dia TopCat.{0}} (e : D.Iso E) (x) :
    D.inflate ℂ (e.ribbon.toLinearMap.baseChange _ x) =
      e.hom.B _ (E.inflate _ x) :=
  inflate_B _ _ _

end

variable (b : V → S →+* Qbar) (c : W → R →+* Qbar) (j : V → W)
  (h : ∀ v, (b v).comp φ = c (j v))

/-- Base change for the total cord. -/
theorem cord_along :
    ((D.cord c).restrict (along b c φ j h)).Over ((D.bc φ).cord b)
      (fun v => (D.seam φ (h v)).ribbon) := by
  refine ⟨fun {v w} e x => ?_⟩
  apply inflate_injective
  let e' : Arrow c (j v) (j w) := (along b c φ j h).edge e
  change (((D.bc φ).pt _).inflate ℂ) (((D.seam φ _).ribbon.toLinearMap.baseChange ℂ)
    ((D.cord c).fly e' x)) = _
  erw [inflate_ribbon, fly_cord, fly_cord, inflate_ribbon]
  exact cross_seam ..

/-- Base change in a given degree. -/
theorem cordN_along (n) :
    ((D.cordN c n).restrict (along b c φ j h)).Over ((D.bc φ).cordN b n)
      (fun v => (D.seam φ (h v)).ribbonN n) :=
  ((D.cordKit c).restrict (along b c φ j h)).sliceQ ((D.bc φ).cordKit b)
    (fun v => (D.seam φ (h v)).hom.B ℚ) (D.cord_along φ b c j h) n

end BSD.Plate.Dia
namespace BSD.Plate
open Mesh

variable {R S V W : Type} [CommRing R] [CommRing S]
variable (φ : R →+* S) (b : V → S →+* Qbar)

abbrev Mesh.preplace : V → R →+* Qbar :=
  fun v => (b v).comp φ

abbrev Mesh.alongPre : (geo b).Map (geo (preplace φ b)) :=
  along b (preplace φ b) φ id (fun _ => rfl)

namespace Cord.GKit

variable {G : Mesh} {A : G.V → DG} [∀ v, Module ℚ (A v)] [∀ v, (A v).Linear ℚ]

structure Same (X Y : GKit G A) : Prop where
  total : X.total.Over Y.total (fun _ => .refl _ _)

variable {X Y : GKit G A}

theorem Same.degree (h : X.Same Y) (n) :
    (X.atDegree n).Over (Y.atDegree n) (fun _ => .refl _ _) :=
  X.sliceId Y h.total n

end Cord.GKit

namespace Dia

private theorem same_from_iso {G : Mesh} (T : G.V → Dia TopCat.{0})
    (X Y : Cord.GKit G (fun v => (T v).B ℚ))
    (e : ∀ v, (T v).Iso (T v)) (he : ∀ v, e v = Iso.refl _)
    (ho : X.total.Over Y.total (fun v => (e v).ribbon)) :
    X.Same Y :=
  ⟨ho.congr (fun v => by dsimp only; rw [he, Iso.ribbon_refl])⟩

theorem cord_bc (D : Dia (QP R)) :
    ((D.cordKit (preplace φ b)).restrict (alongPre φ b)).Same ((D.bc φ).cordKit b) :=
  without_expected_type same_from_iso (G := geo b) (fun v => (D.bc φ).pt (arch (b v)))
    ((D.cordKit (preplace φ b)).restrict (alongPre φ b)) ((D.bc φ).cordKit b)
    (fun v => D.seam φ (r := b v) rfl) (fun _ => D.seam_rfl _ _)
    (D.cord_along φ b (preplace φ b) (fun v => v) (fun _ => rfl))

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer

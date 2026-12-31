module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Maps
public import Mathlib.RingTheory.RingHom.Unramified
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.EtaleCoords

/-! # Changing the base in forms along an unramified map -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    {σ : R →+* S} {g : S →+* A}

lemma D_zero (hσ : σ.FormallyUnramified) (a : S) : D σ a = 0 := by
  let := σ.toAlgebra
  have : Algebra.FormallyUnramified R S := hσ
  obtain ⟨L,hL⟩ := lift_deriv (R:=R) _ (D_mul σ) (D_const σ)
  rw [← hL, Subsingleton.elim (KaehlerDifferential.D R S a) 0, map_zero]

lemma Allows.of_unramified (hσ : σ.FormallyUnramified) :
    Allows g (g.comp σ) (RingHom.id _) := by
  intro a
  have h : Allows σ (g.comp σ) g := .of_comm (RingHom.id R) _ (fun _ => rfl)
  rw [RingHom.id_apply, ← map_D _ h, D_zero hσ, map_zero]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

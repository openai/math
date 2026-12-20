module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Defs
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Henselian
import OAI.NumberTheory.Transcendence.Henselian.SmoothAlgebra
public import Mathlib.RingTheory.RingHom.Smooth

/-!
# Smooth affine lifting over weakly complete rings
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {p : ℕ} {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

lemma WC.smooth_lift (h : WC p R) (φ : R →+* S) (sur : Surjective φ)
    (ker : RingHom.ker φ ≤ (powerIdeal p R).radical)
    (f : A →+* B) (sm : f.Smooth)
    (i : A →+* R) (j : B →+* S) (e : φ.comp i = j.comp f) :
    ∃ x : B →+* R, x.comp f = i ∧ φ.comp x = j := by
  let := f.toAlgebra
  let := i.toAlgebra
  have : Algebra.Smooth A B := sm
  have := h.henselian
  have := OAI.NumberTheory.Transcendence.Henselian.of_le_radical _ _ ker

  let q := RingHom.quotientKerEquivOfSurjective sur
  let y : B →ₐ[A] R ⧸ RingHom.ker φ :=
    ⟨q.symm.toRingHom.comp j, fun a =>
      q.injective ((q.apply_symm_apply _).trans (DFunLike.congr_fun e a).symm)⟩
  obtain ⟨x,hx⟩ := OAI.NumberTheory.Transcendence.Henselian.smooth_lift _ y
  exact ⟨x.toRingHom,RingHom.ext x.commutes,RingHom.ext fun b =>
    (congrArg q (hx b)).trans (q.apply_symm_apply _)⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

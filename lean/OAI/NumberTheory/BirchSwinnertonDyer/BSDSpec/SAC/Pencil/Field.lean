module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil.Transition
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-! Jet vanishing descends. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

open Ordinary

namespace Pencil

variable {P : Pencil}

open AlgebraicGeometry

lemma rational_finite (x : P.Point) :
    ∃ s : Finset Qbar, ∀ (F : FieldOfWork), (↑s : Set Qbar) ⊆ F.K → rational F x := by
  have : IsProper P.model.obj.hom := P.proper
  obtain ⟨T,_,a,y,i,h,rfl,hopen⟩ := Common.Sch.exists_factor_point
    (X := P.curve.toSch) P.model x
  have ft := Common.Sch.point_finiteType (X := P.curve.toSch) P.model y
  let := (a.comp (algebraMap ℚ P.K)).toAlgebra
  have : Algebra.FiniteType ℚ T :=
    ft.comp (RingHom.finiteType_algebraMap.mpr (by infer_instance))
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℚ) (A := T)
  classical
  refine ⟨s.image i, fun F hf => ?_⟩
  let j : T →ₐ[ℚ] Qbar := ⟨i,by simp⟩
  have : (⊤ : Subalgebra ℚ T) ≤ F.K.toSubalgebra.comap j :=
    hs ▸ Algebra.adjoin_le (fun _ hx => hf (Finset.mem_image_of_mem _ hx))
  let k : T →+* F := (j.codRestrict F.K.toSubalgebra (fun _ => this trivial)).toRingHom
  exact ⟨k.comp a,h,P.map k rfl y,P.curve.map_map k rfl _ h y⟩


variable {x : P.Point} {F : FieldOfWork}

lemma rational_fixed (hx : rational F x) (σ : Qbar →+* Qbar)
    (hσ : ∀ z ∈ F.K, σ z = z) :
    ∃ h, P.map σ h x = x := by
  obtain ⟨f,h,y,rfl⟩ := hx
  have hg : σ.comp P.j = P.j := by
    rw [← h]
    exact RingHom.ext (fun x => hσ _ (f x).prop)
  exact ⟨hg,P.curve.map_map_eq (hi := h) (hj := hg) (hij := h)
    (RingHom.ext (fun z : F => hσ _ z.prop)) y⟩

open scoped PowerSeries
open PowerSeries

lemma vanish_galois {G : P.Splitting}
    (hg : G.Over F.K) (hx : rational F x) {r d} {b : G.Mon d → Qbar}
    (hb : P.Vanishes G x r b)
    (σ : Gal(Qbar/ℚ)) (hσ : ∀ z ∈ F.K, σ z = z) :
    P.Vanishes G x r (σ ∘ b) := by
  let τ := σ.symm.toAlgHom.toRingHom
  have hτ : ∀ z ∈ F.K, τ z = z := fun z hz =>
    (congrArg τ (hσ z hz).symm).trans (σ.symm_apply_apply _)
  obtain ⟨hs,hx⟩ := rational_fixed hx τ hτ
  let i := PowerSeries.map τ
  have e₀ (z) : i (C z) = C (τ z) := map_C ..
  have hi : i.comp P.arcs = P.arcs :=
    RingHom.ext fun z => (e₀ (P.j z)).trans (congrArg C (DFunLike.congr_fun hs z))
  intro u hu
  obtain ⟨v,he,hv⟩ := P.frameOver i hi u
  have hc : constantCoeff.comp i = τ.comp constantCoeff := by
    ext z
    simpa only [coeff_zero_eq_constantCoeff_apply] using! coeff_map τ 0 z
  have center : P.center v = x := by
    unfold Pencil.center
    rw [← he,← hx, ← hu, Pencil.center]
    have e : constantCoeff.comp P.arcs = P.j := by ext; simp [arcs]
    exact (P.curve.map_map_eq (hi := hi) (hj := e) hc u.x).trans
      (P.curve.map_map _ e _ hs u.x).symm
  have hvb := hb v center
  have hn := G.toGenerators.natural hg C C i
    (fun z hz => (e₀ _).trans (congrArg C (hτ z hz))) hi u v he 1 (by simpa only [Units.val_one,one_mul]) (C ∘ (σ ∘ b))
  have eq : i ∘ C ∘ σ ∘ b = C ∘ b :=
    funext fun m => (e₀ _).trans (congrArg C (σ.symm_apply_apply (b m)))
  rw [eq,Units.val_one,one_pow,one_mul] at hn
  rw [hn] at hvb
  refine nat_le_order _ _ fun n h => ?_
  apply τ.injective
  rw [map_zero, ← coeff_map]
  exact coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast h) hvb)


end Pencil
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Chart
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Connectedness

/-!
# Geometric connectedness of deformation chart
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} (W : AffineChart E) (z : ι → W.A) (b : Finset ι) (rate : ι → ℕ)

open Transport

variable {W z} [Finite ι]

lemma Charted.prod_ne (h : Charted E z) : ∏ i ∈ b, z i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ e
  obtain ⟨p,hp⟩ := (h.dense i).nonempty
  exact hp (by rw [e,map_zero])

lemma Charted.delta (h : Charted E z) : Nonempty (Delta W z b rate) := by
  obtain ⟨A,_,_,⟨d⟩⟩ := h.deltaCore b rate
  have : ∃ p : W.Pt, p (∏ i ∈ b, z i) ≠ 0 := by
    by_contra! k
    exact h.prod_ne b (ext_hall W.H fun p => by rw [map_zero]; exact k p)
  obtain ⟨p,hp⟩ := this
  rw [map_prod, Finset.prod_ne_zero_iff] at hp
  obtain ⟨f,_,e,_⟩ := d.lift (Sol.equivAlgHom p) 1 (p ∘ z) (by simp)
    (fun i m => isUnit_iff_ne_zero.mpr (hp i m))

  have := d.chart.smooth
  have c : ConnectedSpace (Sol (algebraMap E ℂ) A) := by
    have : _root_.AlgebraicGeometry.Smooth (model (W.Pt × ℂ)).π := smooth_prod inferInstance smooth_complex
    refine d.chart.connect (Y := W.Pt × ℂ) none (Sol.equivAlgHom.symm f)
      (fun y => ?_) (fun p => (p.comp d.v, p d.t))
      (fun X _ a m => (into_hall W.H (fun _ => m _)).prodMk (m _)) ?_
    · let := Fintype.ofFinite ι
      simpa [Nat.card_eq_fintype_card] using
        (h.dim y.1).prod (Analytic.pureDim_model ℂ y.2)
    · intro a ha a' _ eq
      exact Sol.equivAlgHom.injective (d.exterior _ _
        (DFunLike.congr_fun (congrArg Prod.fst eq))
        (congrArg Prod.snd eq) (isUnit_iff_ne_zero.mpr ha))
  let R := house A c
  have ne : d.t ≠ 0 := by intro h; rw [h,map_zero] at e; exact zero_ne_one e
  obtain ⟨a⟩ := AffineChart.away (X := R) ne
  exact ⟨⟨R,d,h,a⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi

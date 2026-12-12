module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.FieldData
public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.Persistence
public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.AdelicCosts

/-!
A single adelic cap covering the stitched scalar data.
It gives the adelic and archimedean persistence for FieldBounds.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.PuiseuxBounds HodgeBounds.CompositeHeights
open Arith Port
open VolumeComparison.Puiseux

open MvPolynomial Real

abbrev scalar (O : VariationTuple) (d : ℕ) (x : ℂ) := ExpressionDepth (inventory O d) (reach d) x

structure Covers (O : VariationTuple) (d : ℕ) (a : AdelicCost) : Prop where
  lit : lamp ≤ a
  paid (x : qbar) : scalar O d (algebraMap qbar ℂ x) → petal x ≤ a ∧ petal x⁻¹ ≤ a

abbrev brace (d : ℕ) (a : AdelicCost) := stitchRate (reach d) • a

variable {O : VariationTuple} {d : ℕ} {a : AdelicCost} (f : Covers O d a)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {I : Type} {p : MvPolynomial I E}
  (cost : ExpressionDepth (fabric (pegs O E d) I) (reach d) p)
  (u : I → E) (base : ∀ i, u i ∈ pegs O E d) (ne : eval u p ≠ 0)

abbrev send (v : Town) : E →+* completedAt v.base := v.cHom.comp (inclusion E)

theorem send_perch (φ : Move) : send (E := E) (perch φ) = field φ := by
  unfold send perch arch
  rw [Emb.cHom_ofCompleted]
  rfl

include f
section
include cost base ne

theorem Covers.safe (v : Town) (z : I → completedAt v.base)
    (close : ∀ i, ‖z i - send v (u i)‖ < exp (-brace d a v)) :
    exp (-brace d a v) ≤ ‖eval₂Hom (send v) z p‖ := by
  refine persist primed _ ((lamp_eq _).symm.trans_le (f.lit v)) ?_ le_rfl cost u base ne z close
  intro x hx
  obtain ⟨h,k⟩ := f.paid (inclusion E x) (hx.map (algebraMap E ℂ) (fun _ => id))
  rw [send,RingHom.comp_apply,RingHom.comp_apply,map_inv₀ (inclusion E),Emb.norm_cHom,Emb.norm_cHom]
  exact ⟨((fee_le ..).mp (h v)).2,((fee_le ..).mp (k v)).2⟩

theorem Covers.sturdy (φ : Move) (z : I → ℂ)
    (close : ∀ i, ‖z i - field φ (u i)‖ < exp (-brace d a (perch φ))) :
    eval₂Hom (field φ) z p ≠ 0 := by
  rw [← send_perch] at close ⊢
  exact norm_pos_iff.mp ((exp_pos _).trans_le (f.safe cost u base ne (perch φ) z close))

end

theorem Covers.shelter {P : Plane E} (r : Port P)
    (bill : ExpressionDepth (fabric (pegs O E d) _) (reach d) r.A.poly) :
    r.Shelter (inclusion E) (brace d a) := by
  intro v x y hx hy
  refine f.safe bill (Plane.xy 0 r.c) ?_ r.ne v (Plane.xy x (r.c+y)) ?_
  · rintro (_ | _)
    · change r.c ∈ _
      unfold Port.c bit
      split
      · exact primed.one
      · exact primed.zero
    · exact primed.zero
  · rintro (_ | _)
    · change ‖r.c+y-send v r.c‖ < _
      rwa [r.map_c,add_sub_cancel_left]
    · change ‖x-send v (0:E)‖ < _
      rwa [map_zero,sub_zero]

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

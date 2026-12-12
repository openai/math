module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ReturnContext
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Packets.Fixed
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Packets.Construction
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TransportProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FrameOrderProof
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnSupply

/-! # Single-point contexts

Using Tune fixed packets.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open ArithmeticOrbits

lemma caps : Tune.FixedPackets :=
  Tune.FixedPackets.of_prerequisites Dispatch.of_prerequisites
    (ResidueLabelExistence.of_prerequisites HodgeBounds.PuiseuxBounds.DipFacts.of_prerequisites)

variable {Z : Hall}

lemma cap {E : IntermediateField ℚ ℂ} (fin : FiniteDimensional ℚ E)
    {s : Z.Mark} (a : ∀ r, Z.loc s r ∈ E) :
    ∃ Y, Tune.Spot Y ∧ Y.E = E ∧ ∃ f : Pass Y Z, f.lift Y.zero = s := by
  obtain ⟨Y,p,rfl⟩ := caps.nf E
  let φ := (Z.loc s).toRingHom.codRestrict Y.E a
  have eq (x : Z.E) : (φ (algebraMap Z.E Z.A x) : ℂ) = x := (Z.loc s).commutes x
  have le : Z.E ≤ Y.E := fun x hx => show (⟨x,hx⟩ : Z.E).val ∈ Y.E from
    (eq ⟨x,hx⟩) ▸ Subtype.property _
  let g : Hom Y Z := ⟨(algebraMap Y.E Y.A).comp φ, le,
    fun x => congrArg (algebraMap Y.E Y.A) (Subtype.ext (eq x))⟩
  exact ⟨Y,p,rfl,⟨g,ContinuousMap.const _ s,
    fun z => Sol.ext fun r => ((Y.loc z).commutes (φ r)).symm⟩,rfl⟩

open ReturnBounds

private def stub (Z : Hall) : Slip Z where
  Z := Z
  pass := Pass.id Z
  σ := Unit
  port :=
    { center := 0
      r := 1
      pos := zero_lt_one
      mark := fun _ => Z.zero
      continuous := continuousOn_const
      holo := fun _ _ _ => analyticAt_const }

lemma spot_supply (p : Tune.Spot Z) {C : ℝ}
    {i : Type} [Fintype i] {cc : i → Z.A} {R : Set Z.Mark}
    (m : Z.zero ∈ R) (d : (Module.finrank ℚ Z.E : ℝ) ≤ C)
    (h : Arith.affineHeight (Z.a ∘ cc) ≤ C) :
    ReturnEstimates.Supply Z cc R (ReturnEstimates.coarsePrice C) := by
  refine ReturnEstimates.supply_of_offers (P:=(stub Z).port) (fun _ _ => m) ?_ ?_
  · intro T _ _ _ _ _
    have b := caps.life (s:=stub Z) ⟨p,rfl⟩
    obtain ⟨⟨c,n⟩,-,a⟩ := b.closed T
    refine ⟨c,(a c).returns n, ((a c).ht cc).le.trans h, ?_⟩
    calc
      _ = c.δ * Module.finrank ℚ c.D := by
        have t : (Module.finrank ℚ c.D : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr Module.finrank_pos).ne'
        rw [n, div_mul_cancel₀ _ t]
      _ ≤ _ := by
        rw [(a c).degree,Nat.cast_mul,mul_comm (↑(Module.finrank ℚ _) : ℝ),
          ← mul_assoc, mul_comm c.δ]
        exact mul_le_mul_of_nonneg_left d (mul_nonneg (by positivity) c.pos.le)
  · rintro _ _ _ _ le ⟨a,b⟩
    exact ⟨a,b.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left le (by positivity)) (le_trans (by positivity) d))⟩

variable {i : FI} {X : AffineSystem i} {f : Pass Z X.H}

def toll (X : AffineSystem i) (s : X.H.Mark) (E : IntermediateField ℚ ℂ) : ℝ :=
  max (max 1 (Module.finrank ℚ E : ℝ))
    (max (Arith.affineHeight (X.place s)) (Real.log (2 + ‖X.place s‖)))

lemma spot_returnContext (p : Tune.Spot Z) (s : X.Here (f.lift Z.zero)) :
    ReturnContext X f Z.zero (toll X (f.lift Z.zero) Z.E) := by
  refine ⟨le_trans (le_max_left ..) (le_max_left ..),s, spot_supply p ⟨s,?_,le_rfl⟩
    (le_trans (le_max_right ..) (le_max_left ..)) ?_⟩
  · refine le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact le_trans (le_max_right ..) (le_max_right ..)
  · have eq : X.place (f.lift Z.zero) = Z.a ∘ f.ψ ∘ X.coord := by
      rw [AffineSystem.place,Pass.loc_lift,Z.loc_zero]
      rfl
    rw [← eq]
    exact le_trans (le_max_left ..) (le_max_right ..)

lemma spot_values (p : Tune.Spot Z) (r : Z.A) : Z.loc Z.zero r ∈ Z.E := by
  obtain ⟨x,rfl⟩ := p r
  rw [(Z.loc Z.zero).commutes]
  exact x.property

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate

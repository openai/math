module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.SectorMeasurement
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.CoarseReturns
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# PacketMeasurements receipt
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid
private lemma single_price {I : Type} [Finite I] (x : I → ℂ)
    (h : ∀ i, x i ∈ qbar) (i : I) : Arith.height (x i) ≤ Arith.affineHeight x := by
  let y : I → qbar := fun i => ⟨x i,h i⟩
  change Arith.height (qbar.val (y i)) ≤ Arith.affineHeight (fun i => qbar.val (y i))
  rw [Arith.height_map, Arith.affineHeight_map]
  exact Arith.height_le_affineHeight (Set.finite_range y) i

private lemma soft_log {C y : ℝ} (h : 1 ≤ C) (p : 0 ≤ y) (a : y ≤ Real.exp C) :
    Real.log (2+y) ≤ C+C := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  nlinarith [Real.add_one_le_exp C]

abbrev holds [M : World] (X : InternalSystem) (x : X.Place) : Set (★ℂ) :=
  Set.range (fun i : X.index.E => ☆(x i))

lemma holds_place : ∀ᵂ M, ∀ {X : InternalSystem} {x : X.Place} {S},
    holds X x ⊆ S → PlaceIn (vault S).subtype X x := by
  eventually M =>
  intro X x S h i
  obtain ⟨j,r⟩ : ∃ j : X.index.E, ☆(x j) = ☆(x i) := by transfer; exact ⟨i,rfl⟩
  exact ⟨⟨_,vault_mem (h (Set.mem_range_self j))⟩, r⟩

lemma beacon : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {X : InternalSystem} {e : ★TensorExpr}
    [Finite (X.track e).E] (r : ExpressionBounds X e) {I : Ix} [Finite I.E] {Z : ★Hall}
    {f : ★(Pass Z X.X.H)} {b : PacketSteps Z I} {m : ★(Z.Mark)} {C k : ★ℝ} {D : ★ℕ} {c},
    ☆(Complex.I ∈ Z.E) → 1 ≤ C → ☆(Mail X.X f m C D b) →
    Huge k → Subpower k C → Cost k c (D : ★ℝ) → c < 1 →
    Nonempty (PacketMeasurements r k f b) := by
  eventually M =>
  intro _ _ X e _ r I _ Z f b m C k D c im ge mail hk hC hD hc
  obtain ⟨_,_,_,int,fee⟩ := window hk hc
  obtain ⟨j,-⟩ : ∃ j : I.E, True := by transfer [mail]; exact ⟨mail.home.choose,trivial⟩
  have : Nonempty I.E := ⟨j⟩
  have := ‡finite_index r.scope.limited
  apply ‡beacon_of_call r (‡ride_call ?here ?ledger (Set.finite_range _)
    (‡holds_place (Set.Subset.refl _)) int fee)
  · intro i p
    apply (hC.add hC hk).of_le
    transfer [ge,mail]
    exact soft_log ge (norm_nonneg _) (mail.region p).2.1
  case here =>
    transfer [mail]; exact fun _ p => (mail.region p).1
  have t : 0 < ☆((⬡(register b)).δ) := by transfer; exact b.leaf.pos
  have inv : Cost k c (☆((⬡(register b)).δ))⁻¹ := by
    have u := hD.mul hC.cost (by transfer; positivity) hk
    rw [add_zero] at u
    apply u.of_le
    rw [inv_eq_one_div, div_le_iff₀ t, mul_right_comm]
    transfer [mail]; exact mail.mass
  refine ⟨?_, inv, ?_⟩
  · transfer [im]
    exact fun i p => b.fixes p.has ⟨_,im⟩
  rintro _ ⟨i,rfl⟩
  constructor
  · transfer
    change X.X.coords (X.X.H.loc (b.pass f).x) i ∈ qbar
    rw [(b.pass f).loc_x]
    exact (b.pass f).mem_closure _
  have w := inv.mul hC.cost (by positivity) hk
  rw [add_zero] at w
  apply w.of_le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  transfer [mail]
  change Arith.height (X.X.coords (X.X.H.loc (b.pass f).x) i) ≤ C
  rw [(b.pass f).loc_x]
  exact (single_price _ (fun _ => (b.pass f).mem_closure _) i).trans mail.height

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate

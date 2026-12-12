module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.SinglePoint
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Opposite

/-!
# A call to the opposite packets
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ArithmeticOrbits SchwarzBounds HodgeBounds

variable {Z : Hall}

def Echo (z : ℂ) (k η r : ℝ) (b : SchwarzBounds.MarkedOrbitBranch Z Bool) (y : ℂ) : Prop :=
  ReturnEstimates.IsOpposite Z.E z k η r b.leaf y ∧ b.x = Z.zero ∧
    ∀ i (p : Pick b.leaf i), b.plays p = Z.zero

lemma echo {z : ℂ} {k η r : ℝ} (spot : Tune.Spot Z)
    (s : ReturnEstimates.OppositeSupply Z.E z k η r) : ∃ (b : SchwarzBounds.MarkedOrbitBranch Z Bool) (y : ℂ), Echo z k η r b y := by
  obtain ⟨L,y,h⟩ := s
  have unique (u v : Z.Pt) : u = v := by
    ext a
    obtain ⟨x,rfl⟩ := spot a
    rw [u.commutes,v.commutes]
  exact ⟨⟨⟨_,h.le, Z.loc Z.zero, fun r => h.le (spot_values spot r),
    fun _ _ e => h.fixes ⟨_,e⟩⟩, Z.zero,fun _ _ => Z.zero,rfl,
    fun _ _ => unique ..⟩,
    _, h,rfl,fun _ _ => rfl⟩

private abbrev massLeaf [M : World] {I : Ix} (L : PacketBook I) := ☆L.δ

lemma blades : ∀ᵂ M, ∀ {X : InternalSystem} [Finite X.index.E]
    {Z : ★Hall} {s : Head X} {f : ★(Pass Z X.X.H)} {b : PacketSteps Z bitIx}
    {k η r : ★ℝ} {y z : ★ℂ},
    ☆(PointContext X.X s f) → ☆(X.X.Here s) →
    Huge k → ReturnEstimates.Pays (i:=X.index) (.low k) ☆(X.X.place s) → Limited η → 0 < st η →
    ☆(Echo z k η r b y) →
    ∃ α c d K, y ∈ K ∧ Call X bitIx (register b) k α c d K (depart X f b) (ride X f b) := by
  eventually M =>
  intro X _ Z s f b k η r y z perch here hk pay lim pos h
  have fee : st (1-η) < 1 := by rw [Limited.one.st_sub lim,st_one]; linarith
  obtain ⟨_,_,_,int,ge⟩ := window hk fee
  have := ‡finite_bitIx
  obtain ⟨i,-⟩ : ∃ i : bitIx.E, True := by transfer; exact ⟨false,trivial⟩
  have : Nonempty bitIx.E := ⟨i⟩
  let S := insert y (holds X (tplace X s))
  refine ⟨_,_,_,vault S, vault_mem (Set.mem_insert _ _),
    ‡ride_call ?_ ?ledger ((Set.finite_range _).insert y) ?_ int ge⟩
  · transfer [perch,here,h]
    intro i p; rwa [h.2.2,perch.2.2]
  case refine_2 =>
    have e : depart X f b = s := by transfer [perch,h];rw [h.2.1,perch.2.2]
    rw [e];exact ‡holds_place (Set.subset_insert _ _)

  have d : 0 < massLeaf (register b) := by transfer;exact b.leaf.pos
  have bill : 1 + ReturnEstimates.height y ≤ massLeaf (register b) * k ^ (1-η) := by
    transfer [h];exact h.1.cost
  have price := (Limited.one.sub lim).cost_rpow hk
  have := ‡ReturnEstimates.book
  have inv : Cost k (st (1-η)) (massLeaf (register b))⁻¹ :=
    price.of_le ((inv_le_iff_one_le_mul₀' d).mpr
      ((le_add_of_nonneg_right (ReturnEstimates.height_nonneg _)).trans bill))
  refine ⟨?_,inv,?_⟩
  · transfer [perch]
    exact fun i p => b.fixes p.has ⟨_,perch.2.1⟩
  rintro _ (rfl|⟨i,rfl⟩)
  · refine ⟨?_,price.of_le ((inv_mul_le_iff₀ d).mpr ((le_add_of_nonneg_left
      zero_le_one).trans bill))⟩
    transfer [h]
    exact mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨_,h.1.mem⟩ : b.leaf.D)).algHom b.leaf.D.val)
  · have hi : ReturnEstimates.Paid (.low k) ☆((⬡(tplace X s)) i) := by
      rw [show ☆((⬡(tplace X s)) i) = ReturnEstimates.atIdx (i:=X.index) ☆(X.X.place s) i by transfer;rfl]
      exact pay i
    exact ⟨hi.alg, (inv.mul (Subpower.cost hi.height) (by positivity) hk).mono (by simp)⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate

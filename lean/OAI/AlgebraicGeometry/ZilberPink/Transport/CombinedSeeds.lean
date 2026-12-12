module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Smooth
public import OAI.AlgebraicGeometry.ZilberPink.Transport.StepBounds

/-!
Bundling seeds for Nonstandard.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems

structure SeedFamily (n : Type) [DecidableEq n] [Fintype n] where
  E : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ E]
  ι : Type
  [fin : Fintype ι]
  B : BoundaryPair E ι
  G : VariationBase B
  V : PolarizedFamily B n

attribute [instance] SeedFamily.fd SeedFamily.fin

variable (n : Type) [DecidableEq n] [Fintype n]

instance : Nonempty (Smooth n) := ⟨.unit n⟩

instance : Nonempty (SeedFamily n) := by
  let E : IntermediateField ℚ ℂ := ⊥
  let B : BoundaryPair E Unit := ⟨⟨1,one_ne_zero⟩, by change MvPolynomial.aeval _ 1 ≠ _; simp⟩
  have h : (fun _ => 1) ∈ B.open.good := by
    apply (B.good_open _).mpr
    refine ⟨?_,one_ne_zero⟩
    change MvPolynomial.aeval _ 1 ≠ _
    simp
  obtain ⟨x,hx⟩ := B.U.surjective (B.open.point _ h)
  let G : VariationBase B := ⟨x, fun _ => 1, by
    rw [hx,B.open.coord_point]; ext; simp, ∅⟩
  exact ⟨⟨E, Unit, B, G, ⟨ArithmeticSystem.powers _ _ _ 0, fun _ => (Smooth.unit n).F, (Smooth.unit n).B⟩⟩⟩

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] (B : BoundaryPair E ι)

open scoped unitInterval

lemma Arc.exists_base (x : B.D.Pt) : ∃ a : Arc B, a.base = x := by
  let b := B.face.coord x
  have h0 : splice b 0 ∈ B.good :=
    (B.good_face _).mp (B.face.good_coord _)
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp
    (B.isOpen_good.preimage (continuous_splice (b := fun _ => b) continuous_const continuous_id))
    0 h0
  let τ : ℂ := ⟨0, Real.log (r/2) / (-2 * Real.pi)⟩
  have hτ : ‖Puiseux.q τ‖ < r := by
    rw [Puiseux.norm_q, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero),
      Real.exp_log (half_pos hr)]
    exact half_lt_self hr
  have hc : B.Clear (fun _ => b) τ := by
    intro i
    refine @h ((i:ℝ) * Puiseux.q τ) ?_
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg i.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) i.property.2) hτ
  have h1 : splice b (Puiseux.q τ) ∈ B.open.good :=
    (B.good_open _).mpr ⟨by simpa using hc 1, Puiseux.q_ne τ⟩
  obtain ⟨y, hy⟩ := B.U.surjective (B.open.point _ h1)
  exact ⟨⟨x, 0, y, _, B.runs_ray _ τ hc continuous_const x _ rfl (by
    rw [hy,B.open.coord_point])⟩, rfl⟩

instance : Nonempty (Arc B) := (Arc.exists_base B B.D.a).nonempty

namespace SeedFamily
variable {n} (f : SeedFamily n)

/-- Internal costs (VariationBase.cost is fixed-geometry; the rest
can also depend on the variation). -/
structure Ready (d : ℕ) : Prop where
  good : f.V.Good f.G
  center : f.G.center none = 1
  cost : f.G.cost ≤ d
  rank : Fintype.card n ≤ d
  width : f.V.pair.L ≤ d
  monodromy (p) : p ∈ f.G.loops → ∀ i j,
    |(f.V.betti f.G.cp f.G.cp p).val i j| ≤ d

/-- Geometry constants that need to belong to K. -/
def Pin (z : ℂ) : Prop :=
  (∃ e, ((f.B.poly.coeff e : f.E) : ℂ) = z) ∨
  ∃ i, ((f.G.center i : f.E) : ℂ) = z

end SeedFamily

/-- Arc constants that need to belong to K. -/
def Arc.Pin {B : BoundaryPair E ι} (a : Arc B) (z : ℂ) : Prop :=
  z ∈ Set.range a.b ∨ z ∈ Set.range a.slope

end OAI.AlgebraicGeometry.ZilberPink.Transport

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Weave
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Bid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent.Plates

/-!
# Guard knots in the two solid models
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open scoped NNReal
open Pad
variable {P D R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P] [CommRing R]
variable [AddCommMonoid D] [Module ℝ≥0 D]

variable {B : Budget R (Cost P)} {E : Point} [Module E.R R]
  [B.Resonates E] [B.FiniteLength E] [IsReduced R]

variable {A : Chart P} {w : Widths}
variable {c : Catalog D P} (hc : c.Triangular) (hw : c.width = A.width)
variable (hx : Excellent A w B E)
variable (G : Type) [AddCommGroup G] [Finite G]

variable {O U : Fee D P}

omit [IsOrderedAddMonoid P] [PosSMulMono ℝ P] [AddCommMonoid D] [Module ℝ≥0 D] in
theorem both_valid (Pair) (a b : D) : (both (P := P) Pair a b).Valid :=
  ⟨Two.a0, Two.b0, fun j =>
    ((Shape.rate_smul (Two.l j).coe_nonneg).comp Shape.rate_fst).plus
      ((Shape.rate_smul (Two.r j).coe_nonneg).comp Shape.rate_snd)⟩

omit [AddCommMonoid D] [Module ℝ≥0 D] in
theorem charge_rate (i : Bool ↪ ℕ) (ho : c.Effective O) (hu : c.Effective U) :
    Shape.Rate (charge i O U) :=
  ((Shape.rate_smul ((seat_nonneg i).mpr ho.2)).comp Shape.rate_fst).plus
    ((Shape.rate_smul ((seat_nonneg i).mpr hu.2)).comp Shape.rate_snd)

variable [RadAPI]
include hc hw hx

/-- One shape serving a chain with both prior fee and variable increment.
The **same** shape on high band and pulse gives the literal bid
(additive subgroup on the corresponding rectangle). -/
theorem knot (i : Bool ↪ ℕ) (s : Cost P) (p : Bool → P)
    (ho : c.Effective O) (hu : c.Effective U) :
    ∃ X : Shape B (ℝ × ℝ), X.Sound E ∧
      (∀ t : ℝ≥0, X.cone .high (s + seat i p) (1, t) =
        bid (c.z (fun q => B.ray .high (s + seat i q))) p (O + t • U)) ∧
      ∀ t : ℝ≥0, X.pulse G (s + seat i p) (1, t) =
        bid (c.z (fun q => B.pulse G (s + seat i q))) p (O + t • U) := by
  obtain ⟨Pair, h⟩ := hc.pairs
  have v := both_valid Pair O.1 U.1
  have q := v.sound hx.radial (i false) (i true)
  have hp := charge_rate i ho hu
  have hs := hx.shimmers
  have pos (t : ℝ≥0) : 0 ≤ ((1:ℝ), (t:ℝ)) := ⟨zero_le_one, t.coe_nonneg⟩
  refine ⟨_, q.pay hp, fun t => ?_, fun t => ?_⟩
  · rw [q.pay_cone hp, posPart_of_nonneg (pos t), v.cone hx.radial]
    apply h.level_bid i hc hw (hx.solid_ray Band.high_pos) (fun _ _ => trivial) ho hu
    rw [← v.cone hx.radial]
    exact q.tidy_cone Band.high_pos ..
  · rw [q.pay_pulse G hp, posPart_of_nonneg (pos t), v.pulse hx.radial _ _ hs]
    apply h.level_bid i hc hw (hx.solid_pulse G) (fun _ _ => trivial) ho hu
    rw [← v.pulse hx.radial _ _ hs]
    exact q.pulse_tidy hx.radial hs G ..

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Runner

/-!
# Blade comparison

Main finite-comparison assertion of mixed:blade-theorem. See also
`Increment` for full belts and rank of the saturated span; `RampAPI`
and `SlotRamp` for specializing flag ramps.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open Arith Persistence Mixed

section
variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower}
  {p : Nat.Primes} [IsAlgClosed (C p)] {a : Params p}

/-- Blade comparison at each sub-sector of the prime, including
whole places. Joint primitives at all their evaluations. -/
structure Comparison (s : Spindle B.R) (P : Portable B T)
    (rs : Set (Runner a)) (D : Chamber a) (v : B.R.Place) : Prop where
  runner (r : Runner a) : r ∈ rs →
    (fun i => r.measurement P v (r.u (D.location i) (D.height i))) ∈
      ordinary s P.marking D v (P.row r.rate r.d.lab)
  ramp (L : Belt p s) : L.Fits a → v.Under (B.place L.b.F (.finite L.b.v)) → ∀ hx,
    D.frozen (L.atPlace v hx) ∈ ordinary s P.marking D v (L.X.row hx)
  good {A x} : x ∈ ordinary s P.marking D v A → ∀ i, v.sections.Good (x i)
  joint : Rack.Joint D.test v.system (ordinary s P.marking D v)
  evaluated (e : v.Eval) : Rack.Joint D.test e.system (fun A =>
    (fun x i => v.sections.rep (x i) e) '' ordinary s P.marking D v A)

end

/-- Systems satisfying the simultaneous spindle, physical and flow conditions
afford the finite comparisons. -/
def BladePrinciple : Prop :=
  ∀ [HaveSun] {B : Base} [Full B.R] [B.Regular]
    {T : PlaceTower} {s : Spindle B.R} {d : Flow B s} {P : Portable B T}
    {p : Nat.Primes} [IsAlgClosed (C p)],
    s.Valid B.pal Set.univ 1 → d.Good T → P.Correct →
    Marking.JointAt (d.marking T ⊔ P.marking) p →
    ∀ {a : Params p} {rs : Set (Runner a)}, rs.Finite →
      ∃ D : Chamber a, ∀ v, v.SectorOf (B.prime p) → Comparison s P rs D v

/-- More precisely: all chambers once fine enough for the runners,
a condition only on their physical endpoints. -/
structure FineBladePrinciple : Prop where
  fine {p : Nat.Primes} [IsAlgClosed (C p)] {a : Params p} {rs : Set (Runner a)} :
    rs.Finite → ∃ ε > 0, ∀ r ∈ rs, r.Still ε
  compare [HaveSun] {B : Base} [Full B.R] [B.Regular]
    {T : PlaceTower} {s : Spindle B.R} {d : Flow B s} {P : Portable B T}
    {p : Nat.Primes} [IsAlgClosed (C p)] :
    s.Valid B.pal Set.univ 1 → d.Good T → P.Correct →
    Marking.JointAt (d.marking T ⊔ P.marking) p →
    ∀ {a : Params p} {rs : Set (Runner a)} (D : Chamber a),
      (∀ r ∈ rs, ∃ ε : ℝ, r.Still ε ∧ ∀ z, D.r z < ε) →
      ∀ v, v.SectorOf (B.prime p) → Comparison s P rs D v

lemma FineBladePrinciple.blade (f : FineBladePrinciple) (c : Chambers) :
    BladePrinciple := by
  intro _ B _ _ T s d P p _ hs hd hP j a rs h
  obtain ⟨ε,e,k⟩ := f.fine h
  obtain ⟨D,hD⟩ := c p a ε e
  exact ⟨D, f.compare hs hd hP j D fun r hr => ⟨ε,k r hr,hD⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

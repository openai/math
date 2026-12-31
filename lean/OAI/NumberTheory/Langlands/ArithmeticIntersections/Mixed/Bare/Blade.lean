module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.Cast.Both
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.SunRack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Comparison

/-!
# Blade comparison even in bare stage width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare
open Arith
open scoped Ac

open Beta Persistence

/-- Given the powered comparison at this sector, all bare belt families
may also be included as joint primitives. Regular, ordinary and
each evaluation. -/
theorem expand_blade [Rack.DeleteAPI.{0,0}] [HaveSun]
    {B : Base} [Full B.R] {T : PlaceTower} {p : Nat.Primes} [IsAlgClosed (C p)]
    {a : Params p} {x : Hub B.R} {s : Spindle B.R} {w : ℝ} {K : Set GField}
    {P : Portable B T} {rs : Set (Runner a)} {D : Chamber a} {v : B.R.Place}
    (c : Cast B.pal K w x s) (h : Comparison s P rs D v) :
    ∃ g, ordinary s P.marking D v ≤ g ∧ Fair D.test g ∧
      ∀ L : Belt p (still x), Ready a K w L →
        v.Under (B.place L.b.F (.finite L.b.v)) →
        ∀ hx, D.frozen (L.atPlace v hx) ∈ g (L.X.row hx) := by
  have hf : Fair D.test (ordinary s P.marking D v) :=
    ⟨h.good, h.joint, h.evaluated⟩
  refine ⟨_, hf.le, hf.above, fun L r hv hx => ?_⟩
  refine mem_over (Z := c.Z.row c.unit_pos) (fun i => ?_) ?_
  · rw [D.frozen_eq]
    exact Place.Lat.good_pt _
  · rw [funext (c.ordinary r D v)]
    exact h.ramp _ (c.fits r) hv (c.pos_pad r)

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

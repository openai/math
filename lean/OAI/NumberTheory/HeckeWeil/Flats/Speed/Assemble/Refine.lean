module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Representation

/-!
# Exact radix expansion of one block
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

variable {c : Scale}

/-- Block hardware partway through the stage; using short-arity but still wide
calls. No approximation; no disabled calls in this interface. -/
structure Mid (s : Stage c) (r : Rep s.src) where
  bank : Bank
  small : width bank.α ≤ 2 ^ 20 * s.src.mass
  run : Frame s.src r.key × bank.α → SignType × (s.Slot → Call s.focus.b s.focus.v)
  gates : Gates run (2 ^ 20 * s.src.cost)
  spec (y) : ∑ u, ((run (y, u)).1 : ℚ) * ∏ i, ((run (y, u)).2 i).eval = r.block y

attribute [oom_hint] Mid.small
attribute [wire_rule] Mid.gates

theorem mid [RadixAPI] (s : Stage c) (r : Rep s.src)
    (large : radixFee (radixD c.M) ≤ c.r0) :
    Nonempty (Mid s r) := by
  obtain ⟨p, f, small, gates, spec⟩ :=
    RadixAPI.radix s.src.d s.dst.d (radixD c.M) s.src.n s.dst.n s.src.w
      (by oom) (by oom) (by oom) (by oom) s.stride rfl rfl (by oom) (by oom) (by oom)
  change Call _ _ × p.α → SignType × (Fin s.radSlots → Call s.focus.b s.focus.v) at f
  change Gates f _ at gates
  refine ⟨{
    bank := { α := r.bank.α × (Fin s.src.calls → p.α) }
    small := by dsimp; oom
    run := fun q =>
      let z := r.run (q.1, q.2.1)
      let v := fun i => f (called (z.2 i), q.2.2 i)
      (z.1 * ∏ i, (v i).1, fun i => (v i.1).2 i.2)
    gates := by wire [gates]; oom
    spec := ?_
  }⟩
  intro y
  dsimp
  rw [Fintype.sum_prod_type, Rep.block]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Fintype.prod_prod_type, SignType.coe_mul, cast_sign_prod, mul_assoc,
    ← Finset.prod_mul_distrib, ← Finset.mul_sum]
  unfold weight valid
  simp_rw [← spec, Fintype.prod_sum]
  rfl

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

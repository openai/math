module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pan.TouchSurface
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sweep.SweepPlate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.SlotWindow

/-!
# The sharp surface equals the rounded slot in the ordinary chart
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open First Digit Real Filter Paper
open Set

namespace Pan

open ArithmeticGeometry.Langlands

variable {o : OrdFrame} {p : Nat.Primes} (r : Pan o p)

variable [PeriodAPI]

lemma surface_valid : o.digitScale.Valid r.surface := by
  refine ⟨0,r.H,.of_forall fun n => ?_⟩
  let := r.power n
  rw [mul_zero]
  have h := (r.core n).core (r.rails n)
  exact ⟨h.shell.periodize,h.bounds.periodize _ _⟩

omit [PeriodAPI] in
lemma lattice_valid : o.digitScale.Valid r.lattice :=
  slot_valid r.ι _ _ r.c.b.step r.pos.le

local notation "sz" => o.digitScale
local notation "g" => o.digitScale.geom p r.D

lemma shrink {x y} (hx : (g).valid x) (hy : (g).valid y)
    (h : ∀ ε, 0 < ε → ∀ᶠ n in o.U.f, (g).delta ε x n ≤ y n) :
    (g).gap x y = 0 := by
  let := r.power
  let : (sz).Rate r.D := vec_digitRate _ _
  rw [← (g).delta_zero x]
  exact tendsto_nhds_unique_of_eventuallyEq
    (((g).continuous_gap_delta hx hy).continuousWithinAt (s := Ioi 0)) tendsto_const_nhds
    ((eventually_mem_nhdsWithin).mono fun ε he =>
      Scale.gap_zero_of_le ((g).valid_delta _ hx) hy
        ((h ε he).mono fun _ k u _ => k u))


lemma eq [BoxBranchAPI] [Measurements.ProfileAPI] :
    (g).dSq r.lattice r.surface = 0 := by
  let := r.power
  let : (sz).Rate r.D := vec_digitRate _ _
  rw [(g).dSq_eq_zero_iff r.lattice_valid r.surface_valid,Geometry.rank,
    r.shrink r.surface_valid r.lattice_valid (fun ε h => (r.tight h).mono fun _ k => k.1),
    r.shrink r.lattice_valid r.surface_valid (fun ε h => (r.tight h).mono fun _ k => k.2),add_zero]

end Pan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
public import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Blade in the prime sample

To compare at an evaluation e of any sector *in the same sample* as
Boundary, one need only use evaluation-system embedding in the other
direction. Thus in prime coordinates all evaluated readings of good
points (e.g. physical states) are unchanged; in particular all ramp
points, by `LayerRamp.Good.res_lat`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open Arith

public lemma same_sample {R : Arith} [HaveSys] [SystemGrouping R] {u v : R.Place}
    (hv : v.SectorOf u) (e : v.Eval) :
    ∃ f : e.system.Embedding (e.expand u).system,
      ∀ {A} {x : u.system A}, u.sections.Good x →
        f (v.sections.rep (u.res v x) e) = u.sections.rep x (e.expand u) := by
  obtain ⟨g,_,hg,_,k⟩ := hv.system.eval
  choose f hf using hg e
  refine ⟨{
    toFun := f _
    dist_map := fun _ _ => by rw [← (g e).dist_map, hf, hf]
    map_zero := fun _ => by apply (g e).injective; rw [hf, (g e).map_zero]
    map_shift := fun _ _ => by apply (g e).injective; rw [hf, (g e).map_shift, hf]
    map_act := fun _ _ => by apply (g e).injective; rw [hf, (g e).map_act, hf]
    map_sum := fun _ _ _ => by apply (g e).injective; rw [hf, (g e).map_sum, hf, hf]
    map_mul := fun _ _ => by apply (g e).injective; rw [hf, (g e).map_mul, hf, hf] },
    fun hx => ?_⟩
  exact (g e).injective _ ((hf _ _).trans ((k hx).2 e).symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.OrbitBound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

-- internal

/-!
# Upgrade input from periodic orbit estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail

set_option autoImplicit false

open Set Aug

variable {c : Source.Config} [c.Ready] {G : Gauge} {D : ℋ Wedge.Drum}
    {p : ℋ (Play c)} {I : ℋ (Set ℝ)} {u : ℋ (Feed ℝ)} {x : ℋ (Run c ℝ)} {r : ℋ ℝ}

/-- Low estimates from the orbit bound, including for speed variations. -/
public theorem orbit_low (hp : Ev p.Host) (hr : G.Dom r 1)
    (ho : Ev (p.LinOrbit u x)) (ha : Ev (p.Admits (workHi c) u)) (hb : Ev (p.OrbitBound u x r)) :
    (∀ t : ℋ ℝ, G.Sym c.W x.slots t 1 1) ∧
    (∀ y : ℋ (X 4), Ev (y ∈ p.domain) → G.Sym c.W x.g y 1 1) ∧
    (∀ t : ℋ ℝ, SnapBd G (workHi c) (p.slice t) (p.linSnap u x t).ofReal 1) := /-impl-/ by
  refine ⟨fun t => ?_, fun y hy => ?_, fun t => ?_⟩
  · refine .of_one_cost (.of_ev (ho.mono fun h => h.lin.reg.slots t trivial))
      fun w hw _ => hr.mono_left (hb.mono fun h => ?_)
    exact (h.slots w (by exact_mod_cast hw) t).trans (le_abs_self _)
  · have hy' : Ev (y ∈ p.lab univ) :=
      hy.mono fun ⟨z, hz, e⟩ => ⟨z, ⟨hz, trivial⟩, e⟩
    refine .of_one_cost (.of_ev ((ho.and hy').mono fun h => h.1.lin.reg.g y h.2))
      fun w hw _ => hr.mono_left ?_
    evt [hb, hy]
    exact (hb.g w (by exact_mod_cast hw) y hy).trans (le_abs_self _)
  · refine ⟨p.linState u x t, ?_, hr.mono_left (hb.mono fun h => ?_)⟩
    · evt [ho, hp, ha]
      have he := ho.holds_high hp ha t
      exact ⟨he.agree, he.has⟩
    · rw [Real.norm_of_nonneg (HScale.norm_nonneg ..)]
      exact (h.state t).norm_le.trans (le_abs_self _)

/-- History with unit envelope. The orbit bound supplies all the low estimates on
the run; just provide the profile estimates and box conditions directly. -/
public theorem History.of_orbit
    (hp : Ev p.Host) (hi : Ev (Past I)) (hr : G.Dom r 1)
    (ho : Ev (p.LinOrbit u x)) (ha : Ev (p.Admits (workHi c) u)) (hb : Ev (p.OrbitBound u x r))
    (speed : Ev (u.speed = 0)) (profile : ∀ y : ℋ (X 3), G.Sym ⊤ u.profile y 1 1)
    (contained : Contained G u.profile) (fits : Ev (FitsLow D u.profile)) :
    History G D p I 1 u x := /-impl-/ by
  have hl : Ev (p.Lin I u x) := ho.mono fun h => h.lin.mono (subset_univ _)
  obtain ⟨hs, hg, ht⟩ := orbit_low hp hr ho ha hb
  refine ⟨hi, hl, speed, fun _ _ => profile, contained, ha.mono fun h => h.profile,
    fits, fun t _ => hs t, fun y hy => hg y ?_, fun t _ => ht t⟩
  evt [hy]
  exact image_mono (fun _ h => h.1) hy

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Image
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI

-- internal

/-!
# Avoiding beams

Off the marked axis and the central lines, the outer expansion
sees only its slow term: the wave is literally turned off in a
standard neighborhood (relative to the arena).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

public section

open Set Filter Topology Veil Aug Job

namespace Job.Away

variable {S : Set Pt} {x : ℋ Pt} {y : Pt}

/-- Positive distance persists in a neighborhood. -/
theorem nhds (h : IsClosed S) (hy : y ∉ S) :
    ∃ U ∈ 𝓝 y, ∀ x : ℋ Pt, Ev (x ∈ U) → Away S x := /-impl-/ by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (h.isOpen_compl.mem_nhds hy)
  refine ⟨_, Metric.ball_mem_nhds y (half_pos hr), fun x hx => ⟨_, half_pos hr, ?_⟩⟩
  evt [hx]
  intro z hz
  exact le_of_not_gt fun h => hb
    (Metric.mem_ball.mpr ((dist_triangle z x y).trans_lt (by
      rw [dist_comm z x]
      exact (add_lt_add h (Metric.mem_ball.mp hx)).trans_eq (add_halves _)))) hz

theorem cv (h : IsClosed S) (hc : Cv x y) (hy : y ∉ S) : Away S x := /-impl-/ by
  obtain ⟨_, hu, h⟩ := nhds h hy
  exact h x (hc.eventually hu)

end Job.Away

variable {c : Source.Config} {j : Job c} {v : j.Venue} {y : Pt}

namespace Resolves

variable {K : Scale} {p : ℋ (Play c)} {f : ℋ Image}

/-- A clean neighborhood, even at the boundary of the wedge. -/
theorem dark_nhds (hf : Resolves j K p f) (hd : j.root.Deck j.D) (hs : v.Sound)
    (hy : y ∈ j.D.punct) (ha : y ∉ j.lines) :
    ∃ U ∈ 𝓝 y, Ev (U ∩ j.arena ⊆ f.dark) := /-impl-/ by
  have wide := mul_pos (show (0 : ℝ) < 32 by norm_num) hs.pos
  have hn : y ∉ j.nodes := fun h => ha (hs.vertices_tubes wide.le h)
  obtain ⟨U, hu, haw⟩ := Away.nhds (hs.vertices_closed hd wide.le) hn
  obtain ⟨r, hr⟩ := not_forall.mp (mt (hs.tubes_zero hd) ha)
  obtain ⟨rp, hy'⟩ := Classical.not_imp.mp hr
  let s := min r (32 * j.w)
  have ht : y ∉ closure (j.tubes s) := fun h => hy' <| tubes_mono (min_le_left ..)
    (hs.tubes_closed hd (min_le_right ..) ⟨h, hy⟩)
  refine ⟨_, inter_mem hu (isClosed_closure.isOpen_compl.mem_nhds ht),
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_⟩
  have ho : j.Outer x := ⟨hx.mono (·.2), haw _ (hx.mono (·.1.1))⟩
  by_contra hl
  exact Ev.not_iff.mp (hx.mono fun hx h => hx.1.2 (subset_closure h))
    ((hf.support x ho (Ev.not_iff.mpr hl)).2 s (lt_min rp wide))

theorem germ_dark (hf : Resolves j K p f) {x : ℋ Pt} (hx : Ev (x ∈ f.dark)) :
    Ev (p.pull =ᶠ[𝓝 x] f.slow) := /-impl-/ by
  evt [hf.eval, hx] with he hx
  rw [← he]
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  simp [Image.wave, show ∀ θ, f.V (y, θ) = 0 from hy]

end Resolves

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

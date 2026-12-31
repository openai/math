module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RoutingAPI
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Routing.RoutingWires
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Sound

/-!
# Upper estimate by routing at variable scale

Move the bath-bound and center-bound halves of a row leg to different sites,
so both bare wires are horizontal, but before moving the leg far out use
the smaller width of this configuration for the triangle inequality.
Crossed wires pay extra, an excess linear in the log-size of the crossed
alphabet and inverse-linear in the horizontal scale.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Routing

open Real Filter Tensor
open scoped Classical Topology

variable {D C F : Type} [Field F] {p : Price ℂ F}

variable [Fintype D] [Nonempty D] [Fintype C] [ScoreAPI]
variable (hp : p.MetricLaw .trivial)
include hp

theorem vol_bare : (Tri.bare F D).vol p = 0 := by
  apply Tendsto.limUnder_eq
  have lim : Tendsto (fun J => (hyp J - J) * N D) atTop (𝓝 0) := by
    simpa using tendsto_hyp.mul_const (N D)
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  unfold Tri.centered Tri.priced
  rw [← route_fmt hp, route_bare hp, dist_I, WithBot.unbotD_coe]
  change _ = _ - J * N (D × D)
  rw [N_eq (Equiv.refl (D × D))]
  simp [abs_of_pos hJ]
  ring

variable [VolAPI]

/-- Pass a centered upper estimate at any horizontal scale to the limit. -/
theorem vol_route {X : Tri F (D × D) D C} (hX : X.Sound)
    {l b : ℝ} (h : route p (upper l) l X ≤ ↑(2*l*N D + b)) :
    X.vol p ≤ b := by
  have hv := VolAPI.price hp rfl
  have lim : Tendsto (fun J => b + (hyp (J-l) - (J-l))* N D) atTop (𝓝 b) := by
    simpa [← sub_eq_add_neg] using
      ((tendsto_hyp.comp (tendsto_atTop_add_const_right _ (-l) tendsto_id)).mul_const
        (N D)).const_add b
  apply le_of_tendsto_of_tendsto (hv.tendsto hX) lim
  filter_upwards [eventually_gt_atTop l] with J hJ
  have e := (move hp (upper l) J l J X).trans (add_le_add_left h _)
  rw [route_fmt hp, hv.score hX, dist_upper, ← WithBot.coe_add, WithBot.coe_le_coe] at e
  simp [dist_eq_norm,← Complex.ofReal_sub,abs_of_neg (sub_neg.mpr hJ)] at e
  change _ - J * N (D × D) ≤ _
  rw [N_eq (Equiv.refl (D × D))]
  linarith

variable [CharZero F]

theorem bound {g : MatIso (D × D) (D × D)} {k : ℝ}
    (hg : ∀ l : ℝ, 1 ≤ l → route p (upper l) l ((Tri.bare F D).gate g) ≤ ↑(2*l*N D + k/l)) :
    TestBound D p 3 g k := by
  intro s z l hl
  have hw : 0 < 3*l := by linarith
  refine vol_route hp (l := l) ?_ ?_
  · exact (((Tri.Sound.base F (D × D) D).shift _).cat_right _).cat_right _
  apply cost_three hw
  refine (route_cat hp hw (width hp hl) ..).trans ?_
  rw [routed_bare hp hl]
  refine add_le_add le_rfl ((route_cat hp hw (width hp hl) ..).trans ?_)
  refine add_le_add ((strictMono_mass hw).monotone ?_) ((strictMono_mass hw).monotone ?_)
  · rw [sub_eq_add_neg, ← add_assoc, WithBot.coe_add]
    exact (route_shift hp ..).trans (add_le_add_left (hg l hl) _)
  · rw [sub_eq_add_neg, ← add_assoc, WithBot.coe_add]
    exact (route_shift hp ..).trans (add_le_add_left (routed_base hp hl) _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Routing

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
open Routing

public theorem routingAPI [Tensor.ScoreAPI] [VolAPI] : RoutingAPI := by
  refine ⟨3, by norm_num, ?_⟩
  intro F _ _ p hp D _ _
  exact {
    bare := vol_bare hp
    gate g := bound hp (fun _ => routed_gate hp g)
    swap e := bound hp (fun _ => routed_swap hp e)
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

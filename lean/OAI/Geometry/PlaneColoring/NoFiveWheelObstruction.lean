module

public import OAI.Geometry.PlaneColoring.Carrier
import OAI.Geometry.PlaneColoring.Pants.Holes
import OAI.Geometry.PlaneColoring.Pants.Majority
import OAI.Geometry.PlaneColoring.Pants.Mode.Modes
import OAI.Geometry.PlaneColoring.Carrier.Frontier.Circle
import OAI.Geometry.PlaneColoring.Carrier.Influence
import OAI.Geometry.PlaneColoring.Atlas.ChargedFaceSystems
import OAI.Geometry.PlaneColoring.SkeletonExistence
import OAI.Geometry.PlaneColoring.GridSampling

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

private lemma tame_hole (R : ℝ) (X : Mode.Case)
    (h : ∀ j ∈ X.s, ∀ i, R+2 < ‖X.A.pos (j.1.vert i)‖) :
    ∃ T : Finset Color, T.card = 3 ∧
      ∃ H : Hole, R < ‖H.p‖ ∧ Disjoint (closure H.D) {x | X.P.Dangerous T x} := by
  obtain ⟨p⟩ := X.select
  let e : Majority.Index ≃ X.T := (X.T.equivFinOfCardEq X.card).symm
  let z : Majority.Samples :=
    ⟨fun i => X.point (p.select (e i)),
      fun _ _ => X.point_dist (p.probe _).1 (p.probe _).1⟩
  have sep : ∀ x ∈ {x | X.P.Dangerous X.T x}, ∀ i j, i ≠ j →
      0.72 < dist x (z.z i) ∨ 0.72 < dist x (z.z j) := by
    intro x hx i j ne
    obtain ⟨a,ha⟩ := p.apart x hx
    by_cases eq : a = e i
    · subst a
      exact .inr (ha (e j) (fun he => ne (e.injective (Subtype.ext he))))
    · exact .inl (ha _ eq)
  obtain ⟨H,close,safe⟩ := Majority.hole z sep
  refine ⟨_,X.card,H,?_,safe⟩
  let j := p.select (e 0)
  let x := X.A.pos (j.1.vert 0)
  have hx : R+2 < ‖x‖ := h _ (p.probe _).1 _
  have l : dist x (z.z 0) < 2*X.A.δ := X.m.site_close j _
  have tri : ‖x‖ - ‖H.p‖ ≤ dist x H.p :=
    (norm_sub_norm_le ..).trans (dist_eq_norm ..).symm.le
  linarith [dist_triangle_right x H.p (z.z 0), X.A.δ_small,close 0]

private lemma tame {P : Post} (hc : P.HasCarriers) (ht : P.Tame) : FarHoles P := by
  obtain ⟨C,hC⟩ := hc (1/1000000) (by norm_num)
  obtain ⟨A,_,⟨m⟩⟩ := C.sample (by norm_num) (by norm_num) hC
  apply FarHoles.of_raw (P.tame_noCenter ht)
  intro R
  obtain ⟨S,odd,h⟩ := A.sea (R+2)
  exact tame_hole R ⟨P,ht,C,A,m,S,odd⟩ h

end OAI.Geometry.PlaneColoring.Pants

namespace OAI.Geometry.PlaneColoring.Post

open Pants

/-- Contradiction in the case of no wheel-5. -/
public theorem no_five_wheel_obstruction (P : Post) (hc : P.HasCarriers)
    (h : P.Tame ∨ P.WheelCase ∨ P.DoubleCase) : False := by
  have far : FarHoles P := h.elim (tame hc)
    (fun h => h.elim FarHoles.of_wheel FarHoles.of_double)
  obtain ⟨_,⟨f⟩⟩ := far.frontier_exists hc Carrier.light_diam
    (fun _ _ _ _ _ _ _ _ _ r => r.influence)
  exact f.impossible

end OAI.Geometry.PlaneColoring.Post

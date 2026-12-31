module

public import OAI.Geometry.PlaneColoring.Cover.ShapeCells
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.CircleIntersections

/-!
# Arc tests

Interior colors contact only radially. Also a form of the pinwheel lemma with
one center a given knot and the unwanted alternative excluded by a hypothesis
at the crossing.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover}
open ShapeGeometry

namespace Knot

variable (k : Knot H) {x y z : ℂ} {a : Color}

lemma sh_body_trace (hx : x ∈ k.body) : x ∈ k.trace :=
  k.arc.body_subset _ hx

lemma sh_dist (hx : x ∈ k.trace) : dist k.x x = 1 :=
  k.arc.dist_mem hx

lemma sh_reflected (hx : x ∈ k.body) (xy : dist x y = 1) (ha : a ∈ k.P) (ay : a ∈ H.M y) :
    y = k.x ∨ y = x + (x-k.x) := by
  obtain ⟨t,ht,rfl⟩ := hx
  rcases H.arc_radial
      ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono
        (fun s hs => k.covers (k.sh_body_trace ⟨s,hs,rfl⟩) ha))
      ay xy with e|rfl
  · exact .inl e
  · right
    dsimp only
    rw [two_smul]; abel

lemma sh_radial (hx : x ∈ k.body) (xy : dist x y = 1) (ha : a ∈ k.P) (ay : a ∈ H.M y) :
    y = k.x ∨ dist k.x y = 2 := by
  rcases k.sh_reflected hx xy ha ay with e|rfl
  · exact .inl e
  · right
    rw [dist_eq_norm,show k.x - (x+(x-k.x))=(2:ℂ)*(k.x-x) by ring,norm_mul,
      ← dist_eq_norm,k.sh_dist (k.sh_body_trace hx)]
    norm_num

/-- Propagate from a strictly near comparison to the whole trace. -/
lemma sh_near (ha : a ∈ k.P) (ay : a ∈ H.M y)
    (hx : x ∈ k.trace) (near : dist y x < 1) (hz : z ∈ k.trace) :
    dist y z ≤ 1 := by
  by_contra! far
  exact H.straddle (k.arc.isConnected_trace _).isPreconnected (k.trace_subset_color ha)
    ⟨_,hx,near⟩ ⟨_,hz,far⟩ (H.mem_M.mp ay)

variable [H.Knots]

lemma sh_pin {p : Palette} (h : H.Legal k.x p) (g : H.Legal y pᶜ) (card : p.card = 3)
    (ne : k.x ≠ y) (lt : dist k.x y < 2) (hit : Hits k.x y x)
    (no : ∀ l : Knot H, l.x = x → y ∈ l.body → ¬l.P ⊆ pᶜ) (miss : x ∉ k.trace) :
    (H.Double k.x ∧ x ∈ k.arc.antipode.trace k.x) ∨ ∃ l : Knot H, l.x = y ∧ x ∈ l.trace := by
  rcases h.pinwheel g card ne lt hit.1 hit.2 with ⟨l,e,t⟩|b|⟨l,e,t⟩
  · left
    have ne : k ≠ l := by rintro rfl; exact miss t
    refine ⟨k.double_of_ne e.symm ne, ?_⟩
    rw [← l.arc_eq_antipode e ne.symm, ← e]
    exact t
  · exact .inr b
  · exfalso
    rcases t with t|t
    · exact l.body_not_crown t.1 k.crown
    · exact no l e t.1 t.2

end Knot
end OAI.Geometry.PlaneColoring.Cover

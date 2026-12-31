module

public import OAI.Geometry.PlaneColoring.AlgebraicSkeleton
import OAI.Geometry.PlaneColoring.Skeleton.OrbitSeparation
import OAI.Geometry.PlaneColoring.Skeleton.OrbitPropagation
import OAI.Geometry.DiscreteCurvature

/-!
# Curvature obstruction for a wheel of label period five

Propagation forces the orbit of a clear voice to be infinite. The hexagon relations,
turning periods, and separation give the hypotheses of `finite_orbit`, contradicting
propagation.

If a coherent center block has more than two elements, use a voice constant on that
block. Pentagon tours fix every clear voice with its eigenvalue.

In the remaining case, use a voice supported on one port. Pentagon tours square to
the identity, and conservation of mixed moments implies that they fix at least one
end of each across step in its orbit.
-/

open OAI.Geometry.DiscreteCurvature
namespace OAI.Geometry.PlaneColoring.Skeleton

open Function Voices

/-- Apply curvature to the restricted action; produce a finite,
transport-closed set containing the given point. -/
lemma patch {α : Type*} (P : Set α) (r s : α → α)
    (hr : P.MapsTo r P) (hs : P.MapsTo s P)
    (r₁₀ : ∀ x ∈ P, r^[10] x = x) (s₂ : ∀ x ∈ P, s (s x) = x)
    (tri : ∀ x ∈ P, (r ∘ s)^[3] x = x)
    (sep : ∀ x ∈ P, r^[5] x = x ∨ r^[5] (s x) = s x) {x : α} (hx : x ∈ P) :
    ∃ Y : Set α, x ∈ Y ∧ Y ⊆ P ∧ Y.Finite ∧ Y.MapsTo r Y ∧ Y.MapsTo s Y := by
  let R : P → P := hr.restrict _ _ _
  let A : P → P := hs.restrict _ _ _
  let x' : P := ⟨x,hx⟩
  have lift (y : P) (n) (h : r^[n] y.val = y.val) : R^[n] y = y :=
    Subtype.ext ((hr.coe_iterate_restrict y n).trans h)
  let Y := {y | Relation.ReflTransGen (fun u v => v = R u ∨ v = A u) x' y}
  have hf : Y.Finite := by
    refine finite_orbit R A (fun y => lift y _ (r₁₀ y y.property))
      (fun y => Subtype.ext (s₂ y y.property)) ?_ ?_ x'
    · intro y
      have he : Semiconj Subtype.val (R ∘ A) (r ∘ s) := fun _ => rfl
      exact Subtype.ext ((he.iterate_right _ y).trans (tri y y.property))
    · intro y
      rcases sep y y.property with h|h
      · exact .inl (lift y _ h)
      · exact .inr (lift (A y) _ h)
  refine ⟨Subtype.val '' Y, ⟨x', Relation.ReflTransGen.refl, rfl⟩, ?_, hf.image _, ?_, ?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨R y, Relation.ReflTransGen.tail hy (.inl rfl), rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨A y, Relation.ReflTransGen.tail hy (.inr rfl), rfl⟩

variable (S : Skeleton)

lemma impossible (t : ℚ) (P : Set (Signal S.Port))
    (clear : ∀ x ∈ P, S.board.Clear t x)
    (r : P.MapsTo S.board.R P)
    (a : P.MapsTo (S.board.A t) P)
    (r₁₀ : ∀ x ∈ P, S.board.R^[10] x = x)
    (sep : ∀ x ∈ P, S.board.R^[5] x = x ∨ S.board.R^[5] (S.board.A t x) = S.board.A t x)
    (x : Signal S.Port) (hx : x ∈ P) (p : S.Port) (hp : x.f p ≠ 0)
    (hc : S.Center p.base) : False := by
  obtain ⟨Y,hx,sub,hf,yr,ya⟩ := patch P _ _ r a r₁₀
    (fun y h => (clear y h).invol) (fun y h => (clear y h).hex) sep hx
  have yl : Y.MapsTo S.board.L Y := by
    intro y hy
    rw [← r₁₀ y (sub hy), iterate_succ_apply', Board.L_R]
    exact yr.iterate _ hy
  let F : S.Family t := ⟨Y,fun hy => clear _ (sub hy),yr,yl,ya⟩
  exact F.infinite hc ⟨x,hx,p,hp,rfl⟩ hf

lemma small : S.Small := by
  intro c g hc hh
  by_contra! hn
  obtain ⟨t,x,p,ht,hx,hp,hc⟩ := S.exists_high hc hh hn
  exact S.impossible t {y | S.board.Clear t y} (fun _ h => h)
    (fun _ h => Board.Clear.right h) (fun _ h => Board.Clear.across h)
    (fun _ h => by rw [show 10 = 5+5 from rfl, iterate_add_apply, S.turn_high ht h, S.turn_high ht h])
    (fun _ h => .inl (S.turn_high ht h)) x hx p hp hc

/-- The weighted algebraic skeleton interface for the wheel-5 case is
inconsistent. -/
public theorem curvature_obstruction (S : Skeleton) : False := by
  obtain ⟨g,p,hc,hh,hp⟩ := S.seed_port
  let t := S.sign g p.base
  have hs := S.small
  exact S.impossible t {x | S.board.Clear t x ∧ S.Atomic t x}
    (fun _ h => h.1)
    (fun _ h => ⟨h.1.right, S.atomic_R h.1 h.2⟩)
    (fun _ h => ⟨h.1.across, S.atomic_A h.1 h.2⟩)
    (fun _ h => S.turn_small hs h.1)
    (fun _ h => S.separated hs h.1 h.2)
    (S.spike g p)
    ⟨S.spike_clear hs hc hh hp, S.atomic_spike t g p⟩
    p (by simp [spike]) hc

end OAI.Geometry.PlaneColoring.Skeleton

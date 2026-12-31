module

public import OAI.Geometry.PlaneColoring.Regal.ShiftedProjections

/-!
# Projection rules
-/

open OAI.Tactic

public section

namespace OAI.Geometry.PlaneColoring.Regal

open Fan Fan.Schema FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

variable {H : Cover} {x : ℂ} {s : Pipes.Score H} {a b : Color}
variable {θ φ ψ : ℝ} {k t u w : Bool}

lemma shine_at (hx : H.Crown x) (i : ℤ) :
    Shine s x θ t k ((s.sectors x hx).color i) ↔
      Lit ((s.sectors x hx).angle (if k then i+1 else i)) θ t := by
  refine ⟨?_,fun h => ⟨hx,i,rfl,h⟩⟩
  rintro ⟨_,j,e,h⟩
  cases k
  · exact Lit.congr_eq h (boundary_eq _ e)
  · exact Lit.congr_eq h (boundary_next_eq _ e)

lemma Shine.seat (h : Shine s x θ t k a) : H.Crown x ∧ a ∈ H.M x := by
  obtain ⟨hx,i,rfl,-⟩ := h
  exact ⟨hx,(s.sectors x hx).mem i⟩

lemma Shine.opp (h : Shine s x θ t k a) (e : ray φ = -ray θ) : ¬ Shine s x φ t k a := by
  obtain ⟨hx,i,rfl,l⟩ := h
  rw [shine_at,lit_opp_iff e,not_not]; exact l

lemma shine_either (hx : H.Crown x) (ha : a ∈ H.M x) (e : ray φ = -ray θ) :
    Shine s x θ t k a ∨ Shine s x φ t k a := by
  obtain ⟨i,rfl⟩ := (s.sectors x hx).mem_iff.mp ha
  rw [shine_at,shine_at,lit_opp_iff e]
  exact em _

lemma shine_next (hab : s.next x a b) : Shine s x θ t true a ↔ Shine s x θ t false b := by
  obtain ⟨hx,i,rfl,rfl⟩ := hab
  rw [shine_at,shine_at]
  rfl

lemma shine_convex (h : Ahead θ t φ u) (h' : Ahead φ u ψ w) (h'' : Ahead θ t ψ w)
    (l : Shine s x θ t k a) (r : Shine s x ψ w k a) :
    Shine s x φ u k a := by
  obtain ⟨hx,i,rfl,l⟩ := l
  exact (shine_at hx i).mpr (lit_convex h h' h'' l ((shine_at hx i).mp r))

lemma shine_some (s : Pipes.Score H) (hx : H.Crown x) (θ : ℝ) (t k : Bool) :
    ∃ a, Shine s x θ t k a := by
  obtain ⟨i,h⟩ := exists_touch (s.sectors x hx) θ t
  cases k
  · exact ⟨_,hx,i,rfl,h.lit⟩
  · exact ⟨_,(shine_at hx (i-1)).mpr (by simpa using h.lit)⟩

lemma tan_shine :
    Tan s x θ t a ↔ Shine s x θ t false a ∧ ¬ Shine s x θ t true a := by
  constructor
  · rintro ⟨hx,i,rfl,h⟩
    rw [shine_at,shine_at]
    exact ⟨Touch.lit h,Touch.not_lit h⟩
  · rintro ⟨⟨hx,i,rfl,l⟩,n⟩
    rw [shine_at] at n
    obtain ⟨j,h⟩ := exists_touch (s.sectors x hx) θ t
    exact ⟨hx,j,h.color_of_lit l n,h⟩

lemma Tan.unique (h : Tan s x θ t a) (k : Tan s x θ t b) : a = b := by
  obtain ⟨hx,i,rfl,h⟩ := h
  obtain ⟨_,j,rfl,k⟩ := k
  rw [Touch.unique h k]

lemma Tan.next (h : Tan s x θ false a) (k : Tan s x θ true b) (ne : a ≠ b) :
    s.next x a b := by
  obtain ⟨hx,i,rfl,h⟩ := h
  obtain ⟨_,j,rfl,k⟩ := k
  rcases Touch.change h k with rfl|rfl
  · exact (ne rfl).elim
  · exact ⟨hx,i,rfl,rfl⟩

lemma Tan.shine_after (h : Tan s x θ t a) (ha : Ahead θ t φ u) :
    Shine s x φ u false a ∨ Shine s x φ u true a := by
  obtain ⟨hx,i,rfl,h⟩ := h
  rw [shine_at,shine_at]
  exact Touch.lit_after h ha

namespace Plan
open MeshFacts
variable [H.Good] [H.HasParity] (p : Plan) (s : Pipes.Score H)

lemma shade_rules : ShadeRules (p.shade s) := by
  constructor
  case prev => exact p.nodes_rules s
  all_goals
    dsimp only [Stage.Rigid,Stage.All,shade,nodes,obs]
  case rigid_shine | rigid_tan =>
    intros; rename_i hv hd i j; rw [point_eq i j hv,angle_eq i j hd]
  case shine_seat => exact fun _ _ _ _ _ _ h => h.seat
  case shine_some =>
    intro v d t k i hc
    obtain ⟨a,h⟩ := shine_some s hc (p.angle i d) t k
    exact .intro a (by rwa [color_codeC])
  case shine_opp =>
    exact fun _ _ _ _ _ hd i h => h.opp ((p.frame s i).ray_angle_opp hd)
  case shine_either =>
    exact fun _ _ _ _ _ hd i h => shine_either h.1 h.2 ((p.frame s i).ray_angle_opp hd)
  case shine_next => exact fun _ _ _ _ _ _ e => (shine_next e).mp
  case shine_prev => exact fun _ _ _ _ _ _ e => (shine_next e).mpr
  case shine_convex =>
    intro v d t e u f w k a hd he hf h h' h'' i
    exact shine_convex (ahead_frame (p.frame s i) hd he h)
      (ahead_frame (p.frame s i) he hf h') (ahead_frame (p.frame s i) hd hf h'')
  case tan_shine =>
    intro v d t a i
    rw [tan_shine,not_and_or,not_not]
  case tan_some =>
    intro v d t i hc
    obtain ⟨n,h⟩ := exists_touch (s.sectors _ hc) (p.angle i d) t
    exact .intro _ ⟨hc,n,(color_codeC _).symm,h⟩
  case tan_unique => exact fun _ _ _ _ _ pair _ h k => pair.ne (h.unique k)
  case tan_change => exact fun _ _ _ _ pair _ h k => h.next k pair.ne
  case tan_then =>
    exact fun _ _ _ _ _ _ hd he ha i h => h.shine_after (ahead_frame (p.frame s i) hd he ha)

end Plan
end OAI.Geometry.PlaneColoring.Regal

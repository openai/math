module
public import OAI.Geometry.PlaneColoring.Band.Air.Definitions
public import OAI.Geometry.PlaneColoring.Band.NodePressure.Bounds

/-!
# Breeze criterion; auxiliary rules
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Air
open Book Pipes

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (c : CanonicalCosets)
variable [d.Good]

theorem breeze_wind (i x y k) :
    Breeze p i x y k →
    ∃ a b g h,
      Tests x.d y.d a b g h k ∧
      p.node.Pair i x.p a y.p ∧ p.node.Pair i x.p b y.q ∧
      p.node.Pair i x.q g y.p ∧ p.node.Pair i x.q h y.q := by
  rintro ⟨hx, hy, v, t₁, t₂, t₃, t₄, hf, rfl, rfl, rfl⟩
  have pair (a b : Ang) : p.node.Pair i (v.pipe a) (v.gap a b) (v.pipe b) :=
    PreferredFrames.node_pair.mpr ⟨v,a,b,hf,rfl,rfl,rfl⟩
  exact ⟨_,_,_,_, wind v v.x t₁ t₂ t₃ t₄ (ordered_gap hx) (ordered_gap hy),
    pair _ _, pair _ _, pair _ _, pair _ _⟩

theorem flight_find (e i x away q) :
    Flight A p c e i x away q →
    ∃ z u g r, Post A p c e i z u g ∧ x = here (A.square z) u g ∧
      away = spot (A.square z) u ∧
      (away = true →
        q = far (A.square z) u (target (A.square z) u) g r ∧
        Square.Two A p c e z u (canon d c ⟨i,g⟩) (target (A.square z) u) r) :=
  id

theorem draw_hits (i m n x) :
    Draw p i m n x →
    ∃ b : Bool,
      p.node.Pair i x.p x.d x.q ∧ ordered x ∧ (m = n → x.d = 0) ∧
      NodePressure.Covered d (d.get (if b then n else m)).mask x.p.idx ∧
      NodePressure.Covered d (d.get (if b then m else n)).mask x.q.idx := by
  rintro ⟨h,hx,hd,hp | hp⟩
  · exact ⟨false,h,hx,hd,hp⟩
  · exact ⟨true,h,hx,hd,hp⟩

theorem two_path [Sound] [CanonicalCosets.Good d c] (e z i b j a k) :
    Square.Two A p c e z i b j a →
    ∃ x, Square.reached A z k → Square.Two A p c e z i b k x ∧ Square.Two A p c e z j a k x := by
  intro h
  have hi : Square.reached A z i := by
    obtain ⟨_,_,_,⟨hi,_⟩,_⟩ := h
    exact hi
  have hj : Square.reached A z j := by
    obtain ⟨_,_,_,_,⟨hj,_⟩,_⟩ := h
    exact hj
  obtain ⟨r,rfl,rfl,rfl,hr⟩ := Square.two_extend A p c _ _ _ _ _ _ h
  exact ⟨_, fun hk =>
    ⟨Square.full_two A p c _ _ _ _ hr hi hk, Square.full_two A p c _ _ _ _ hr hj hk⟩⟩

end OAI.Geometry.PlaneColoring.Band.Air

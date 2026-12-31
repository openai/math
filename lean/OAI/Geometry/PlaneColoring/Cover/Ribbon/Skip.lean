module

public import OAI.Geometry.PlaneColoring.Cover.Knot.Hairpins
public import OAI.Geometry.PlaneColoring.Cover.Ribbon
public import OAI.Geometry.PlaneColoring.Cover.Ribbon.CapArc
public import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-!
# Short skips

Distances along a chain. In the three-step case the estimate uses caps.
-/

@[expose] public section
noncomputable section

open Set
open scoped RealInnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover.Ribbon

variable {H : Cover} {u p x q v : H.Knot}

structure Skip (u p x : H.Knot) : Prop where
  left : p.Adj u
  right : p.Adj x
  ne : u ≠ x

theorem nonempty_of_one {q : Palette} (h : q.card = 1) : q.Nonempty :=
  Finset.card_pos.mp (by rw [h]; decide)

namespace Skip
variable (h : Skip u p x)
include h

theorem symm : Skip x p u := ⟨h.right, h.left, h.ne.symm⟩

theorem lt : dist u.x x.x < 1 := p.arc.dist_lt h.left.mem h.right.mem

variable [H.Knots]

theorem tips : ∃ i, u.x = p.tip i ∧ x.x = p.tip (!i) := by
  obtain ⟨i, rfl, rfl⟩ := p.nbr_pair h.left h.right h.ne
  exact ⟨i, p.nbr_x _, p.nbr_x _⟩

theorem tip (i : Bool) : p.tip i = u.x ∨ p.tip i = x.x := by
  obtain ⟨j, h₁,h₂⟩ := h.tips
  rw [h₁,h₂]
  cases i <;> cases j <;> simp

theorem distinct : u.x ≠ x.x := by
  obtain ⟨i,h₁,h₂⟩ := h.tips
  rw [h₁,h₂]
  exact (p.arc.tip_injective _).ne (by cases i <;> decide)

/-- On S(u), cap for x has an endpoint `x - p` determined
by x's endpoint index (reversed) at p. -/
theorem cap : ∃ (C : Cap u.x x.x) (i : Bool),
    2 < C.b - C.a ∧ x.x = p.tip (!i) ∧
    C.dir i = x.x - p.x ∧ C.dir (!i) = p.x - u.x := by
  obtain ⟨i, hu, hx⟩ := h.tips
  have lo : 2 < p.arc.start + 3 - p.arc.stop := by
    unfold ShortArc.stop; linarith [p.arc.short]
  have hi := p.arc.lt
  simp only [Knot.tip, ShortArc.tip] at hu hx
  cases i
  · change u.x = p.x + ray p.arc.start at hu
    change x.x = p.x + ray p.arc.stop at hx
    have he : x.x - u.x = ray p.arc.stop + ray (p.arc.start + 3) := by
      rw [hu,hx,ray_add_three]; abel
    refine ⟨⟨_,_,lo.le, by linarith, he⟩, false, lo, hx, ?_, ?_⟩ <;>
      simp [Cap.dir, Cap.angle, hx, hu]
  · change u.x = p.x + ray p.arc.stop at hu
    change x.x = p.x + ray p.arc.start at hx
    have he : x.x - u.x = ray (p.arc.stop - 3) + ray p.arc.start := by
      rw [hu,hx,ray_sub_three]; abel
    have lo' : 2 < p.arc.start - (p.arc.stop - 3) := by linarith
    refine ⟨⟨_,_,lo'.le, by linarith, he⟩, true, lo', hx, ?_, ?_⟩ <;>
      simp [Cap.dir, Cap.angle, hx, hu]

theorem triple_comparison (g : Skip p x q) :
    (H.NPos p.x x.x → dist u.x q.x < 1) ∧
    (¬ H.NPos p.x x.x → 1 < dist u.x q.x) := by
  obtain ⟨C,i,-,hx,he,-⟩ := h.cap
  obtain ⟨j,hp,hq⟩ := g.tips
  rw [p.pos_iff x hx hp, hq, dist_comm]
  have hd : C.flip.dir i = ray (x.arc.ends j) := by
    rw [Cap.dir_flip, he, hp, Knot.tip, ShortArc.tip]
    abel
  have ne : x.arc.ends (!j) ≠ x.arc.ends j :=
    x.arc.ends_injective.ne (by cases j <;> decide)
  constructor
  · intro h
    obtain rfl : i = j := by cases i <;> cases j <;> first | rfl | contradiction
    exact C.flip.second i x.arc (x.arc.ends_mem _) hd ne
  · intro h
    have : i = (!j) := by simpa using congrArg Bool.not (not_not.mp h)
    subst i
    exact C.flip.first _ x.arc (x.arc.ends_mem _) hd ne

omit [H.Knots] in
theorem triple_bounds (g : Skip p x q) :
    u.x ≠ q.x ∧ dist u.x q.x < Real.sqrt 3 := by
  constructor
  · intro he
    exact h.lt.ne (by rw [he,g.right.symm.dist_eq])
  · have e : dist u.x q.x ^ 2 + dist x.x p.x ^ 2 =
        dist u.x p.x ^ 2 + dist x.x q.x ^ 2 + 2 * ⟪u.x - x.x, p.x - q.x⟫ := by
      simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right]
      ring
    rw [g.left.dist_eq,h.left.symm.dist_eq,g.right.dist_eq] at e
    have lt := real_inner_le_norm (u.x - x.x) (p.x - q.x)
    rw [← dist_eq_norm, ← dist_eq_norm] at lt
    apply Real.lt_sqrt_of_sq_lt
    linarith [(mul_le_of_le_one_right dist_nonneg g.lt.le).trans_lt h.lt]

theorem share : (u.P ∩ x.P).Nonempty := by
  by_cases hs : H.NPos u.x p.x ↔ H.NPos p.x x.x
  · obtain ⟨a,b,c,d,-,-,hl,hr⟩ := Knot.star h.left.symm h.right h.ne hs
    exact ⟨a, by simp [hl,hr]⟩
  · obtain ⟨a,b,c,d,-,-,hl,hr⟩ := Knot.hairpin h.left.symm h.right h.ne (by tauto)
    exact ⟨c, by simp [hl,hr]⟩

theorem four (g : Skip p x q) (k : Skip x q v) : dist u.x v.x ≤ 1 := by
  obtain ⟨c,hc⟩ := g.share
  obtain ⟨hp,hq⟩ := Finset.mem_inter.mp hc
  by_contra! hd
  exact H.straddle (q.arc.isConnected_trace _).isPreconnected (Knot.trace_subset_color hq)
    ⟨_, k.left.mem, h.lt⟩ ⟨_, k.right.mem, hd⟩ (Knot.trace_subset_color hp h.left.mem)

theorem backside {y : ℂ} (n : H.NTie p.x y) (hu : u.x ≠ y) (hx : x.x ≠ y) :
    H.Double p.x ∧ 1 < dist u.x y ∧ 1 < dist x.x y := by
  obtain ⟨r,i,e,rfl⟩ := n.exists_tip
  have ne : p ≠ r := by
    rintro rfl
    rcases h.tip i with hh|hh
    · exact hu hh.symm
    · exact hx hh.symm
  have hm : r.tip i ∈ p.arc.antipode.trace p.x := by
    rw [← r.arc_eq_antipode e ne.symm, ← e]
    exact r.arc.tip_mem _ _
  exact ⟨p.double_of_ne e.symm ne, p.arc.antipode_far h.left.mem hm,
    p.arc.antipode_far h.right.mem hm⟩

theorem table (i : Color) :
    (i ∈ p.P → ((i ∈ u.P ↔ i ∈ x.P) ↔ (H.NPos u.x p.x ↔ H.NPos p.x x.x))) ∧
    (i ∈ p.R → ((i ∈ u.P ↔ i ∈ x.P) ↔ ¬(H.NPos u.x p.x ↔ H.NPos p.x x.x))) := by
  have disj : i ∈ p.P → i ∉ p.R := fun hi => Finset.disjoint_left.mp p.crown.narrow_disjoint hi
  by_cases hs : H.NPos u.x p.x ↔ H.NPos p.x x.x
  · obtain ⟨a,b,c,d,hp,hr,hl,hx⟩ := Knot.star h.left.symm h.right h.ne hs
    have ne := Palette.ne_of_eq_pair p.crown.wide_card hr
    simp only [hp, hr, hl, hx, Finset.mem_insert, Finset.mem_singleton] at disj ⊢
    grind only
  · obtain ⟨a,b,c,d,hp,hr,hl,hx⟩ := Knot.hairpin h.left.symm h.right h.ne (by tauto)
    have ne := Palette.ne_of_eq_pair p.crown.narrow_card hp
    simp only [hp, hr, hl, hx, Finset.mem_insert, Finset.mem_singleton] at disj ⊢
    grind only

end Skip

end OAI.Geometry.PlaneColoring.Cover.Ribbon

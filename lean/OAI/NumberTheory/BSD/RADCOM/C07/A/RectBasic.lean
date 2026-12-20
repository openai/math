module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Rect
public import OAI.NumberTheory.BSD.RADCOM.C07.A.SyntaxBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank

/-!
# Rectangles on a net

Conversion of paired generators (`Grant`s) to arbitrary
rectangles on a subset of axes. Order and rank APIs.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

variable {Λ L : Type*} {sh : Shape} {p : Pairing Λ}
  {s s' Y Z : Finset ℕ} {i j : ℕ} {r r' : Grant Λ} {B B' : Box}

namespace Shape
@[simp] theorem inl_axes : Sum.inl i ∈ sh.axes ↔ i ∈ sh.Y := by simp [axes]
@[simp] theorem inr_axes : Sum.inr i ∈ sh.axes ↔ i ∈ sh.Z := by simp [axes]
@[simp] theorem width_inl : sh.width (.inl i) = sh.a i := rfl
@[simp] theorem width_inr : sh.width (.inr i) = sh.c i := rfl
end Shape

namespace Pairing
@[simp] theorem inl_axes : Sum.inl i ∈ p.axes s ↔ i ∈ s := by simp [axes]
@[simp] theorem inr_axes : Sum.inr j ∈ p.axes s ↔ ∃ i ∈ s, p.j i = j := by simp [axes]
theorem inr_j_axes (p : Pairing Λ) (hi : i ∈ s) : Sum.inr (p.j i) ∈ p.axes s :=
  inr_axes.mpr ⟨i,hi,rfl⟩

theorem axes_mono (p : Pairing Λ) (h : s ⊆ s') : p.axes s ⊆ p.axes s' := by
  rintro (i|j) hk
  · exact inl_axes.mpr (h (inl_axes.mp hk))
  · obtain ⟨i,hi,rfl⟩ := inr_axes.mp hk
    exact inr_j_axes p (h hi)

namespace Valid

theorem inv_j (hp : p.Valid Y Z) (hi : i ∈ p.s) : p.inv (p.j i) = i :=
  hp.inj.leftInvOn_invFunOn hi

theorem axes (hp : p.Valid sh.Y sh.Z) (hs : s ⊆ p.s) :
    p.axes s ⊆ sh.axes := by
  rintro (i|j) hk
  · exact Shape.inl_axes.mpr (hp.left (hs (inl_axes.mp hk)))
  · obtain ⟨i,hi,rfl⟩ := inr_axes.mp hk
    exact Shape.inr_axes.mpr (hp.right i (hs hi))

theorem axes_disjoint (hp : p.Valid Y Z) (hs : s ⊆ p.s) (hs' : s' ⊆ p.s)
    (hd : Disjoint s s') : Disjoint (p.axes s) (p.axes s') := by
  refine Finset.disjoint_left.mpr ?_
  rintro (i|j) h h'
  · exact Finset.disjoint_left.mp hd (inl_axes.mp h) (inl_axes.mp h')
  · obtain ⟨i,hi,rfl⟩ := inr_axes.mp h
    obtain ⟨i',hi',he⟩ := inr_axes.mp h'
    cases hp.inj (hs' hi') (hs hi) he
    exact Finset.disjoint_left.mp hd hi hi'

theorem prod_axes {R : Type*} [CommMonoid R] (hp : p.Valid Y Z) (hs : s ⊆ p.s)
    (f : ℕ ⊕ ℕ → R) :
    ∏ k ∈ p.axes s, f k = ∏ i ∈ s, f (.inl i) * f (.inr (p.j i)) := by
  rw [Pairing.axes, Finset.prod_disjSum, Finset.prod_mul_distrib, Finset.prod_image]
  exact hp.inj.mono hs

end Valid
end Pairing

namespace Grant

@[simp] theorem b_toRect : (r.toRect p s).b = r.b := rfl
@[simp] theorem axes_toRect : (r.toRect p s).axes = p.axes s := rfl

@[simp] theorem g_toRect_inl : (r.toRect p s).g (.inl i) = r.g i := rfl
@[simp] theorem d_toRect_inl : (r.toRect p s).d (.inl i) = r.y i := rfl

theorem g_toRect_inr (hp : p.Valid Y Z) (hi : i ∈ p.s) :
    (r.toRect p s).g (.inr (p.j i)) = p.tag i (r.g i) := by simp [toRect, hp.inv_j hi]
theorem d_toRect_inr (hp : p.Valid Y Z) (hi : i ∈ p.s) :
    (r.toRect p s).d (.inr (p.j i)) = r.z i := by simp [toRect, hp.inv_j hi]

theorem Valid.toRect (hr : r.Valid B s) (hp : p.Valid sh.Y sh.Z) (hs : s ⊆ p.s) :
    (r.toRect p s).Valid B sh.axes := by
  refine ⟨hr.sub, hp.axes hs, ?_⟩
  rintro (i|j) hk
  · exact hr.y i (Pairing.inl_axes.mp hk)
  · obtain ⟨i,hi,rfl⟩ := Pairing.inr_axes.mp hk
    rw [d_toRect_inr hp (hs hi)]
    exact hr.z i hi

end Grant

variable {R R' : Rect Λ}

theorem Rect.Valid.mono {A A' : Finset (ℕ ⊕ ℕ)} (h : R.Valid B A)
    (hb : B ≤ B') (ha : A ⊆ A') : R.Valid B' A' :=
  ⟨h.sub.trans hb, h.axes.trans ha, h.nonneg⟩

namespace Net

variable {n : Net Λ L} {u : L} {k : ℕ ⊕ ℕ}

@[simp] theorem packet_inl : n.packet (.inl i) = n.y i := rfl
@[simp] theorem packet_inr : n.packet (.inr i) = n.z i := rfl

variable [Lattice L]

theorem anyRect_le_iff : n.anyRect R ≤ u ↔ n.box R.b ≤ u ∧
    ∀ i ∈ R.axes, n.packet i (R.g i) (R.d i) ≤ u :=
  packetRect_le_iff

theorem box_le_anyRect : n.box R.b ≤ n.anyRect R :=
  (anyRect_le_iff.mp le_rfl).1

theorem le_anyRect (hk : k ∈ R.axes) :
    n.packet k (R.g k) (R.d k) ≤ n.anyRect R :=
  (anyRect_le_iff.mp le_rfl).2 k hk

theorem rect_le_iff : n.rect p s r ≤ u ↔ n.box r.b ≤ u ∧
    (∀ i ∈ s, n.y i (r.g i) (r.y i) ≤ u) ∧
    (∀ i ∈ s, n.z (p.j i) (p.tag i (r.g i)) (r.z i) ≤ u) := by
  simp [rect, forall_and]

theorem rect_le (hb : n.box r.b ≤ u)
    (hy : ∀ i ∈ s, n.y i (r.g i) (r.y i) ≤ u)
    (hz : ∀ i ∈ s, n.z (p.j i) (p.tag i (r.g i)) (r.z i) ≤ u) :
    n.rect p s r ≤ u :=
  rect_le_iff.mpr ⟨hb, hy, hz⟩

theorem box_le_rect : n.box r.b ≤ n.rect p s r :=
  (rect_le_iff.mp le_rfl).1
theorem y_le_rect (hi : i ∈ s) : n.y i (r.g i) (r.y i) ≤ n.rect p s r :=
  (rect_le_iff.mp le_rfl).2.1 _ hi
theorem z_le_rect (hi : i ∈ s) :
    n.z (p.j i) (p.tag i (r.g i)) (r.z i) ≤ n.rect p s r :=
  (rect_le_iff.mp le_rfl).2.2 _ hi

theorem rect_subset (hs : s ⊆ s') : n.rect p s r ≤ n.rect p s' r :=
  rect_le box_le_rect (fun _ hi => y_le_rect (hs hi)) (fun _ hi => z_le_rect (hs hi))

@[simp] theorem rect_empty : n.rect p ∅ r = n.box r.b := rfl

theorem rect_insert : n.rect p (insert i s) r =
    (n.y i (r.g i) (r.y i) ⊔ n.z (p.j i) (p.tag i (r.g i)) (r.z i)) ⊔ n.rect p s r :=
  fjoin_insert ..

theorem rect_union : n.rect p (s ∪ s') r = n.rect p s r ⊔ n.rect p s' r :=
  fjoin_union ..

theorem rect_singleton : n.rect p {i} r =
    n.box r.b ⊔ n.y i (r.g i) (r.y i) ⊔ n.z (p.j i) (p.tag i (r.g i)) (r.z i) := by
  rw [rect, fjoin_singleton, sup_comm, ← sup_assoc]

theorem rect_congr (hb : r.b = r'.b) (hg : ∀ i ∈ s, r.g i = r'.g i)
    (hy : ∀ i ∈ s, r.y i = r'.y i) (hz : ∀ i ∈ s, r.z i = r'.z i) :
    n.rect p s r = n.rect p s r' := by
  simp only [rect, hb]
  exact fjoin_congr fun i hi => by rw [hg i hi, hy i hi, hz i hi]

theorem anyRect_toRect (hp : p.Valid Y Z) (hs : s ⊆ p.s) :
    n.anyRect (r.toRect p s) = n.rect p s r := by
  apply le_antisymm
  · refine anyRect_le_iff.mpr ⟨box_le_rect, ?_⟩
    rintro (i|j) hk
    · exact y_le_rect (Pairing.inl_axes.mp hk)
    · obtain ⟨i,hi,rfl⟩ := Pairing.inr_axes.mp hk
      rw [Grant.g_toRect_inr hp (hs hi), Grant.d_toRect_inr hp (hs hi)]
      exact z_le_rect hi
  · refine rect_le (box_le_anyRect (R := r.toRect p s)) ?_ ?_
    · exact fun i hi => le_anyRect (R := r.toRect p s) (k := .inl i) (Pairing.inl_axes.mpr hi)
    · intro i hi
      have h := le_anyRect (n := n) (R := r.toRect p s) (p.inr_j_axes hi)
      rw [Grant.g_toRect_inr hp (hs hi), Grant.d_toRect_inr hp (hs hi)] at h
      exact h


namespace Basic

variable (h : n.Basic B sh)
include h

theorem le : n.lo ≤ n.hi := h.fans.le

theorem fan (hk : k ∈ sh.axes) : IsFan n.lo n.hi (sh.width k) (n.packet k) :=
  h.fans.fan hk
theorem fan_y (hi : i ∈ sh.Y) : IsFan n.lo n.hi (sh.a i) (n.y i) :=
  h.fan (Shape.inl_axes.mpr hi)
theorem fan_z (hi : i ∈ sh.Z) : IsFan n.lo n.hi (sh.c i) (n.z i) :=
  h.fan (Shape.inr_axes.mpr hi)
theorem width_pos (hk : k ∈ sh.axes) : 0 < sh.width k := (h.fan hk).pos
theorem a_pos (hi : i ∈ sh.Y) : 0 < sh.a i := (h.fan_y hi).pos
theorem c_pos (hi : i ∈ sh.Z) : 0 < sh.c i := (h.fan_z hi).pos

theorem anyRect_mem (hR : R.Valid B sh.axes) :
    n.anyRect R ∈ Set.Icc n.lo n.hi :=
  h.fans.packetRect_mem (h.grid.bound hR.sub) hR.axes ..

theorem anyRect_le (hR : R.Valid B sh.axes)
    (hb : R'.b ≤ R.b) (ha : R.axes ⊆ R'.axes)
    (hg : ∀ k ∈ R.axes, R.g k = R'.g k)
    (hd : ∀ k ∈ R.axes, R'.d k ≤ R.d k) :
    n.anyRect R ≤ n.anyRect R' := by
  refine anyRect_le_iff.mpr ⟨(h.grid.anti hb hR.sub).trans box_le_anyRect, ?_⟩
  intro k hk
  rw [hg k hk]
  exact ((h.fan (hR.axes hk)).anti _ (hd k hk)).trans (le_anyRect (ha hk))

end Basic

variable [InfSet L] [SupSet L] {rank : L → ℝ} {m : ℝ}

theorem Uniform.rank_anyRect [Infinite Λ] (h : n.Uniform B sh rank m)
    (hR : R.Valid B sh.axes) :
    rank n.hi - rank (n.anyRect R) = m * R.b.mass *
      ∏ k ∈ R.axes, min (R.d k) (sh.width k) / sh.width k := by
  rw [anyRect, h.fans.rank_packetRect h.isRank.toIsValOn (h.stable hR.sub) hR.axes,
    h.mass.mass hR.sub]
  exact congrArg _ (Finset.prod_congr rfl fun k hk => by rw [max_eq_left (hR.nonneg k hk)])

namespace Law

variable (h : n.Law B sh rank m p)
include h

theorem vert (hi : i ∈ p.s) : IsFan n.lo n.hi (sh.a i) (n.y i) :=
  h.fan_y (h.pairing.left hi)
theorem horiz (hi : i ∈ p.s) : IsFan n.lo n.hi (sh.c (p.j i)) (n.z (p.j i)) :=
  h.fan_z (h.pairing.right i hi)

theorem cap_pos (hi : i ∈ p.s) (v : ℝ) : 0 < sh.cap p i v :=
  Cones.cap_pos (h.vert hi).pos (h.horiz hi).pos v
theorem continuous_cap (hi : i ∈ p.s) : Continuous (sh.cap p i) :=
  Cones.continuous_cap (h.vert hi).pos (h.horiz hi).pos

theorem rect_eq (hs : s ⊆ p.s) :
    n.rect p s r = n.anyRect (r.toRect p s) :=
  (anyRect_toRect h.pairing hs).symm

theorem rect_mem' (hs : s ⊆ p.s) (hb : r.b ≤ B) :
    n.rect p s r ∈ Set.Icc n.lo n.hi := by
  refine ⟨(h.grid.bound hb).1.trans box_le_rect, ?_⟩
  exact rect_le (h.grid.bound hb).2
    (fun _ hi => (h.vert (hs hi)).le_hi ..)
    (fun _ hi => (h.horiz (hs hi)).le_hi ..)

theorem rect_mem (hs : s ⊆ p.s) (hr : r.Valid B s) :
    n.rect p s r ∈ Set.Icc n.lo n.hi :=
  h.rect_mem' hs hr.sub

theorem rect_mono (hs : s ⊆ p.s) (hb : r.b ≤ B)
    (hb' : r'.b ≤ r.b) (hs' : s ⊆ s')
    (hg : ∀ i ∈ s, r.g i = r'.g i)
    (hy : ∀ i ∈ s, r'.y i ≤ r.y i)
    (hz : ∀ i ∈ s, r'.z i ≤ r.z i) :
    n.rect p s r ≤ n.rect p s' r' := by
  refine rect_le ((h.grid.anti hb' hb).trans box_le_rect) ?_ ?_
  · intro i hi
    rw [hg i hi]
    exact ((h.vert (hs hi)).anti _ (hy i hi)).trans (y_le_rect (hs' hi))
  · intro i hi
    rw [hg i hi]
    exact ((h.horiz (hs hi)).anti _ (hz i hi)).trans (z_le_rect (hs' hi))

theorem rank_rect [Infinite Λ] (hs : s ⊆ p.s) (hr : r.Valid B s) :
    rank n.hi - rank (n.rect p s r) = m * r.b.mass *
      ∏ i ∈ s, (min (r.y i) (sh.a i) / sh.a i) *
        (min (r.z i) (sh.c (p.j i)) / sh.c (p.j i)) := by
  rw [h.rect_eq hs, h.rank_anyRect (hr.toRect h.pairing hs), Grant.b_toRect, Grant.axes_toRect,
    h.pairing.prod_axes hs]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [Grant.d_toRect_inr h.pairing (hs hi)]
    rfl

end Law
end Net
end OAI.NumberTheory.BSD.RADCOM.Cones

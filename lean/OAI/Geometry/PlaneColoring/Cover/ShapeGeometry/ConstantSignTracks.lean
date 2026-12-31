module

public import OAI.Geometry.PlaneColoring.Cover.KnotPartition

/-!
# Tracks along chains of constant sign

The two parities of traces form two connected sets in one color. Each has
diameter at most one; the cross distances are controlled by the sign.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

open OAI.Combinatorics.DegreeTwo
namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

variable {H : Cover}

structure Spokes (H : Cover) where
  g : H.Chain
  constant (i j) : g.pos i ↔ g.pos j
  center : Color
  label : ℤ → Color
  P (i) : (g i).P = {center, label i}
  R (i) : (g i).R = {label (i-1), label (i+1)}

namespace Spokes

lemma make [H.Knots] (g : H.Chain) (h : ∀ i j, g.pos i ↔ g.pos j) :
    ∃ S : Spokes H, S.g = g := by
  have heq (i) : H.NPos (g (i-1)).x (g i).x ↔ H.NPos (g i).x (g (i+1)).x := by
    simpa only [Cover.Chain.pos, sub_add_cancel] using h (i-1) i
  choose a b c d center _ left right using fun i =>
    Knot.star (g.adj_prev i).symm (g.adj i) (g.nonbacktracking i) (heq i)
  have same (i) : a i = a (i+1) := by
    apply shared_unique (g.adj i)
    · rw [center]; exact pair_left ..
    · rw [right]; exact pair_left ..
    · simpa only [add_sub_cancel_right] using
        (show a (i+1) ∈ (g (i+1-1)).P from by rw [left]; exact pair_left ..)
    · rw [center]; exact pair_left ..

  have fix (i) : a i = a 0 :=
    step_ind (P := fun i => a i = a 0) (fun j => by rw [same j]) (i:=0) rfl i
  have P (i) : (g i).P = {a 0, b i} := by rw [center,fix i]
  refine ⟨⟨g,h,a 0,b,P,fun i => ?_⟩,rfl⟩
  exact Two.star_R ⟨g.adj_prev i,g.adj i,g.nonbacktracking i⟩ (heq i) (P _) (P _) (P _)

variable (S : Spokes H) {p q : ℤ} {k l : Knot H} {x y : ℂ}

abbrev all : Set (Knot H) := range S.g
def nodes (p : ℤ) := S.g '' {i | i%2=p}

/-- Traces centered on nodes p, so vertices opposite. -/
def track (p : ℤ) := ⋃ k ∈ S.nodes p, k.trace
def ring := S.track 0 ∪ S.track 1

lemma nodes_sub : S.nodes p ⊆ S.all := image_subset_range ..

lemma all_eq : S.all = S.nodes 0 ∪ S.nodes 1 := by
  refine Subset.antisymm ?_ (union_subset S.nodes_sub S.nodes_sub)
  rintro _ ⟨i,rfl⟩
  rcases show i%2=0 ∨ i%2=1 from by omega with h|h
  · exact .inl ⟨_,h,rfl⟩
  · exact .inr ⟨_,h,rfl⟩

lemma track_side (hk : k ∈ S.nodes p) : k.trace ⊆ S.track p :=
  subset_biUnion_of_mem hk

lemma ring_side (hk : k ∈ S.all) : k.trace ⊆ S.ring := by
  rw [S.all_eq] at hk
  exact hk.elim (fun h => (S.track_side h).trans subset_union_left)
    (fun h => (S.track_side h).trans subset_union_right)

lemma center_mem (hk : k ∈ S.all) : S.center ∈ k.P := by
  obtain ⟨i,rfl⟩ := hk; rw [S.P]; exact pair_left ..

lemma color (p) : S.track p ⊆ H S.center :=
  iUnion₂_subset fun k hk _ hx => H.mem_M.mp (k.covers hx (S.center_mem (S.nodes_sub hk)))

lemma conn (hp : p=0 ∨ p=1) : IsPreconnected (S.track p) := by
  have : S.track p = ⋃ i : ℤ, (S.g (2*i+p)).trace := by
    refine Subset.antisymm (iUnion₂_subset ?_)
      (iUnion_subset (fun i => S.track_side ⟨_,show (2*i+p)%2=p by omega,rfl⟩))
    rintro _ ⟨i,hi,rfl⟩
    change i%2=p at hi
    intro _ hx
    refine mem_iUnion.mpr ⟨i/2,?_⟩
    rw [show 2*(i/2)+p=i by omega]
    exact hx
  rw [this]
  refine IsPreconnected.iUnion_of_chain
    (fun i => ((S.g _).arc.isConnected_trace _).isPreconnected) fun i => ?_
  rw [Order.succ_eq_add_one, show 2*(i+1)+p=2*i+p+1+1 by omega]
  exact ⟨_, (S.g.adj _).mem, (S.g.adj _).symm.mem⟩

lemma diam_zero (hx : x ∈ S.track 0) (hy : y ∈ S.track 0) : dist x y ≤ 1 :=
  H.dist_le_one (S.conn (.inl rfl)) (S.color _) hx hy

lemma diam_one (hx : x ∈ S.track 1) (hy : y ∈ S.track 1) : dist x y ≤ 1 :=
  H.dist_le_one (S.conn (.inr rfl)) (S.color _) hx hy

variable [H.Knots]

lemma adj_node (sum : p + q = 1) (hk : k ∈ S.nodes p) (h : k.Adj l) : l ∈ S.nodes q := by
  obtain ⟨i,hi,rfl⟩ := hk
  change i%2=p at hi
  rcases (S.g.adj_iff ..).mp h with rfl|rfl
  · exact ⟨_,show (i+1)%2 = q by omega,rfl⟩
  · exact ⟨_,show (i-1)%2 = q by omega,rfl⟩

lemma adj_mem (hk : k ∈ S.all) (h : k.Adj l) : l ∈ S.all := by
  obtain ⟨_,rfl⟩ := hk
  rcases (S.g.adj_iff ..).mp h with rfl|rfl <;> exact mem_range_self _

lemma track_node (sum : p + q = 1) (hk : k ∈ S.nodes p) : k.x ∈ S.track q :=
  S.track_side (S.adj_node sum hk (k.adj_nbr false)) (k.adj_nbr false).symm.mem

lemma track_even (hk : k ∈ S.nodes 0) : k.x ∈ S.track 1 := S.track_node rfl hk
lemma track_odd (hk : k ∈ S.nodes 1) : k.x ∈ S.track 0 := S.track_node rfl hk

lemma ring_node (hk : k ∈ S.all) : k.x ∈ S.ring :=
  S.ring_side (S.adj_mem hk (k.adj_nbr false)) (k.adj_nbr false).symm.mem

lemma zero : (S.g 0).x ∈ S.track 1 := S.track_even ⟨0,rfl,rfl⟩
lemma three : (S.g 3).x ∈ S.track 0 := S.track_odd ⟨3,rfl,rfl⟩

lemma finite [H.Good] [H.HasParity] : S.all.Finite := by
  refine (finite_knots H ((isCompact_closedBall (S.g 0).x 1).union
    (isCompact_closedBall (S.g 3).x 1))).subset fun k hk => ?_
  rcases S.ring_node hk with h|h
  · exact Or.inr (S.diam_zero h S.three)
  · exact Or.inl (S.diam_one h S.zero)

lemma closed [H.Good] [H.HasParity] (p) : IsClosed (S.track p) :=
  (S.finite.subset S.nodes_sub).isClosed_biUnion (fun k _ => (k.arc.isCompact_trace _).isClosed)

variable [H.Ribbon]

lemma dichotomy :
    (S.g.pos 0 ∧ ∀ x ∈ S.track 1, ∀ y ∈ S.track 0, dist x y ≤ 1) ∨
    (¬S.g.pos 0 ∧ ∀ x ∈ S.track 1, ∀ y ∈ S.track 0, 1 ≤ dist x y) := by
  obtain ⟨_,_,pos,neg⟩ := Ribbon.triple_dists S.g 0
  rw [S.constant _ 0] at pos neg
  rcases H.dist_dichotomy (S.conn (.inr rfl)) (S.color _) (S.conn (.inl rfl)) (S.color _)
    with d|d
  · exact .inl ⟨of_not_not (fun n => (neg n).not_ge (d _ S.zero _ S.three)),d⟩
  · exact .inr ⟨fun p => (pos p).not_ge (d _ S.zero _ S.three),d⟩

end Spokes
end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

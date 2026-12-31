module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.ChainInduction
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.CircleSides

/-!
# The pattern of a pod pair

Index the six knots in a mixed chain following the sign pattern. Read off
incidences, labels via stars and hairpins, and metric comparisons via
the chain three-step estimates.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

open OAI.Combinatorics.DegreeTwo
namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

variable {H : Cover}

/-- Two triangles alternating along a six-cycle, with indicated signs on all edges.
In knot order one travels root → leg₀ → ear₀ → base → ear₁ → leg₁ → root.
The first triangle has vertices root, ear₀, ear₁. -/
structure Pattern (H : Cover) where
  root : Knot H
  base : Knot H
  ear : Bool → Knot H
  leg : Bool → Knot H
  i : Bool
  ear_inj : Function.Injective ear
  leg_inj : Function.Injective leg
  r (b) : root.Adj (leg b)
  m (b) : (leg b).Adj (ear b)
  e (b) : (ear b).Adj base
  sr (b) : H.NPos root.x (leg b).x ↔ i = true
  sm (b) : H.NPos (leg b).x (ear b).x ↔ i ≠ true
  se (b) : H.NPos (ear b).x base.x ↔ i = true

lemma Two.rev {k u v : Knot H} (h : Two k u v) : Two k v u :=
  ⟨h.right,h.left,h.ne.symm⟩

variable [H.Knots]

namespace Pattern

variable (P : Pattern H)

def swap : Pattern H where
  root := P.base
  base := P.root
  ear := P.leg
  leg := P.ear
  i := P.i
  ear_inj := P.leg_inj
  leg_inj := P.ear_inj
  r b := (P.e b).symm
  m b := (P.m b).symm
  e b := (P.r b).symm
  sr b := (P.e b).ntie.toCTie.npos_symm.symm.trans (P.se b)
  sm b := (P.m b).ntie.toCTie.npos_symm.symm.trans (P.sm b)
  se b := (P.r b).ntie.toCTie.npos_symm.symm.trans (P.sr b)

omit [H.Knots] in
lemma root_two {b c} (ne : b ≠ c) : Two P.root (P.leg b) (P.leg c) :=
  ⟨P.r b,P.r c,P.leg_inj.ne ne⟩

omit [H.Knots] in
lemma flip (b) : H.NPos P.root.x (P.leg b).x ↔ ¬H.NPos (P.leg b).x (P.ear b).x :=
  (P.sr b).trans (((P.sm b).not.trans not_not).symm)

lemma leg_two (b) : Two (P.leg b) P.root (P.ear b) := by
  refine ⟨(P.r b).symm,P.m b,fun h => ?_⟩
  have g := P.flip b
  rw [← h, (P.r b).ntie.toCTie.npos_symm] at g
  exact iff_not_self g

lemma ear_single (b) : ¬H.Double (P.ear b).x := by
  intro d
  have n := (P.se b).mp ((P.e b).ntie.pos_of_double d)
  have m := (P.m b).ntie.toCTie.npos_symm.mpr ((P.m b).symm.ntie.pos_of_double d)
  exact (P.sm b).mp m n

def verts := insert P.root (range P.ear)

omit [H.Knots] in
lemma root_vert : P.root ∈ P.verts := .inl rfl
omit [H.Knots] in
lemma ear_vert (b) : P.ear b ∈ P.verts := .inr (mem_range_self _)

lemma opposite {v s : Knot H} (hv : v ∈ P.verts) (h : v.Adj s) : s ∈ P.swap.verts := by
  rcases hv with rfl|⟨b,rfl⟩
  · rcases (P.root_two (b := false) (c := true) (by decide)).only h with rfl|rfl
    · exact P.swap.ear_vert false
    · exact P.swap.ear_vert true
  · rcases (P.swap.leg_two b).only h with rfl|rfl
    · exact P.swap.root_vert
    · exact P.swap.ear_vert b

lemma common {v w : Knot H} (hv : v ∈ P.verts) (hw : w ∈ P.verts) (ne : v ≠ w) :
    ∃ s, Two s v w := by
  rcases hv with rfl|⟨b,rfl⟩ <;> rcases hw with rfl|⟨c,rfl⟩
  · contradiction
  · exact ⟨_,P.leg_two c⟩
  · exact ⟨_,P.m b,(P.r b).symm,ne⟩
  · exact ⟨_,(P.e b).symm,(P.e c).symm,ne⟩

lemma inj_verts : InjOn Knot.x P.verts :=
  fun _ hv _ hw e => by
    by_contra ne
    obtain ⟨_,h⟩ := P.common hv hw ne
    exact h.ne_x e

lemma verts_dist {v w} (hv : v ∈ P.verts) (hw : w ∈ P.verts) : dist v.x w.x < 1 := by
  by_cases e : v = w
  · rw [e, dist_self]; exact zero_lt_one
  obtain ⟨_,h⟩ := P.common hv hw e
  exact h.lt

lemma disjoint : Disjoint P.verts P.swap.verts := by
  refine disjoint_left.mpr fun v hv gv => ?_
  have g := v.adj_nbr false
  exact (P.verts_dist hv (P.swap.opposite gv g)).ne g.dist_eq

/-! Labels `a` (center), `b` (fill), `w` (root wide colors). -/

structure Labels (a b : Color) (w : Bool → Color) : Prop where
  root : P.root.P = {a,b}
  leg (t) : (P.leg t).P = {a,w t}

lemma star_sign : H.NPos (P.leg false).x P.root.x ↔ H.NPos P.root.x (P.leg true).x := by
  rw [← (P.r false).ntie.toCTie.npos_symm, P.sr, P.sr]

lemma labels : ∃ a b w, P.Labels a b w := by
  obtain ⟨a,b,c,d,r,_,l,l'⟩ := Knot.star (P.r false).symm (P.r true)
    (P.leg_inj.ne (by decide)) P.star_sign
  exact ⟨a,b,(fun t => cond t d c),r,
    fun | false => l | true => l'⟩

namespace Labels

variable {P} {a b : Color} {w : Bool → Color} (h : P.Labels a b w)
include h

lemma wide : P.root.R = {w false,w true} :=
  (P.root_two (by decide)).star_R P.star_sign h.root (h.leg false) (h.leg true)

lemma around (t) : (P.ear t).P = {b,w t} ∧ ∃ c, (P.leg t).R = {b,c} := by
  obtain ⟨e,r⟩ := (P.leg_two t).hairpin (P.flip t) (h.leg t) h.root
  exact ⟨e.trans (Finset.pair_comm ..),r⟩

lemma swap : P.swap.Labels b a w := by
  refine ⟨?_, fun t => (h.around t).1⟩
  -- second hairpin, traveling leg to base
  have two : Two (P.ear false) (P.leg false) P.base :=
    (P.swap.leg_two false).rev
  exact (two.hairpin ((P.sm false).trans (P.se false).not.symm)
    ((h.around false).1.trans (Finset.pair_comm ..))
    ((h.leg false).trans (Finset.pair_comm ..))).1

end Labels

variable [H.Ribbon]

private lemma path3 {a b c d : Knot H} (f : Two b a c) (g : Two c b d)
    {i : Bool} (s : H.NPos b.x c.x ↔ i = true) :
    a.x ∈ side d.x i ∧ dist a.x d.x < Real.sqrt 3 := by
  obtain ⟨w,rfl,rfl⟩ := Walk.exists_step f.right
  have ea : a = w (-1) :=
    ((w.adj_iff 0 _).mp f.left).resolve_left f.ne
  have ed : d = w 2 :=
    ((w.adj_iff 1 _).mp g.right).resolve_right g.ne.symm
  obtain ⟨_,h,hp,hn⟩ := Ribbon.triple_dists w (-1)
  rw [ea,ed]
  refine ⟨?_,h⟩
  cases i
  · exact hn (fun p => Bool.false_ne_true (s.mp p))
  · exact hp (s.mpr rfl)

lemma root_dist :
    P.root.x ∈ side P.base.x (!P.i) ∧ dist P.root.x P.base.x < Real.sqrt 3 :=
  path3 (P.leg_two false) (P.swap.leg_two false).rev
    ((P.sm false).trans (by cases P.i <;> decide))

lemma ear_side {b c} (ne : b ≠ c) :
    (P.ear b).x ∈ side (P.leg c).x P.i :=
  (path3 (P.leg_two b).rev (P.root_two ne)
    ((P.r b).ntie.toCTie.npos_symm.symm.trans (P.sr b))).1

end Pattern
end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

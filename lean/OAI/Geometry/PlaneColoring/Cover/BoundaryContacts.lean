module

public import OAI.Geometry.PlaneColoring.Cover.DoubleJunctions

/-!
# Boundary contacts

Away from vertices a meeting of traces is necessarily a tangency. The
combined colors cannot belong to any blocker, so number at most three.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open ShapeGeometry

variable {H : Cover} {x : ℂ}

namespace Knot

lemma sh_no_blocker (k : Knot H) (hx : x ∈ k.body) {p : Palette} (h : H.Blocker x p) :
    Disjoint k.P p := by
  refine Finset.disjoint_left.mpr fun a hak hap => ?_
  obtain ⟨t,r⟩ := h.letter
  let U := Ioo (t-1) (t+1) ∩ {s | H.M (x + ray s) = p}
  have m : U ∈ 𝓝 t :=
    inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) r
  have inj : InjOn (fun s => x + ray s) U := by
    rintro u ⟨⟨ulo,uhi⟩,_⟩ v ⟨⟨vlo,vhi⟩,_⟩ eq
    exact ray_inj (abs_lt.mpr ⟨by linarith,by linarith⟩) (add_left_cancel eq)
  refine ((infinite_of_mem_nhds t m).image inj)
    (((finite_singleton (x+(x-k.x))).insert k.x).subset ?_)
  rintro _ ⟨s,hs,rfl⟩
  exact k.sh_reflected hx (dist_add_ray ..) hak
    ((show H.M (x+ray s) = p from hs.2).symm ▸ hap)

variable [H.Knots]

lemma sh_pair_point (k : Knot H) : ∃ x ∈ k.body, H.M x = k.P := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr k.arc.lt
  obtain ⟨s,r,hs⟩ := ((k.crown.read_narrow_iff (t:=t)).mpr
    ⟨k,rfl,k.sh_body_trace ⟨t,ht,rfl⟩⟩).and_eventually
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)) |>.exists
  exact ⟨_,⟨s,hs,rfl⟩,r.eq⟩

variable [H.Good] [H.HasParity] {k l : Knot H}

lemma sh_open_colors (hk : x ∈ k.body) (hl : x ∈ l.body)
    (many : 3 ≤ (k.P ∪ l.P).card) :
    (H.M x).card = 3 ∧ H.M x = k.P ∪ l.P := by
  have sub : k.P ∪ l.P ⊆ H.M x :=
    Finset.union_subset (k.covers (k.sh_body_trace hk)) (l.covers (l.sh_body_trace hl))
  have not_four : (H.M x).card ≠ 4 := by
    intro e
    obtain ⟨p,hp⟩ := HasParity.four_exists H x e
    have dis : Disjoint (k.P ∪ l.P) p :=
       (k.sh_no_blocker hk hp).sup_left (l.sh_no_blocker hl hp)
    have n := Finset.card_le_card (Finset.union_subset sub hp.subset)
    rw [Finset.card_union_of_disjoint dis,e] at n
    exact (by omega : ¬ 3+2 ≤ 4) ((Nat.add_le_add many hp.card_ge).trans n)
  have top : (H.M x).card ≤ 3 := by have := H.card_le_four x; omega
  exact ⟨top.antisymm (many.trans (Finset.card_le_card sub)),
    (Finset.eq_of_subset_of_card_le sub (top.trans many)).symm⟩

lemma sh_shared (hk : x ∈ k.body) (hl : x ∈ l.body) : ∃ a ∈ k.P, a ∈ l.P := by
  have shared : ¬Disjoint k.P l.P := by
    intro dis
    have size : (k.P ∪ l.P).card = 4 := by
      rw [Finset.card_union_of_disjoint dis]
      exact congrArg₂ (· + ·) k.crown.narrow_card l.crown.narrow_card
    obtain ⟨card,e⟩ := sh_open_colors hk hl (by rw [size]; decide)
    rw [e,size] at card; contradiction
  rw [Finset.disjoint_left] at shared
  push Not at shared
  exact shared

lemma sh_touch (ne : k ≠ l) (hk : x ∈ k.body) (hl : x ∈ l.body) :
    dist k.x l.x = 2 := by
  obtain ⟨_,a,b⟩ := sh_shared hk hl
  refine (k.sh_radial hk ((dist_comm _ _).trans (l.sh_dist (l.sh_body_trace hl)))
    a (l.crown.narrow_subset b)).resolve_left fun e => ?_
  exact ne (k.eq_of_trace e.symm (k.sh_body_trace hk) (l.sh_body_trace hl))

end Knot

namespace Shape

variable {S T : Shape H}

lemma sh_body (hx : x ∈ frontier S.K) (notC : ¬H.Crown x) : ∃ k ∈ S.sides, x ∈ k.body := by
  obtain ⟨k,hk,t⟩ := S.front_iff.mp hx
  exact ⟨_,hk,(k.arc.body_or_tip t).resolve_right (by rintro ⟨b,rfl⟩; exact notC (k.tips b))⟩

lemma sh_finite_contact [H.Knots] (ne : S ≠ T) :
    (frontier S.K ∩ frontier T.K).Finite := by
  have finite : (⋃ k ∈ S.sides, ⋃ l ∈ T.sides, k.trace ∩ l.trace).Finite := by
    refine S.finite_sides.biUnion fun k hk => T.finite_sides.biUnion fun l hl => ?_
    by_cases e : k.x = l.x
    · have : k ≠ l := by rintro rfl; exact ne (sh_side_unique hk hl)
      rw [(k.trace_disjoint e this).inter_eq]
      exact finite_empty
    · exact (sphere_inter_finite e 1 1).subset fun z t =>
        ⟨(dist_comm _ _).trans (k.sh_dist t.1), (dist_comm _ _).trans (l.sh_dist t.2)⟩
  refine finite.subset fun z m => ?_
  obtain ⟨_,hk,t⟩ := S.front_iff.mp m.1
  obtain ⟨_,hl,u⟩ := T.front_iff.mp m.2
  exact mem_biUnion hk (mem_biUnion hl ⟨t,u⟩)

lemma sh_front_infinite [H.Knots] (S : Shape H) : (frontier S.K).Infinite := by
  obtain ⟨k,hk⟩ := S.nonempty_verts
  exact (k.nbr true).trace_infinite.mono (S.side_front (S.sh_vnbr hk true))

variable [H.Knots]

private lemma local_side {k} (hk : k ∈ S.sides) (hx : x ∈ k.body) :
    ∀ᶠ y in 𝓝 x, (y ∈ interior S.K ↔ y ∈ side k.x (S.inside k)) ∧
      (y ∈ frontier S.K → dist y k.x = 1) := by
  have eq := (S.sh_side_open hk x hx).2
  filter_upwards [eventually_eventually_nhds.mpr eq] with y e
  have a : y ∈ interior S.K ↔ y ∈ side k.x (S.inside k) := by
    rw [← interior_side]
    exact EventuallyEqSet.mem_interior_iff e
  exact ⟨a,fun front => of_not_not fun n => front.2
    (a.mpr (side_iff.mpr ⟨S.side_constraint hk (S.closed.frontier_subset front),n⟩))⟩

/-- At a limit point of the part of S's frontier inside T, if T's boundary
also passes through the point, contact is at open sides. T takes the exterior
side. Membership in T's interior therefore persists along S's frontier
except at the contact itself. -/
lemma sh_limit_contact [H.Good] [H.HasParity] (ne : S ≠ T)
    (freq : ∃ᶠ y in 𝓝 x, y ∈ frontier S.K ∩ interior T.K)
    (hx : x ∈ frontier S.K) (hx' : x ∈ frontier T.K) :
    ¬H.Crown x ∧ (∃ l ∈ T.sides, T.inside l = false) ∧
      ∀ᶠ y in 𝓝 x, y ∈ frontier S.K → y ≠ x → y ∈ interior T.K := by
  have notC : ¬H.Crown x := by
    intro c
    obtain ⟨k,hk,e⟩ := S.sh_crown_vertex c hx
    obtain ⟨l,hl,e'⟩ := T.sh_crown_vertex c hx'
    have j : Junction S T k l := ⟨ne,hk,hl,e.trans e'.symm⟩
    obtain ⟨y,t,u⟩ := freq.exists
    rw [j.singleton (S.closed.frontier_subset t) (interior_subset u),e] at u
    exact hx'.2 u
  obtain ⟨k,hk,tk⟩ := sh_body hx notC
  obtain ⟨l,hl,tl⟩ := sh_body hx' notC
  have d := Knot.sh_touch (by rintro rfl; exact ne (sh_side_unique hk hl)) tk tl
  have ac : 1+1 ≤ dist k.x l.x := by rw [d]; norm_num
  have far : ∀ᶠ y in 𝓝 x, y ∈ frontier S.K → y ≠ x → 1 < dist y l.x := by
    filter_upwards [local_side hk tk] with y g hy neq
    exact tangent_far ac
      ((dist_comm _ _).trans (k.sh_dist (k.sh_body_trace tk))).le
      ((dist_comm _ _).trans (l.sh_dist (l.sh_body_trace tl))).le
      (g.2 hy).le neq
  have out : T.inside l = false := by
    obtain ⟨y,⟨hy,u⟩,g⟩ := (freq.and_eventually far).exists
    cases e : T.inside l
    · rfl
    have b := T.sh_side_int hl u
    rw [e] at b
    exact ((g hy (by rintro rfl; exact hx'.2 u)).not_gt b).elim
  refine ⟨notC, ⟨_,hl,out⟩,?_⟩
  filter_upwards [far,local_side hl tl] with y g h hy neq
  apply h.1.mpr
  rw [out]
  exact g hy neq

end Shape
end OAI.Geometry.PlaneColoring.Cover

module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.RadialRegions
public import OAI.Geometry.PlaneColoring.Cover.ShapeCells
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.ChainInduction
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.DiskTangency

/-!
# Pod properties

Interior excludes crowns; geometry of the foot in type I.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open ShapeGeometry

namespace PodBase

variable {H : Cover} (P : PodBase H)

lemma sh_base_two : Two P.base (P.ear false) (P.ear true) :=
  ⟨P.base_adj _,P.base_adj _,P.ear_inj.ne (by decide)⟩

lemma sh_leg_two (b) : Two (P.leg b) P.root (P.ear b) :=
  ⟨P.leg_root b,P.leg_ear b,P.root_ne_ear b⟩

end PodBase

namespace Pod

variable {H : Cover} (P : Pod H) {z : ℂ}

lemma sh_ear_two (b) : Two (P.ear b) P.base (P.leg b) := by
  simpa only [partner_leg,partner_root,partner_ear] using P.partner.sh_leg_two b

/-- The ear skips straddle the circle centered at any interior point. -/
lemma sh_excludes (hz : z ∈ interior P.K) (b) :
    Disjoint ((P.ear b).P) (H.M z) := by
  refine Finset.disjoint_left.mpr fun a ha haz => ?_
  have c := ((P.ear b).arc.isConnected_trace (P.ear b).x).2
  have sub : (P.ear b).trace ⊆ H a :=
    fun _ h => H.mem_M.mp ((P.ear b).covers h ha)
  have e := P.sh_side_int P.base_mem hz
  rw [P.inside_base] at e
  have f := P.sh_side_int (P.leg_mem b) hz
  rw [P.inside_leg] at f
  have t := P.sh_ear_two b
  have m := H.mem_M.mp haz
  cases i : P.typeI <;> rw [i] at e f
  · exact H.straddle c sub ⟨_,t.left.mem,e⟩ ⟨_,t.right.mem,f⟩ m
  · exact H.straddle c sub ⟨_,t.right.mem,f⟩ ⟨_,t.left.mem,e⟩ m

variable [H.Knots]

lemma sh_no_crown (hz : z ∈ interior P.K) : ¬H.Crown z := by
  intro c
  have sub : H.M P.root.x ∩ H.M z ⊆ {P.center} := by
    intro a h
    obtain ⟨hx,hz'⟩ := Finset.mem_inter.mp h
    rw [P.root.crown.mem_iff_pairs,P.root_narrow,P.root_wide,pair_mem,pair_mem] at hx
    have n (b) := Finset.disjoint_right.mp (P.sh_excludes hz b) hz'
    simp only [Knot.P, P.ear_narrow, pair_mem, not_or] at n
    exact Finset.mem_singleton.mpr
      ((hx.resolve_right (not_or.mpr ⟨(n false).2,(n true).2⟩)).resolve_right (n false).1)
  have hi := Finset.card_le_card sub
  rw [Finset.card_singleton] at hi
  have hu : (H.M P.root.x ∪ H.M z).card ≤ 6 :=
    (Finset.card_le_univ _).trans (by decide)
  have sum := Finset.card_union_add_card_inter (H.M P.root.x) (H.M z)
  rw [P.root.crown.card_four, c.card_four] at sum
  omega

def sh_frame : Frame :=
  ⟨P.base.x,fun b => (P.leg b).x, fun b => (P.sh_ear_two b).ne_x,
    fun b => (P.sh_ear_two b).lt⟩

private lemma proj_dist (F : Frame) (hz : z ∈ F.region true) :
    dist z (F.baseProj z) = dist z F.x - 1 := by
  have h := F.radial_dist hz
  have e : z - F.baseProj z = (dist z F.x - 1) • (F.baseProj z - F.x) := by
    conv_lhs => lhs; rw [← h]
    change dist z F.x • (F.baseProj z - F.x) + F.x - F.baseProj z = _
    rw [sub_smul, one_smul]; abel
  rw [dist_eq_norm, e, norm_smul, ← dist_eq_norm _ F.x, F.dist_proj hz,
    mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hz.1)]

lemma sh_foot (hi : P.typeI = true) :
    0 < dist P.root.x P.foot ∧
    dist P.root.x P.foot = dist P.root.x P.partner.root.x - 1 ∧
    dist P.root.x P.foot < Real.sqrt 3 - 1 ∧
    P.foot ∈ P.base.body ∧
    openSegment ℝ P.root.x P.foot ⊆ interior P.K := by
  unfold foot
  rw [partner_root]
  let F := P.sh_frame
  let f := F.baseProj P.root.x
  obtain ⟨far,bound⟩ := P.roots_typeI hi
  have m : P.root.x ∈ F.region true := ⟨far.le, fun b =>
    side_eq (P.leg_root b).symm.dist_eq⟩
  have eq : dist P.root.x f = dist P.root.x P.base.x - 1 := proj_dist F m
  have pos := (sub_pos.mpr far).trans_eq eq.symm
  have ne : P.root.x ≠ f := dist_pos.mp pos
  refine ⟨pos,eq,eq.trans_lt (sub_lt_sub_right bound _),?_⟩
  have drag : openSegment ℝ P.root.x f ⊆ F.core true := F.drag_open m ne
  have full := P.chamber_full ⟨_,drag (midpoint_mem_openSegment ..)⟩
  rw [hi] at full
  have sub := drag.trans full
  refine ⟨?_,sub⟩
  have cl := closure_mono sub
  rw [P.regular, closure_openSegment] at cl
  have mf : f ∈ P.K := cl (right_mem_segment ..)
  have trace := P.tight P.base_mem mf (F.dist_proj m)
  have no_ear (b) : f ≠ (P.ear b).x := by
    intro h
    have ns : dist f (P.leg b).x ≠ 1 :=
      side_ne ((F.drag m (right_mem_segment ..)).2.2 ne.symm b)
    rw [h] at ns
    exact ns (P.leg_ear b).symm.dist_eq
  refine (P.base.arc.body_or_tip trace).resolve_right ?_
  rintro ⟨b,e⟩
  rcases P.sh_base_two.tips b with t|t
  · exact no_ear false (e.trans t)
  · exact no_ear true (e.trans t)

lemma sh_nearest (hi : P.typeI = true) (hz : dist z P.partner.root.x ≤ 1)
    (ne : z ≠ P.foot) : dist P.root.x P.foot < dist P.root.x z := by
  obtain ⟨_,eq,_,body,_⟩ := P.sh_foot hi
  rw [partner_root] at hz eq
  rw [dist_comm _ z]
  exact tangent_far
    (by rw [eq,add_comm,sub_add_cancel,dist_comm])
    ((dist_comm _ _).trans (P.base.arc.dist_mem (P.base.arc.body_subset _ body))).le
    (dist_comm _ _).le hz ne

end Pod
end OAI.Geometry.PlaneColoring.Cover

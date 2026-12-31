module

public import OAI.Geometry.PlaneColoring.Cover.ShapeCells

/-!
# Cell tangents

Any tangent of the cell lies in the tangent hull for its center color.
Use just one active side. Going both ways to the direction normally
outward from that side, we encounter tangents of the frontier. By the
side sign they lie in a closed semicircle; by pointedness they delimit
a shorter sector. No calculation of individual corner angles needed.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open scoped RealInnerProductSpace

namespace ShapeGeometry

variable {x y z : ℂ} {i : Bool} {t : ℝ}

lemma closed_hits (x : ℂ) (A : Set ℂ) :
    IsClosed {t | ∃ᶠ y in beam x t, y ∈ A} := by
  let B : Set (ℂ × ℂ) :=
    {p | ∃ y, (y, NormedSpace.normalize (y-x)) = p ∧ y ∈ A}
  have e : {t | ∃ᶠ y in beam x t, y ∈ A} =
      (fun t => (x,ray t)) ⁻¹' closure B := by
    ext t
    rw [mem_ofPred, beam_eq_comap, frequently_comap,
      mem_preimage, mem_closure_iff_frequently]
    rfl
  rw [e]
  exact isClosed_closure.preimage (continuous_const.prodMk continuous_ray)

lemma turn_hit {I : Set ℝ} {A : Set ℂ} {t u : ℝ}
    (hc : IsPreconnected I) (ht : t ∈ I) (hu : u ∈ I)
    (gt : ∃ᶠ y in beam x t, y ∈ A) (gu : ∃ᶠ y in beam x u, y ∉ A) :
    ∃ r ∈ I, ∃ᶠ y in beam x r, y ∈ frontier A := by
  have cov (r : ℝ) : (∃ᶠ y in beam x r, y ∈ A) ∨ (∃ᶠ y in beam x r, y ∉ A) :=
    frequently_or_distrib.mp (Eventually.of_forall fun _ => em _).frequently
  obtain ⟨r,hr,r₁,r₂⟩ := isPreconnected_closed_iff.mp hc _ _
    (closed_hits x A) (closed_hits x Aᶜ) (fun z _ => cov z) ⟨_,ht,gt⟩ ⟨_,hu,gu⟩
  refine ⟨r, hr, (beam_basis ..).frequently_iff.mpr fun ε hε => ?_⟩
  exact switch_front (isPreconnected_sector x r ε)
    ((beam_basis x r).frequently_iff.mp r₁ ε hε)
    ((beam_basis x r).frequently_iff.mp r₂ ε hε)

def inward (x z : ℂ) (i : Bool) : ℂ := if i then z - x else x - z

lemma inward_norm (h : dist x z = 1) : ‖inward x z i‖ = 1 := by
  unfold inward
  split
  · exact dist_eq_norm z x |>.symm.trans ((dist_comm _ _).trans h)
  · exact dist_eq_norm x z |>.symm.trans h

lemma inward_exterior (h : dist x z = 1) (e : ray t = -inward x z i) :
    ∃ᶠ y in beam x t, y ∉ closedSide z i := by
  refine (beam_basis ..).frequently_iff.mpr fun ε hε => ?_
  obtain ⟨r, hr, hs⟩ := exists_between (lt_min hε zero_lt_one)
  obtain ⟨hε',hs⟩ := lt_min_iff.mp hs
  refine ⟨x + r • ray t, ⟨r,⟨hr,hε'⟩,t,⟨sub_lt_self t hε,lt_add_of_pos_right t hε⟩,rfl⟩, ?_⟩
  have hn : ‖x-z‖ = 1 := (dist_eq_norm x z).symm.trans h
  rw [e]
  cases i
  · change ¬1 ≤ dist (x + r • -(x-z)) z
    rw [dist_eq_norm, show x + r • -(x-z) - z = (1-r) • (x-z) by
          rw [sub_smul, one_smul, smul_neg]; abel,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.le), hn, mul_one]
    exact (sub_lt_self 1 hr).not_ge
  · change ¬dist (x + r • -(z-x)) z ≤ 1
    rw [dist_eq_norm, show x + r • -(z-x) - z = (1+r) • (x-z) by
          rw [add_smul, one_smul, neg_sub]; abel,
        norm_smul, Real.norm_of_nonneg (add_nonneg zero_le_one hr.le), hn, mul_one]
    exact (lt_add_of_pos_right 1 hr).not_ge

end ShapeGeometry

open ShapeGeometry

variable {H : Cover} [H.Knots] [H.Good] [H.HasParity]

lemma Cell.sh_dot (S : Cell H) {x : ℂ} {s : Knot H} (hs : s ∈ S.sides) (hx : x ∈ s.trace)
    {u : ℝ} (hu : H.Tangent x S.center u) :
    0 ≤ ⟪ray u, inward x s.x (S.inside s)⟫ := by
  rcases S.sh_sign hs hx with ⟨i,n⟩|⟨i,f⟩
  · rw [i]; exact n.dot_other hu
  · rw [i]
    change 0 ≤ ⟪_, x - s.x⟫
    rw [← neg_sub s.x, inner_neg_right, neg_nonneg]
    exact f.dot_other hu

lemma Cell.sh_tangent (S : Cell H) {v : Knot H} {t : ℝ}
    (hv : v ∈ S.verts) (ht : ∃ᶠ y in beam v.x t, y ∈ S.K) :
    H.Hull v.x S.center t := by
  obtain ⟨s,hs,hx⟩ := S.front_iff.mp (S.sh_vertex_front hv)
  have dist_eq : dist v.x s.x = 1 := (dist_comm _ _).trans (s.arc.dist_mem hx)
  obtain ⟨d,hd,e⟩ := exists_ray_eq_Ico (t-3) (inward_norm (i := S.inside s) dist_eq)
  have ext (q) (eq : ray q = -ray d) : ∃ᶠ y in beam v.x q, y ∉ S.K := by
    rw [e] at eq
    exact (inward_exterior dist_eq eq).mono fun y hy h => hy (S.side_constraint hs h)
  have bound {u} (hu : |u-d| ≤ 3) (tan : H.Tangent v.x S.center u) :
      |u-d| ≤ 3 / 2 := by
    rw [← not_lt, ← inner_ray_neg hu, not_lt, e]
    exact S.sh_dot hs hx tan
  have left : d-3 ≤ t := by linarith only [hd.2]
  have right : t ≤ d+3 := by linarith only [hd.1]
  obtain ⟨p,⟨pl,pt⟩,ph⟩ := turn_hit isPreconnected_Icc
    (right_mem_Icc.mpr left) (left_mem_Icc.mpr left) ht (ext _ (ray_sub_three d))
  obtain ⟨q,⟨tq,qr⟩,qh⟩ := turn_hit isPreconnected_Icc
    (left_mem_Icc.mpr right) (right_mem_Icc.mpr right) ht (ext _ (ray_add_three d))
  have tp : H.Tangent v.x S.center p := ph.mono fun _ h => S.sh_center_front h
  have tq' : H.Tangent v.x S.center q := qh.mono fun _ h => S.sh_center_front h
  refine ⟨p,q,tp,tq',pt,tq,?_⟩
  have bp : |p-d| ≤ 3 := abs_le.mpr ⟨by linarith only [pl], by linarith only [pt.trans right]⟩
  have bq : |q-d| ≤ 3 := abs_le.mpr ⟨by linarith only [left.trans tq], by linarith only [qr]⟩
  have le : q ≤ p + 3 := by
    linarith only [(abs_le.mp (bound bp tp)).1, (abs_le.mp (bound bq tq')).2]
  exact le.lt_of_ne (fun eq => (v.crown.pointed tp.mem).short tq'.hull tp.hull
    (eq.symm ▸ ray_add_three p))

end OAI.Geometry.PlaneColoring.Cover

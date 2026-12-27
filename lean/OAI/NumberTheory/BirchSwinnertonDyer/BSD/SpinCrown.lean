module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Grove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aster.Fork
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Frame

/-! Restriction from spoke slot to a later star. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P2 SharedCat P3 Stars


namespace P3.Stars.Aster
open P4

variable {A B : Aster ℝ GQ} {i : ℝ}
variable (ne : B.mask.Nonempty) (le : A ≤ B) (hi : A.Leaf i)
variable (h : (A.spoke i).Valid) (p : (B.spoke i).Valid) (q : (B.spoke A.root).Valid)
include ne le hi h

include p in
lemma spoke_same (r : A.root = B.root) :
    (B.spoke i).seam ≤ (A.spoke i).seam :=
  (p.profile_le h).mpr (wind_le_of_le le r ne hi)

include q in
lemma spoke_reverse (r : i = B.root) :
    rev (B.spoke A.root).seam ≤ (A.spoke i).seam := by
  subst i
  change (B.spoke A.root).profile.transpose ≤ (A.spoke B.root).profile
  intro z
  obtain ⟨x,rfl⟩ := inv_surjective z
  rw [Profile.transpose_inv,h.apply,q.apply]
  exact reverse_le ne le hi x.t x.g

include p q in
lemma fork_triangle (r : A.root ≠ B.root) (bi : i ≠ B.root) :
    Triangles.triangle (rev (B.spoke i).seam) (rev (B.spoke A.root).seam) (A.spoke i).seam := by
  change (B.spoke i).profile.transpose.Triangle (B.spoke A.root).profile.transpose (A.spoke i).profile
  intro z x y
  rw [Profile.thick_transpose, Profile.thick_transpose,
      Profile.thick_pos, Profile.thick_pos]
  simp only [Profile.thick,p.apply,q.apply,h.apply]
  intro px qy
  have u := mul_le_mul_of_nonneg_left (fork_le ne le r hi bi px qy) x.R_pos.le
  rw [← div_eq_mul_inv,← TimeType.div_g,← TimeType.div_t,← TimeType.div_t,
    div_div_div_cancel_right,div_div_div_cancel_right, mul_add,← mul_assoc] at u
  have e : x.R * Real.exp (y / x).t = y.R := by
    change _ * (y / x).R = _
    rw [TimeType.div_R,mul_div_cancel₀ _ x.R_ne_zero]
  rwa [e] at u

end P3.Stars.Aster

namespace P4
open LegTwist

namespace Sense
variable {R : Realization} [R.World] {l : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R l I)

/-- Guard rule in the sensor's refined frame. -/
theorem killed_frameRule {a b c : Cut (SBase l I)} (h : FrameRule a b c) :
    S.Killed [plainCut a,plainCut b] (plainCut c) := by
  intro x
  have f : SliceFrame (RΓ (S.X x)) (x.bias Letter.hi) (-x.bias Letter.lo) FrameRule :=
    S.frame x
  have m := (S.isPMat x).toIsSheaf
  exact m.killed_qslot (m.regular (f.sliced.clean_guard h)) (f.sliced.guarded h).2

end Sense

namespace WX.Pose.Lays

variable {C : Context} {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon} {a : W.I}
variable (hx : p.Lays X) (hy : q.Lays Y)
variable (s : W.Probe)

@[expose] def thorn (a : W.I) : Cut Seam :=
  ⟨hx.seam a s.i, hx.seam_nonneg a s.i⟩

lemma thorn_spoke (ha : a ∈ p.leaves) :
    (hx.thorn s a).val = ((X s.i).star.spoke (W.k s.i a)).seam :=
  hx.seam_apply ha s.i

lemma thorn_edge (a : W.I) :
    P2.edge (hx.thorn s a).val := (hx.short a).compact s.i

lemma thorn_edge_rev (a : W.I) :
    P2.edge (revCut (hx.thorn s a)).val := (hx.short a).rev.compact s.i

lemma cut_probe (a : W.I) :
    (s.tw W.dial).cut (hx.cut a) = edgeCut a p.root (hx.thorn s a) :=
  W.tw_edgeCut ..

lemma thorn_mem (ha : a ∈ p.leaves) :
    edgeCut a p.root (hx.thorn s a) ∈ s.cuts W.dial hx.box.ps := by
  rw [← cut_probe]
  exact List.mem_map_of_mem (hx.cut_mem ha)

lemma zero_mem_of_dead (h : ¬(X s.i).star.mask.Nonempty) :
    0 ∈ s.cuts W.dial hx.box.ps := by
  obtain ⟨i,hi,z⟩ := Aster.exists_zero_wind _ h
  rw [← Ribbon.mem_leaves, ← hx.leaves] at hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
  have z' : (X s.i).star.spoke (W.k s.i a) = 0 := z
  have e : (edgeCut a p.root (hx.thorn s a) : Cut (STw s.p W.I)) = 0 := by
    apply Subtype.ext
    change pair _ _ (hx.thorn s a).val = 0
    rw [thorn_spoke _ _ ha,z',Spoke.seam_zero,map_zero]
  rw [← e]
  exact hx.thorn_mem s ha

section
variable (le : (X s.i).star ≤ (Y s.i).star)
variable (ne : (Y s.i).star.mask.Nonempty)
variable (ha : a ∈ p.leaves)
include hx hy le ha

omit hy le in
private lemma at_leaf : (X s.i).star.Leaf (W.k s.i a) :=
  (X s.i).mem_leaves.mp ((hx.mem_leaves s.i a).mpr ha)

lemma leaf_of_ne (bi : a ≠ q.root) : a ∈ q.leaves :=
  ((hy.mem_face s.i a).mp (le.1 ((hx.mem_face s.i a).mpr (.inr ha)))).resolve_left bi

include ne

lemma thorn_same (r : p.root = q.root) :
    hy.thorn s a ≤ hx.thorn s a := by
  have bi := r ▸ p.ne_root ha
  have hb := hx.leaf_of_ne hy s le ha bi
  rw [Subtype.mk_le_mk]
  rw [thorn_spoke _ _ hb,thorn_spoke _ _ ha]
  exact Aster.spoke_same ne le (at_leaf hx s ha)
    ((hx.spoke ha).valid _) ((hy.spoke hb).valid _) ((hx.root_eq_root s.i hy.toFits).mpr r)

lemma thorn_reverse (e : a = q.root) :
    revCut (hy.thorn s p.root) ≤ hx.thorn s a := by
  have r : p.root ≠ q.root := e ▸ (p.ne_root ha).symm
  have hq := hx.root_leaf s.i hy.toFits le r
  have v := (hy.spoke hq).valid s.i
  change rev (hy.thorn s p.root).val ≤ (hx.thorn s a).val
  rw [thorn_spoke _ _ hq,thorn_spoke _ _ ha]
  rw [hx.root] at v ⊢
  exact Aster.spoke_reverse ne le (at_leaf hx s ha)
    ((hx.spoke ha).valid _) v (by rw [e,hy.root])

lemma thorn_triangle (r : p.root ≠ q.root) (bi : a ≠ q.root) :
    Triangles.triangle (revCut (hy.thorn s a)).val (revCut (hy.thorn s p.root)).val
      (hx.thorn s a).val := by
  have hb := hx.leaf_of_ne hy s le ha bi
  have hq := hx.root_leaf s.i hy.toFits le r
  have v := (hy.spoke hq).valid s.i
  have r' := (hx.root_eq_root s.i hy.toFits).not.mpr r
  have bi' : W.k s.i a ≠ (Y s.i).star.root := by
    rw [← hy.root]
    exact (W.k s.i).injective.ne bi
  change Triangles.triangle (rev (hy.thorn s a).val) (rev (hy.thorn s p.root).val) _
  rw [thorn_spoke _ _ hb, thorn_spoke _ _ hq, thorn_spoke _ _ ha]
  rw [hx.root] at v ⊢
  exact Aster.fork_triangle ne le (at_leaf hx s ha)
    ((hx.spoke ha).valid _) ((hy.spoke hb).valid _) v r' bi'

lemma killed_thorn :
    s.sense.Killed (s.cuts W.dial hy.box.ps) (edgeCut a p.root (hx.thorn s a)) := by
  by_cases r : p.root = q.root
  · have hb := hx.leaf_of_ne hy s le ha (r ▸ p.ne_root ha)
    rw [r]
    apply (s.sense.killed (hy.thorn_mem s hb)).mono
    exact (pair _ _).monotone' (hx.thorn_same hy s le ne ha r)
  have hq := hx.root_leaf s.i hy.toFits le r
  by_cases e : a = q.root
  · subst a
    apply (s.sense.killed (hy.thorn_mem s hq)).mono
    rw [← edgeCut_rev]
    exact (pair _ _).monotone' (hx.thorn_reverse hy s le ne ha rfl)
  have hb := hx.leaf_of_ne hy s le ha e
  have rule : FrameRule
      (seamCut q.root a (revCut (hy.thorn s a)) : Cut (SBase s.p W.I))
      (seamCut q.root p.root (revCut (hy.thorn s p.root)))
      (seamCut a p.root (hx.thorn s a)) :=
    .triangle (Ne.symm e) (Ne.symm r) (p.ne_root ha)
      (hy.thorn_edge_rev ..) (hy.thorn_edge_rev ..) (hx.thorn_edge ..)
      (hx.thorn_triangle hy s le ne ha r e)
  apply (s.sense.killed_frameRule rule).res
  apply s.sense.restr
  intro x h
  rw [List.mem_cons,List.mem_singleton] at h
  rcases h with rfl|rfl
  · change edgeCut _ _ _ ∈ _
    rw [edgeCut_rev]
    exact hy.thorn_mem s hb
  · change edgeCut _ _ _ ∈ _
    rw [edgeCut_rev]
    exact hy.thorn_mem s hq

end

lemma crown_probe (le : (X s.i).star ≤ (Y s.i).star) :
    s.sense.Restr (s.cuts W.dial hx.box.ps) (s.cuts W.dial hy.box.ps) := by
  rw [Sense.restr_iff]
  intro d hd
  by_cases ne : (Y s.i).star.mask.Nonempty
  · obtain ⟨x,m,rfl⟩ := List.mem_map.mp hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    rw [cut_probe]
    exact hx.killed_thorn hy s le ne ha
  · exact (s.sense.killed (hy.zero_mem_of_dead s ne)).mono d.2

lemma crown (le : ∀ i, (X i).star ≤ (Y i).star) {w} (hw : W.Valid w) :
    QSlot.Restr (W.station.X w) hx.box.ps hy.box.ps :=
  (hy.grove_spokes hw).restr (fun t => hx.crown_probe hy t (le _))

end WX.Pose.Lays
end P4
end OAI.NumberTheory.BirchSwinnertonDyer.BSD

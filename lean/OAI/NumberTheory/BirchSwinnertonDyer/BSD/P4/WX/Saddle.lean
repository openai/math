module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Segment

/-!
# Fenced interval stars share a tray

Suppose X trims to L,R at one leaf, both trim there to M, with
X+M=L+R on seams. Let d=(X,R), e=(L,M) be the interval stars.
Pose X,L the same. Then d,e have:

* identical cuts (marked one is q=X−R=L−M),
* difference in slot twist given by p=R−M=X−L.

Record this and the guard on the pair q,p.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat LegTwist

variable {C : Context} {W : WX C}

def WireBox.Saddle (x y : W.WireBox) (g : W.Cap) : Prop :=
  x.base.toTray = y.base.toTray ∧
    ∃ p : Cut W.T, x.base.d + p.val = y.base.d ∧
    ∃ g' : Cut W.T, g'.val = x.pole g ∧ x.base.toTray.Twin p g'

namespace Darts

variable {X L R M : W.α → Ribbon} {x : W.α → ℝ}
variable {p q p' q' : W.Pose}
variable (d : W.Darts p q (fun i => Ribbon.segDart (X i) (R i) (x i)))

include d

lemma re_pose
    (e : W.Darts p' q' (fun i => Ribbon.segDart (L i) (M i) (x i)))
    (f : ∀ i, (X i).Forking (L i) (R i) (M i) (x i)) :
    W.Darts p q' (fun i => Ribbon.segDart (L i) (M i) (x i)) :=
  ⟨⟨e.X.toSample, fun i => (d.X.root i).trans (f i).xl.root,
    fun i => (d.X.leaves i).trans (f i).leaves₁⟩, e.Y, e.valid, e.gap⟩

variable {a : W.I} (mark : ∀ i, W.k i a = x i)
include mark

lemma offset_mark (i) : d.offset a i = ((R i).star.spoke (x i)).seam := by
  rw [offset_apply, mark, Dart.offset_mem _ (Set.mem_singleton _)]

lemma offset_off {b} (n : b ≠ a) : d.offset b = 0 := by
  apply Ctrl.ext
  funext i
  have ne : W.k i b ≠ x i := by rw [← mark]; exact (W.k i).injective.ne n
  change d.offset b i = 0
  rw [offset_apply, Dart.offset_notMem _ ne]
  simp

lemma twist_seg [Nonempty W.α] :
    d.twist = d.X.twist - d.back a := by
  have mem : a ∈ q.leaves := by
    let i : W.α := Classical.ofNonempty
    exact (d.Y.mem_leaves i a).mp ((d.valid i).keys (mark i))
  unfold twist
  rw [Finset.sum_eq_single_of_mem a mem]
  intro b _ ne
  rw [back, d.offset_off mark ne, map_zero]

variable (e : W.Darts p q' (fun i => Ribbon.segDart (L i) (M i) (x i)))

lemma seams_eq
    (f : ∀ i, (X i).Forking (L i) (R i) (M i) (x i))
    {b} (m : b ∈ p.leaves) : d.seam b = e.seam b := by
  apply Subtype.ext
  rw [d.seam_eq m, e.seam_eq m]
  by_cases n : b = a
  · subst b
    apply Ctrl.ext
    funext i
    change d.X.seam a i - d.offset a i = e.X.seam a i - e.offset a i
    rw [d.X.seam_apply m, e.X.seam_apply m, d.offset_mark mark, e.offset_mark mark, mark,
      sub_eq_sub_iff_add_eq_add]
    exact (f i).balance
  rw [d.offset_off mark n, e.offset_off mark n, sub_zero, sub_zero]
  apply Ctrl.ext
  funext i
  have ne : W.k i b ≠ x i := by rw [← mark]; exact (W.k i).injective.ne n
  change d.X.seam b i = e.X.seam b i
  rw [d.X.seam_apply m, e.X.seam_apply m]
  exact congrArg Spoke.seam ((f i).xl.spoke _ ((d.X.mem_leaves i b).mpr m) ne).symm

lemma saddle_fenced [Nonempty W.α] (g : W.Cap)
    (f : ∀ i, (X i).Fenced (L i) (R i) (M i) (x i) (g i)) :
    d.wireBox.Saddle e.wireBox g := by
  have forks := fun i => (f i).toForking
  have eq := fun b => d.seams_eq mark e forks (b := b)
  have m : a ∈ p.leaves := by
    let i : W.α := Classical.ofNonempty
    exact (d.X.mem_leaves i a).mp (by rw [mark]; exact (f i).leaf)
  constructor
  · refine Tray.ext ?_ ?_
    · rw [wireBox_base, wireBox_base, box_w, box_w,
        ← d.X.box_w, ← e.X.box_w]
      exact d.X.w_eq e.X fun i => (forks i).rel_dart.word
    change p.nodes.map d.cut = p.nodes.map e.cut
    refine List.map_inj_left.mpr fun b mb => ?_
    rw [cut, cut, eq b mb]
  have le : e.X.seam a ≤ d.X.seam a := by
    intro i
    rw [e.X.seam_apply m, d.X.seam_apply m]
    exact (((e.X.spoke m).valid i).profile_le ((d.X.spoke m).valid i)).mpr
      ((f i).xl.spoke_le _ ((d.X.mem_leaves i a).mpr m))
  let r := d.seam a
  let s : Cut W.S := ⟨d.X.seam a - e.X.seam a, sub_nonneg.mpr le⟩
  have coe_r : r.val = d.X.seam a - d.offset a := d.seam_eq m
  have coe_s : s.val = d.X.seam a - e.X.seam a := rfl
  refine ⟨edgeCut a p.root s, ?_, ?_⟩
  · have delta : s.val = d.offset a - e.offset a := by
      rw [coe_s, sub_eq_sub_iff_sub_eq_sub, ← d.seam_eq m, ← e.seam_eq m, eq a m]
    change d.twist + pair a p.root s.val = e.twist
    rw [d.twist_seg mark, e.twist_seg mark,
      d.X.twist_eq e.X.toSample (fun i => (f i).xl.base),
      delta, map_sub, back, back]
    abel
  let u : Cut W.P := ⟨g.uniform, by
    rw [← Ctrl.uniform_zero, Ctrl.uniform_le_uniform]
    exact fun i => (f i).nonneg⟩
  have valid : W.Valid d.wireBox.base.w := by
    rw [wireBox_base, box_w]
    exact d.X.valid_word
  refine ⟨pinCut p.root u, rfl, ?_⟩
  apply Tray.twin_parallel valid (p.ne_root m) r s u
  · rw [coe_r]
    exact (d.X.geo.edge _).short.sub (d.ctrl.offset _).short
  · rw [coe_s]
    exact (d.X.geo.edge _).short.sub (e.X.geo.edge _).short
  · intro i
    rw [coe_r, coe_s, Ctrl.sub_apply, Ctrl.sub_apply,
      d.X.seam_apply m, e.X.seam_apply m, d.offset_mark mark, mark]
    exact (f i).flip.fence
  · exact List.mem_map.mpr ⟨_, m, rfl⟩

end Darts

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

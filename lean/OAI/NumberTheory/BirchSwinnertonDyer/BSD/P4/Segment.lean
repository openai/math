module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Darts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Lines
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireRefines

/-!
# Refinement and splitting of interval stars

Lift a family of refinements or splittings given pointwise on darts
to their layouts in a window. The window poses are fixed, and in
the splitting case we require the splitting position fixed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

variable {C : Context}

namespace Dart.Rel

variable {d e : Dart}

lemma corners_le (h : d.Rel e) (hd : d.Valid C) (he : e.Valid C)
    {i} (hi : i ∈ d.X.leaves) :
    d.twist - (d.cut i).val ≤ e.twist - (e.cut i).val := by
  apply le_sub_iff_add_le'.mpr
  calc
    _ ≤ (d.cut i).val + (e.twist - d.twist) + (d.twist - (d.cut i).val) :=
      add_le_add (h.cuts_le hd he hi) le_rfl
    _ = _ := by abel

lemma refines (h : d.Rel e) (hd : d.Valid C) (he : e.Valid C) :
    (d.data C).Refines (e.data C) := by
  refine ⟨h.root,h.word,h.twist_le hd he,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hp
  exact ⟨_,Multiset.mem_map.mpr ⟨i,h.leaves hi,rfl⟩,h.corners_le hd he hi⟩

end Dart.Rel

namespace WX.Darts

variable {W : WX C} [Nonempty W.α]
variable {D E F : W.α → Dart} {p q r p' q' r' : W.Pose}

lemma refines (d : W.Darts p p' D) (e : W.Darts q q' E)
    (h : ∀ i, (D i).Rel (E i)) :
    d.wireBox.Refines e.wireBox := by
  obtain ⟨j⟩ : Nonempty W.α := inferInstance
  have r : p.root = q.root :=
    (W.k j).injective (by rw [d.X.root,e.X.root,(h j).root])
  refine ⟨r,?_,?_,?_⟩
  · funext i
    exact WW.reaxis_injective (W.k i)
      ((d.X.stamp_word i).trans ((h i).word.trans (e.X.stamp_word i).symm))
  · refine le_iff_stamp.mpr (fun i => ?_)
    simpa using (h i).twist_le (d.valid i) (e.valid i)
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    have hd (i) := (d.X.mem_leaves i a).mpr ha
    have hae := (e.X.mem_leaves j a).mp ((h j).leaves (hd j))
    refine ⟨_,List.mem_map.mpr ⟨a,hae,rfl⟩,le_iff_stamp.mpr (fun i => ?_)⟩
    rw [TMap.sub,TMap.sub,← TMap.coe_cut, d.stamp_cut ha,← TMap.coe_cut,e.stamp_cut hae]
    simpa using (h i).corners_le (d.valid i) (e.valid i) (hd i)

open scoped List

omit [Nonempty W.α] in
private lemma perm_erase {a : W.I} (d : W.Darts p p' D) (e : W.Darts q q' E)
    (hm : ∀ b, b ≠ a → (b ∈ p.leaves ↔ b ∈ q.leaves))
    (he : ∀ b, b ≠ a → b ∈ p.leaves → d.cut b = e.cut b) :
    (p.nodes.erase a).map d.cut ~ (q.nodes.erase a).map e.cut := by
  have n := p.nodup.of_cons
  have n' := q.nodup.of_cons
  have hn : p.nodes.erase a ~ q.nodes.erase a := by
    apply (List.perm_ext_iff_of_nodup (n.erase a) (n'.erase a)).mpr
    intro b
    rw [n.mem_erase_iff,n'.mem_erase_iff]
    exact and_congr_right (hm b)
  refine List.Perm.trans ?_ (hn.map e.cut)
  refine List.Perm.of_eq (List.map_inj_left.mpr ?_)
  intro b hb
  obtain ⟨hne,hb⟩ := n.mem_erase_iff.mp hb
  exact he b hne hb

omit [Nonempty W.α] in
lemma perm_cons_erase {a : W.I} (d : W.Darts p p' D) (ha : a ∈ p.leaves) :
    d.box.ps ~ d.cut a :: (p.nodes.erase a).map d.cut :=
  (List.perm_cons_erase (l := p.nodes) ha).map _

omit [Nonempty W.α] in
private lemma erase_none {a : W.I} (d : W.Darts p p' D) (ha : a ∉ p.leaves) :
    d.box.ps ~ (p.nodes.erase a).map d.cut := by
  rw [box_ps,List.erase_of_not_mem ha]

lemma segment (d : W.Darts p p' D) (e : W.Darts q q' E) (f : W.Darts r r' F)
    (a : W.I) (h : ∀ i, Dart.Line (W.k i a) (D i) (E i) (F i)) :
    d.wireBox.Segment e.wireBox f.wireBox := by
  have l := refines d e (fun i => (h i).rel₁)
  have k := refines e f (fun i => (h i).rel₂)
  refine ⟨l.root,k.root,?_⟩
  rw [wireBox_base,wireBox_base,wireBox_base]
  obtain ⟨j⟩ : Nonempty W.α := inferInstance
  have mp (b) : b ∈ p.leaves ↔ b ∈ q.leaves := by
    rw [← d.X.mem_leaves j, ← e.X.mem_leaves j, (h j).big]
  have mr (b) (hb : b ≠ a) : b ∈ r.leaves ↔ b ∈ q.leaves := by
    rw [← f.X.mem_leaves j, ← e.X.mem_leaves j, (h j).trim.mem]
    simp [hb]
  have ma := (f.X.mem_leaves j a).mp (h j).leaf
  let tail := (q.nodes.erase a).map e.cut
  have pd : (p.nodes.erase a).map d.cut ~ tail := by
    refine perm_erase d e (fun b _ => mp b) ?_
    intro b n m
    refine stamp_cut_ext fun i => ?_
    rw [d.stamp_cut m,e.stamp_cut ((mp b).mp m)]
    exact (h i).cuts_off₁ _ ((W.k i).injective.ne n)
  have pf : f.box.ps ~ f.cut a :: tail := by
    refine (f.perm_cons_erase ma).trans (List.Perm.cons _ (perm_erase f e mr ?_))
    intro b n m
    refine stamp_cut_ext fun i => ?_
    rw [f.stamp_cut m,e.stamp_cut ((mr b n).mp m)]
    exact ((h i).cuts_off₂ _ ((W.k i).injective.ne n) ((f.X.mem_leaves i b).mpr m)).symm
  have de : d.box.d = e.box.d + -(f.cut a).val := by
    refine stamp_ext fun i => ?_
    rw [← sub_eq_add_neg,TMap.sub, ← TMap.coe_cut, f.stamp_cut ma]
    simpa using (h i).twist₁ (d.valid i) (e.valid i) (f.valid i)
  have ef : f.box.d = e.box.d := stamp_ext fun i => by
    simpa using ((h i).twist₂ (e.valid i) (f.valid i)).symm
  let box := {e.box with ps := tail}
  have endp : f.box.Same (box.cut (f.cut a)) := ⟨⟨k.base.w.symm,pf⟩,ef⟩
  by_cases u : a ∈ q.leaves
  · have t := (mp a).mpr u
    have add : e.cut a = f.cut a + d.cut a := by
      refine stamp_cut_ext fun i => ?_
      have cut_add (x y) : (W.stamp i).cut (x + y) = (W.stamp i).cut x + (W.stamp i).cut y :=
        (W.stamp i).cut.toAddMonoidHom.map_add' x y
      rw [cut_add, e.stamp_cut u, f.stamp_cut ma, d.stamp_cut t]
      exact (h i).cuts_add (d.valid i) (e.valid i) (f.valid i) ((e.X.mem_leaves i a).mpr u)
    exact .shrink box (f.cut a) (d.cut a)
      ⟨⟨l.base.w,(d.perm_cons_erase t).trans (pd.cons _)⟩,de⟩
      (by rw [← add]; exact ⟨⟨rfl,e.perm_cons_erase u⟩,rfl⟩)
      endp
  exact .insert box (f.cut a) ⟨⟨l.base.w,(d.erase_none (mt (mp a).mp u)).trans pd⟩,de⟩
    ⟨⟨rfl,e.erase_none u⟩,rfl⟩ endp

end WX.Darts
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

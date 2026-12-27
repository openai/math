module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Attach


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope

open Relay CategoryTheory SharedCat

variable {P : Config} {I J : Face} {i j r : ℕ}

namespace Test
variable {a b a' b' : Test P}

lemma Direct.restrict_square (h : a.Direct b j) (h' : a'.Direct b' j)
    (e : a.Restrict a') : b.Restrict b' where
  sub := by rw [h.face, h'.face]; exact Finset.insert_subset_insert _ e.sub
  center := by rw [h.center, h'.center, e.center]
  wind i hi := by
    have hh : i ∈ b.face ∧ i ≠ b.center := hi
    rw [h.face, h.center, Finset.mem_insert] at hh
    rcases hh with ⟨rfl | hi, ne⟩
    · rw [h.win, h'.win]
    · have hi' : a.Leaf i := ⟨hi,ne⟩
      rw [h'.wind (e.leaf hi'), h.wind hi']
      exact e.wind hi'

lemma exists_restrict (sub : I ⊆ a.face) (mem : a.center ∈ I) :
    ∃ b : Test P, b.face = I ∧ b.Restrict a :=
  ⟨P.test I ⟨_,mem⟩ a.wind (fun i hi ne => a.2.2 i ⟨sub hi,ne⟩),
   rfl, sub, rfl, fun _ _ => le_rfl⟩


lemma push_comm (a : Test P) (i j : ℕ) :
    (a.push i).push j = (a.push j).push i := by
  apply Subtype.ext
  apply P3.Stars.Aster.ext
  · exact Finset.insert_comm ..
  · rfl
  · funext k _
    change ((a.push i).push j).wind k = ((a.push j).push i).wind k
    simp only [push_wind]
    split <;> split <;> simp_all

lemma Graft_face (h : a.Graft b j) (e : Adds j I J) (fa : a.face = I) :
    b.face = J := by rw [h.face,fa,e.insert_eq]

lemma Graft_sub (h : a.Graft b j) (e : Adds j I J) (sub : I ⊆ a.face) :
    J ⊆ b.face := by
  rw [← e.insert_eq,h.face]
  exact Finset.insert_subset_insert _ sub

end Test

namespace Expansion

variable {C : Type*} [Category* C] [Preadditive C]
variable {X : Sys P C} {l : X.Laws}
variable (F : Expansion l)
variable {a b a' b' : Test P}

def onTest (e : Adds j I J) (sub : I ⊆ a.face) (h : a.Direct b j) :
    F.diagram.obj J ⟶ X.obj a :=
  F.eval b (Test.Graft_sub h.toGraft e sub) ≫ X.direct h


lemma onTest_restrict (e : Adds j I J) (sub : I ⊆ a.face)
    (h : a.Direct b j) (h' : a'.Direct b' j) (g : a.Restrict a') :
    F.onTest e sub h ≫ X.arr g.le = F.onTest e (sub.trans g.sub) h' := by
  rw [onTest, onTest, Category.assoc,
    l.direct_arr h h' _ (h.restrict_square h' g).le g.center, F.eval_arr_assoc]

lemma push_here (e : Adds j I J) (fa : a.face = I) :
    a.Direct (a.push j) j :=
  Test.push_direct (by rw [fa]; exact e.notMem)

/-- Anchor removal on formal faces. -/
def anchor (e : Adds j I J) (hr : r ∈ I) :
    F.diagram.obj J ⟶ F.diagram.obj I :=
  F.fixedLift (domain P) hr
    (fun _ fa _ => F.onTest e fa.ge (push_here e fa))
    (fun _ _ g fa _ fb _ => F.onTest_restrict _ _ (push_here e fa) (push_here e fb) g.toRestrict)

@[reassoc] lemma anchor_eval (e : Adds j I J) (hr : r ∈ I)
    (sub : I ⊆ a.face) (center : a.center = r) (h : a.Direct b j) :
    F.anchor e hr ≫ F.eval a sub =
      F.eval b (Test.Graft_sub h.toGraft e sub) ≫ X.direct h := by
  obtain ⟨z,fz,g⟩ := Test.exists_restrict sub (center.symm ▸ hr)
  rw [← F.eval_arr fz.ge g.le, ← Category.assoc, anchor,
      F.fixedLift_eval (fa := fz) (ra := g.center.trans center)]
  exact F.onTest_restrict _ _ _ h g


lemma retract_anchor (e : Adds j I J) (hr : r ∈ I) :
    F.diagram.map e.hom ≫ F.anchor e hr = 𝟙 _ := by
  apply F.fixed_ext (domain P) hr
  intro (a : Test P) fa ra
  let h := push_here e fa
  rw [Category.assoc, F.anchor_eval e hr _ ra h, F.map_eval_assoc,
      ← F.eval_arr fa.ge h.le, Category.assoc, l.section_direct,
      Category.comp_id, Category.id_comp]


lemma sector_anchor (e : Adds j I J) (hr : r ∈ I) {s} (hs : IsSector I s) :
    (F.sector J).cut s ≫ F.anchor e hr = F.anchor e hr ≫ (F.sector I).cut s := by
  apply F.fixed_ext (domain P) hr
  intro (a : Test P) fa ra
  let h := push_here e fa
  rw [Category.assoc, Category.assoc, F.sector_eval hs,
      F.anchor_eval_assoc e hr _ ra h, F.anchor_eval e hr _ ra h,
      F.sector_eval_assoc (hs.mono e.subset), l.direct_cut h (hs.mono fa.ge)]

lemma support_anchor (e : Adds j I J) (hr : r ∈ I) :
    (F.sector J).cut {t | t j - t r ∈ Set.Icc P.lo (P.T - 20)} ≫ F.anchor e hr =
      F.anchor e hr := by
  apply F.fixed_ext (domain P) hr
  intro (a : Test P) fa ra
  let h := push_here e fa
  rw [Category.assoc, F.anchor_eval e hr _ ra h,
      F.sector_eval_self_assoc (.Icc e.mem (e.subset hr) ..)]
  intro t ht
  have w := ht j (by
    change j ∈ (a.push j).face ∧ j ≠ (a.push j).center
    rw [h.face, h.center]
    exact ⟨Finset.mem_insert_self ..,Ne.symm (ne_of_mem_of_not_mem a.mem h.fresh)⟩)
  rw [h.center, h.win, ra] at w
  exact (P.F_spec _ w).1

variable {K L : Face}
variable (e : Adds i I J) (e' : Adds j J L) (f : Adds j I K) (f' : Adds i K L)
variable (hr : r ∈ I)

lemma insert_anchor :
    F.diagram.map e'.hom ≫ F.anchor f' (f.subset hr) =
      F.anchor e hr ≫ F.diagram.map f.hom := by
  apply F.fixed_ext (domain P) (f.subset hr)
  intro (a : Test P) fa ra
  let h := push_here f' fa
  rw [Category.assoc, Category.assoc, F.map_eval, F.anchor_eval f' _ _ ra h,
      F.anchor_eval e hr _ ra h, F.map_eval_assoc]

lemma anchor_anchor :
    F.anchor e' (e.subset hr) ≫ F.anchor e hr =
      F.anchor f' (f.subset hr) ≫ F.anchor f hr := by
  apply F.fixed_ext (domain P) hr
  intro (a : Test P) fa ra
  let h := push_here e fa
  let g := push_here f fa
  let h' := push_here e' (Test.Graft_face h.toGraft e fa)
  have g' : (a.push j).Direct ((a.push i).push j) i := by
    rw [a.push_comm i j]
    exact push_here f' (Test.Graft_face g.toGraft f fa)
  rw [Category.assoc, Category.assoc, F.anchor_eval e _ _ ra h, F.anchor_eval f _ _ ra g,
      F.anchor_eval_assoc e' _ _ (h.center.trans ra) h',
      F.anchor_eval_assoc f' _ _ (g.center.trans ra) g', l.direct_comm g h' h g']


/-- Unbounded chamber ingredients. -/
@[instance_reducible] def attach : Attach C P.lo (P.T - 20) where
  X := F.diagram.obj
  proj I := (F.sector I).toPartialSectorProj
  ins u := F.diagram.map u.hom
  anchor u _ hm := F.anchor u hm
  pos := lt_of_lt_of_le (by norm_num) P.min_le
  void := (F.isZero _ (fun a => a.1.nonempty.ne_empty)).eq_of_src ..
  unit_ins _ := by rw [SectorProj.univ, Category.id_comp]
  cut_ins u hs := F.sector_map hs u.hom
  cut_anchor u hm hs := F.sector_anchor u hm hs
  support u hm := F.support_anchor u hm
  retract _ _ := by rw [← Category.assoc, F.retract_anchor, Category.id_comp]
  ins_ins _ _ _ _ := by rw [← F.diagram.map_comp, ← F.diagram.map_comp]; rfl
  anchor_anchor := F.anchor_anchor
  ins_anchor := F.insert_anchor

/-- Formal relay without any horizon restriction. -/
@[instance_reducible] def packet : Packet C := F.attach.packet

lemma packet_full : F.packet.Full := fun I => (F.sector I).univ
lemma packet_window : F.packet.Window P.lo (P.T - 20) := F.attach.window

@[reassoc]
lemma anchor_naturality {Y : Sys P C} {m : Y.Laws} (G : Expansion m)
    (φ : X ⟶ Y) (d : Adds j I J) :
    F.anchor d hr ≫ (F.morph G φ.slice).app I =
      (F.morph G φ.slice).app J ≫ G.anchor d hr := by
  apply G.fixed_ext (domain P) hr
  intro (a : Test P) fa ra
  let h := push_here d fa
  rw [Category.assoc, Category.assoc, F.morph_eval, F.anchor_eval_assoc d _ _ ra h,
      G.anchor_eval d _ _ ra h, F.morph_eval_assoc]
  exact congrArg (_ ≫ ·) (φ.direct h)

end Expansion
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope

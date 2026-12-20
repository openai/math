module

public import OAI.NumberTheory.EllipticRank.IPC.Slice
public import OAI.NumberTheory.EllipticRank.IPC.Wire
public import OAI.NumberTheory.EllipticRank.LEX.Skim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

lemma retain_right {X Y A : Exact E.Ω}
    (l : A.stamp 0 ≤ X) (r : A ≤ Y) : X.Stitch Y A :=
  (show (A.stamp 0).Stitch A A by simpa using Test.stitch_dil A 0 1).up l r

lemma Stage.pair_patch {T : D.Stage} {a b : D.Box} (ma : a ⊆ T.box) (mb : b ⊆ T.box)
    (d : Disjoint a b) {X Y : Exact E.Ω} {x y : ℝ}
    (l : T.τ.Bid none (T.base a + X) x) (r : T.τ.Bid none (T.base b + Y) y)
    (h : X.stamp 0 ≤ tray a) (j : Y.stamp 0 ≤ tray b) :
    T.τ.Bid none (T.base (a ∪ b) + (X + Y)) (x+y) := by
  rw [← T.base_union mb d] at l
  rw [← T.base_union ma d.symm, Finset.union_comm] at r
  exact l.stitch r (.add (.retain_plain (by skim) (by rw [T.base_stamp]; skim))
    (.add (.retain_plain (by skim) (h.trans (by skim))) (retain_right (j.trans (by skim)) (by skim))))

namespace Draw

lemma pull_stamp {F : Type} (X : Exact F) (f : E.Ω → F) :
    (X.pull f).stamp 0 ≤ tap f := by
  induction X using Test.plain_induction with
  | zero => exact Test.nonneg
  | exact =>
    rw [Test.exact_pull, Test.exact_stamp]
    exact Test.exact_le.mpr fun _ _ a => (by simp only [Function.comp_apply]; exact congrArg _ (a.eq le_rfl))
  | add _ _ i j => rw [Test.add_pull,Test.add_stamp]; exact Test.both i j

lemma film_stamp_le (A : Cold P) (x : D.Draw A.slots) : (x.film A).stamp 0 ≤ tray x.box := by
  refine (pull_stamp _ _).trans (Test.exact_le.mpr fun _ _ a => ?_)
  unfold read
  exact congrArg A.c.symbols.symm (funext fun i => a.eq (in_tray (x.mem i) _))

variable {S T : D.Stage} {I : Type} [Fintype I] (A : Cold P)
    (x : D.Draw (.pi fun _ : I => A.slots))

def batch (s : Finset I) := ∑ i ∈ s, (x.nth i).film A
def panel (T : D.Stage) (s : Finset I) := T.base (x.boxes s) + x.batch A s

lemma in_batch {s : Finset I} {i} (m : i ∈ s) :
    (x.nth i).film A ≤ x.batch A s := by unfold batch; apply Test.le_sum m

lemma batch_stamp (s : Finset I) : (x.batch A s).stamp 0 ≤ tray (x.boxes s) := by
  rw [batch,Test.sum_stamp,tray_boxes]
  exact Finset.sum_le_sum fun _ _ => film_stamp_le ..

lemma panel_stamp (mx : x.box ⊆ T.box) (s : Finset I) :
    (x.panel A T s).stamp 0 ≤ T.foot := by
  rw [panel,Test.add_stamp,T.base_stamp,← T.restore ((x.boxes_sub s).trans mx)]
  exact add_le_add le_rfl (x.batch_stamp A s)

lemma panel_model (g : S.Model T) (mx : x.box ⊆ T.box)
    (s : Finset I) (m : ℕ) (n : s.card = m) :
    T.τ.Good (x.panel A T s) ∧ T.τ.p (x.panel A T s) = S.wallet.cold (A.copies m) := by
  let u : Fin m ≃ s := (Fintype.equivFinOfCardEq (by simpa using n)).symm
  let f : Fin m ↪ I := u.toEmbedding.trans (Function.Embedding.subtype _)
  have e : s = Finset.univ.map f := by
    ext i
    rw [Finset.mem_map]
    refine ⟨fun h => ⟨u.symm ⟨i,h⟩,Finset.mem_univ _,?_⟩,?_⟩
    · exact congrArg Subtype.val (u.apply_symm_apply _)
    · rintro ⟨j,_,rfl⟩; exact (u j).property
  have eq : x.panel A T s = T.block (A.copies m) (x.slice f) := by
    rw [panel,batch,e,Finset.sum_map,← slice_box, Stage.block]
    exact congrArg (_ + ·) (film_pi (fun _ => A) (x.slice f)).symm
  have sub : (x.slice f).box ⊆ T.box := by rw [slice_box]; exact (x.boxes_sub _).trans mx
  rw [eq]
  exact ⟨g.sound.toSafe.block_good _ sub,(g.cold _ _ sub).symm⟩

lemma panel_insert [DecidableEq I] (g : S.Model T) (mx : x.box ⊆ T.box)
    {s : Finset I} {i} (n : i ∉ s) :
    T.τ.p (x.panel A T (insert i s)) ≤ S.wallet.cold A + T.τ.p (x.panel A T s) := by
  have u := (x.nth_sub i).trans mx
  have b := (g.sound.toSafe.block_good A u).bid
  rw [← g.cold _ _ u] at b
  refine Bid.cold ?_ (x.panel_model A g mx _ _ rfl).1
  rw [panel,batch,Finset.sum_insert n,boxes_insert]
  exact Stage.pair_patch u ((x.boxes_sub s).trans mx) (x.boxes_dis n).symm b
    (x.panel_model A g mx s _ rfl).1.bid (film_stamp_le ..) (x.batch_stamp A s)

/-- Cost to retain all but one panel slot. -/
lemma panel_erase [DecidableEq I] (g : S.Model T) (mx : x.box ⊆ T.box)
    {n : ℕ} (hn : 2 ≤ n) (card : Fintype.card I = n) (i : I) :
    T.τ.p (x.panel A T (Finset.univ.erase i)) ≤
      S.wallet.cold (A.copies n) - S.wallet.cold A + S.wallet.loss A n := by
  let s := Finset.univ.erase i
  have k : s.card = n - 1 := by simp [s,card]
  obtain ⟨j,m⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have p : (s.erase j).card = n - 2 := by simp [m,k]; omega

  have h := x.panel_insert A g mx (Finset.notMem_erase j s)
  rw [Finset.insert_erase m,(x.panel_model A g mx _ _ p).2] at h
  refine h.trans ?_
  rw [loss]
  refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
  exact le_of_eq (by ring)

lemma bid_erase [DecidableEq I] (g : S.Model T) (mx : x.box ⊆ T.box)
    (i : I) {X : Exact E.Ω} {q : ℝ} (b : T.τ.Bid none (T.base (x.nth i).box + X) q)
    (j : X.stamp 0 ≤ tray (x.nth i).box) :
    T.τ.Bid none (T.base x.box + (x.batch A (Finset.univ.erase i) + X))
      (T.τ.p (x.panel A T (Finset.univ.erase i)) + q) := by
  have h := Stage.pair_patch ((x.boxes_sub _).trans mx) ((x.nth_sub i).trans mx)
    (x.boxes_dis (Finset.notMem_erase i Finset.univ))
    (x.panel_model A g mx _ _ rfl).1.bid b (x.batch_stamp A _) j
  rwa [Finset.union_comm,← boxes_insert,Finset.insert_erase (Finset.mem_univ i),all_boxes] at h

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC

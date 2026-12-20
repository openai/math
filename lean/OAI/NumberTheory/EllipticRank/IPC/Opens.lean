module

public import OAI.NumberTheory.EllipticRank.IPC.Box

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

namespace Stage

variable (S : D.Stage) {a b : D.Box} {x : D.Ticket}

lemma ext {S T : D.Stage} (t : S.τ = T.τ) (b : S.box = T.box) (i : S.ink = T.ink) : S = T := by
  cases S; cases T; congr

lemma y_base (a) : tap D.y.sym ≤ S.base a := Test.fst_le

lemma y_foot : tap D.y.sym ≤ S.foot := Test.fst_le

@[simp] lemma base_stamp (a) : (S.base a).stamp 0 = S.base a := by simp [base]

@[simp] lemma base_dil (a d) : (S.base a).dil d = S.base a := by simp [base]

@[simp] lemma foot_stamp : S.foot.stamp 0 = S.foot := by simp [foot]

@[simp] lemma foot_dil (d) : S.foot.dil d = S.foot := by simp [foot]

@[simp] lemma base_empty : S.base ∅ = S.foot := by simp [base,foot]

@[simp] lemma base_all : S.base S.box = tap D.y.sym := by simp [base]

lemma base_le_base (h : a ⊆ b) : S.base b ≤ S.base a :=
  add_le_add le_rfl (tray_mono (sdiff_le_sdiff_left h) _)

lemma base_le (a) : S.base a ≤ S.foot := by
  rw [← base_empty]
  exact S.base_le_base (Finset.empty_subset _)

lemma in_foot (m : x ∈ S.box) : tap x.sig ≤ S.foot := (in_tray m _).trans Test.snd_le

lemma in_base (m : x ∈ S.box) (n : x ∉ a) : tap x.sig ≤ S.base a :=
  (in_tray (Finset.mem_sdiff.mpr ⟨m,n⟩) _).trans Test.snd_le

lemma base_union (m : b ⊆ S.box) (d : Disjoint a b) :
    S.base (a ∪ b) + tray b = S.base a := by
  unfold base
  have f : S.box \ (a ∪ b) = (S.box \ a) \ b := by ext; simp; tauto
  have i : b ⊆ S.box \ a := fun _ v => Finset.mem_sdiff.mpr ⟨m v,Finset.disjoint_right.mp d v⟩
  rw [f, add_assoc, ← tray_union Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset i]

lemma restore (h : a ⊆ S.box) : S.base a + tray a = S.foot := by
  simpa using S.base_union h (show Disjoint ∅ a by simp)

lemma restore_one (m : x ∈ S.box) : S.base {x} + tap x.sig = S.foot := by
  simpa using S.restore (Finset.singleton_subset_iff.mpr m)

lemma slide_stamp (m : x ∈ S.box) (d) : (S.slide x d).stamp 0 = S.foot := by
  simp [slide,S.restore_one m]

@[simp] lemma plus_empty : S.plus ∅ = S := by simp [plus]

lemma plus_union (d : Disjoint a b) : S.plus (a ∪ b) = (S.plus a).plus b := by
  simp [plus, enlarge_union, Finset.union_assoc, Finset.card_union_of_disjoint d, add_assoc]

lemma plus_comm (a b) : (S.plus a).plus b = (S.plus b).plus a := by
  simp [plus, enlarge_comm, Finset.union_comm a, add_right_comm]

lemma τ_plus (a) : (S.plus a).τ = S.τ.enlarge (sites a) := rfl

lemma box_plus (a) : (S.plus a).box = S.box ∪ a := rfl

lemma base_shift (d : Disjoint S.box b) (n : Disjoint a b) :
    (S.plus b).base a = S.base a + tray b := by
  unfold base
  rw [box_plus, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint n.symm,
    tray_union (d.mono_left Finset.sdiff_subset), add_assoc]

lemma foot_shift (d : Disjoint S.box b) : (S.plus b).foot = S.foot + tray b := by
  simpa using S.base_shift d (show Disjoint ∅ b by simp)

lemma base_put (d : Disjoint S.box b) : (S.plus b).base (a ∪ b) = S.base a := by
  unfold base
  rw [box_plus]
  congr 2
  ext
  simp only [Finset.mem_sdiff, Finset.mem_union]
  grind [Finset.disjoint_left.mp d]

lemma opens (h : Supply S.τ.roots a) : S.Opens (S.plus a) := ⟨_,h,rfl⟩

lemma add_supply (h : Supply S.τ.roots b) (d : Disjoint (sites a) (sites b)) :
    Supply (S.plus a).τ.roots b :=
  h.at_roots (by rw [τ_plus, roots_enlarge]; simp [h.dis,d])

lemma opens_sub (h : Supply S.τ.roots b) (m : a ⊆ b) : (S.plus a).Opens (S.plus b) :=
  ⟨_,S.add_supply (h.sub Finset.sdiff_subset) (h.sdiff m),by
    rw [← plus_union _ Finset.disjoint_sdiff, Finset.union_sdiff_of_subset m]⟩

variable {S} {T U : D.Stage}

lemma Safe.dis (g : S.Safe) (h : Supply S.τ.roots a) : Disjoint S.box a :=
  box_dis (h.dis.mono_left g.sites)

lemma Opens.refl : S.Opens S := ⟨∅,.empty,S.plus_empty.symm⟩

lemma Opens.sub (h : S.Opens T) : S.box ⊆ T.box := by
  obtain ⟨_,_,rfl⟩ := h; exact Finset.subset_union_left

lemma Opens.roots (h : S.Opens T) : S.τ.roots ⊆ T.τ.roots := by
  obtain ⟨_,_,rfl⟩ := h; exact left_sub ..

lemma Opens.trans (h : S.Opens T) (j : T.Opens U) : S.Opens U := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨b,j,rfl⟩ := j
  have d : Disjoint (sites a) (sites b) := j.dis.mono_left (right_sub ..)
  exact ⟨_,h.union (j.mono (left_sub ..)) d,(S.plus_union (box_dis d)).symm⟩

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC

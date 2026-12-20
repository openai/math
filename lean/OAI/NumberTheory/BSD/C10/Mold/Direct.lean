module
public import OAI.NumberTheory.BSD.Cat.Direct.Basic
public import OAI.NumberTheory.BSD.Cat.Direct.Blocks
public import OAI.NumberTheory.BSD.C10.Scan.Mold
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C10.Scan.Blocks
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C08.Ext.SyncProd

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open HeckeWeil.AR

namespace Blocks
variable {L M : Type*} [RankLat L] [RankLat M] {ι : Type*} [Fintype ι]
  {b : Blocks L ι} {c : Blocks M ι}
  (f : BoundedLatticeHom L M)
  (h : ∀ i, f (b.block i) = c.block i)

include h

theorem map_glue (x : ι → L) :
    f (b.glue x) = c.glue (fun i => f (x i)) := by
  simpa [glue, Finset.sup_eq_iSup, map_inf, h] using
    map_finset_sup f Finset.univ (fun i => b.block i ⊓ x i)

theorem map_mask (s : Set ι) :
    f (b.mask s) = c.mask s := by
  classical
  rw [mask_eq_glue, mask_eq_glue, map_glue f h]
  simp only [apply_ite f, map_top, map_bot]

theorem map_grade [LinearOrder ι] (x : L) :
    f (b.grade x) = c.grade (f x) := by
  simp only [grade, map_glue f h, map_sup, map_mask f h]

end Blocks

namespace Stage
open Obj
variable {C D : Stage} [C.Full] [D.Full] {ι : Type} [Fintype ι]
  {X : C.Obj} {Y : ι → C.Obj}
  (F : AddFun C D) [F.Exact] (d : Direct X Y)

theorem AddFun.cut_block (i : ι) :
    F.cut (d.blocks.block i) = (d.map F).blocks.block i := by
  rw [d.blocks_block, Direct.blocks_block, F.cut_range, Direct.inj_map]

theorem AddFun.cut_grade [LinearOrder ι] (x : X.Cut) :
    F.cut (d.blocks.grade x) = (d.map F).blocks.grade (F.cut x) :=
  Blocks.map_grade
    { toFun := F.cut
      map_sup' := F.cut_sup
      map_inf' := F.cut_inf
      map_top' := F.cut_top
      map_bot' := F.cut_bot }
    (F.cut_block d) x

namespace Direct

omit [C.Full] in
theorem gap_cut (U V : ∀ i, (Y i).Cut) :
    gap (d.cut U) (d.cut V) = ∑ i, gap (U i) (V i) := by
  simp only [gap_eq, ← cut_inf, len_cut, Finset.sum_sub_distrib]

theorem dist_cut (U V : ∀ i, (Y i).Cut) :
    dist (d.cut U) (d.cut V) = ∑ i, dist (U i) (V i) := by
  simp only [dist_eq_d1, d1_eq, gap_cut, Finset.sum_add_distrib]

end Direct
end Stage
end OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.ShaFiniteness.Stage.Direct
open Obj

variable {C : Stage} {X : C.Obj} {ι : Type} {Y : ι → C.Obj}

/-- Cut assembly as finite supremum. -/
theorem cut_eq_sup [Fintype ι] (d : Direct X Y) (U : ∀ i, (Y i).Cut) :
    d.cut U = Finset.univ.sup (fun i => (d.inj i).map (U i)) :=
  eq_of_forall_ge_iff fun _ => d.cut_le.trans (by simp)

end OAI.NumberTheory.ShaFiniteness.Stage.Direct

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD
variable {G : PhaseGroup}

namespace Deck
variable (D : Deck G) {ι : Type} [Finite ι] {X : D.A.N.Obj} {Y : ι → D.A.N.Obj}
  (s : Direct X Y) {U : ∀ i, (D.A.nG.obj (Y i)).Cut}
  (h : ∀ i, D.Code (D.A.nb (Y i)) (U i))

include h

private theorem code_piece (i) :
    D.Code (D.A.nb X) (((s.map D.A.nG).inj i).map (U i)) :=
  (h i).map (D.A.nbMap (s.inj i)) (D.A.nb_neutral X)

theorem code_direct : D.Code (D.A.nb X) ((s.map D.A.nG).cut U) := by
  cases nonempty_fintype ι
  rw [Direct.cut_eq_sup]
  exact D.code_finset_sup (D.A.nb_neutral X) fun i _ => code_piece D s h i

theorem tr_direct (z) :
    D.tr (D.A.nb X) ((s.map D.A.nG).cut U) z =
      (s.map D.A.nG).cut (fun i => D.tr (D.A.nb (Y i)) (U i) z) := by
  cases nonempty_fintype ι
  rw [Direct.cut_eq_sup, Direct.cut_eq_sup]
  rw [D.tr_finset_sup (D.A.nb_neutral X) (fun i _ => code_piece D s h i)]
  exact Finset.sup_congr rfl fun i _ =>
    D.tr_map (D.A.nbMap (s.inj i)) (h i) (D.A.nb_neutral X) z

end Deck

namespace AC
variable (A : AC) {ι : Type} {X : A.N.Obj} {Y : ι → A.N.Obj}

theorem good_nb_direct [Finite ι] (s : Direct X Y)
    {U : ∀ i, (A.nG.obj (Y i)).Cut} (h : ∀ i, (A.nb (Y i)).Good (U i)) :
    (A.nb X).Good ((s.map A.nG).cut U) := by
  cases nonempty_fintype ι
  rw [Direct.cut_eq_sup, Finset.sup_eq_iSup]
  simp only [Finset.mem_univ, iSup_true]
  refine Degree.SplitsBlocks.reg_iSup (D := (A.nb X).D) fun i => ?_
  exact ((A.nbMap (s.inj i)).good_map_iff (s.injective_inj i)).mpr (h i)

private theorem splitsBlocks_nb [Fintype ι] (s : Direct X Y) :
    (A.nb X).D.SplitsBlocks (s.map A.nG).blocks := by
  have hc (i) : (A.nb X).Clear ((s.map A.nG).blocks.block i) := by
    rw [← A.nG.cut_block]
    exact A.clear_nG_cut _
  refine ⟨fun i => (hc i).good, ?_⟩
  rw [Bundle.d_D, Bundle.price_top, mass_nb]
  exact (Finset.sum_eq_zero fun i _ => (hc i).price_zero).symm

end AC

namespace C10.Mold
variable {D : Deck G} {ι : Type} {X : D.A.N.Obj} {Y : ι → D.A.N.Obj}

section
variable [Finite ι]

/-- Split mold (requires common shift). -/
structure IsSum (M : Mold D X) (s : Direct X Y) (m : ∀ i, Mold D (Y i)) : Prop where
  cut : M.cut = (s.map D.A.nG).cut (fun i => (m i).cut)
  shift (i) : M.shift = (m i).shift

variable (s : Direct X Y) (c : ℝ) (m : ∀ i, Mold D (Y i))

def sum : Mold D X := ⟨(s.map D.A.nG).cut (fun i => (m i).cut), c⟩

@[simp] theorem sum_cut :
    (sum s c m).cut = (s.map D.A.nG).cut (fun i => (m i).cut) := rfl

@[simp] theorem sum_shift : (sum s c m).shift = c := rfl

theorem isSum (h : ∀ i, c = (m i).shift) : (sum s c m).IsSum s m :=
  ⟨rfl, h⟩

theorem isSum_blank : (blank D X).IsSum s (fun i => blank D (Y i)) :=
  ⟨(Direct.cut_top _).symm, fun _ => rfl⟩

namespace IsSum
variable {s m} {M : Mold D X} (h : M.IsSum s m)
include h

theorem eq {N : Mold D X} (k : N.IsSum s m) (e : M.shift = N.shift) : M = N :=
  Mold.ext (h.cut.trans k.cut.symm) e

theorem good (hm : ∀ i, (m i).Good) : M.Good := by
  rw [Good, h.cut]
  exact D.code_direct s fun i => (hm i).code

theorem tr (hm : ∀ i, (m i).Good) (z) :
    (M.tr z).IsSum s (fun i => (m i).tr z) where
  cut := by
    rw [tr_cut, h.cut]
    exact D.tr_direct s (fun i => (hm i).code) z
  shift i := by rw [tr_shift, h.shift i, tr_shift]

theorem via {X' : D.A.N.Obj} {Y' : ι → D.A.N.Obj} (s' : Direct X' Y')
    (f : X ⟶ₒ X') (g : ∀ i, Y i ⟶ₒ Y' i)
    (comm : ∀ i, f ∘ₒ s.inj i = s'.inj i ∘ₒ g i) :
    (M.via f).IsSum s' (fun i => (m i).via (g i)) where
  cut := by
    rw [via_cut, h.cut]
    refine Direct.map_cut _ _ _ (fun i => D.A.nG.map (g i)) (fun i => ?_) _
    rw [Direct.inj_map, Direct.inj_map, ← AddFun.map_comp, comm, AddFun.map_comp]
  shift := h.shift

end IsSum
end

namespace IsSum
variable [Fintype ι] {s : Direct X Y} {M : Mold D X} {m : ∀ i, Mold D (Y i)}
  (h : M.IsSum s m)
include h

theorem split : (s.map D.A.nG).blocks.Split M.cut :=
  h.cut.symm ▸ Direct.split_cut _ _

theorem len_eq : len M.cut = ∑ i, len (m i).cut := by
  rw [h.cut, Direct.len_cut]

theorem d_eq {U : ∀ i, (D.A.nG.obj (Y i)).Cut} (hu : ∀ i, (D.A.nb (Y i)).Good (U i)) :
    M.d ((s.map D.A.nG).cut U) = ∑ i, (m i).d (U i) := by
  have hsplit := (s.map D.A.nG).split_cut U
  rw [d, ← AC.Bundle.d_D, (D.A.splitsBlocks_nb s).d_split (D.A.good_nb_direct s hu) hsplit,
    hsplit.len_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.shift i, Direct.block_inf_cut, Direct.inj_map]
  exact (m i).d_via (s.injective_inj i) (U i)

theorem W_grade [LinearOrder ι] (t p) :
    M.W t p ≤ M.W t (p.push s.blocks.grade) := by
  unfold W
  have hi := (D.A.splitsBlocks_nb s).pressureOn_grade
    M.cut (M.shift + t) (p.push D.A.nG.cut)
  simpa only [h.split.grade, Penalty.push_push, AddFun.cut_grade] using hi

theorem W_eq (t) (p : Penalty X.Cut) (hp : ∀ u ∈ p, s.blocks.Split u) :
    M.W t p = ∑ i, (m i).W t (p.push (s.inj i).comap) := by
  have hp' (v) (hv : v ∈ p.push D.A.nG.cut) : (s.map D.A.nG).blocks.Split v := by
    obtain ⟨u, hu, rfl⟩ := (p.mem_push ..).mp hv
    obtain ⟨U, rfl⟩ := s.split_iff.mp (hp u hu)
    rw [← Direct.cut_map]
    exact Direct.split_cut ..
  rw [W, (D.A.splitsBlocks_nb s).pressureOn_eq_sum h.split hp']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.shift i, h.cut, Direct.block_inf_cut]
  exact (m i).W_via (s.injective_inj i) t p

theorem W_split (t) {α : Type*} (p : Penalty α) (U : ∀ i, α → (Y i).Cut) :
    M.W t (p.push (fun a => s.cut (fun i => U i a))) =
      ∑ i, (m i).W t (p.push (U i)) := by
  rw [h.W_eq]
  · simp only [Penalty.push_push, Direct.comap_inj_cut]
  · intro u hu
    obtain ⟨_, _, rfl⟩ := (p.mem_push ..).mp hu
    exact s.split_cut _

theorem W_zero (t) : M.W t 0 = ∑ i, (m i).W t 0 := by
  rw [h.W_eq t 0 (by simp)]
  simp only [Penalty.zero_push]

theorem mom_eq (hm : ∀ i, (D.A.nb (Y i)).Good (m i).cut) :
    M.mom = ∑ i, (m i).mom := by
  unfold mom
  rw [h.W_zero, h.cut, h.d_eq hm, Finset.mul_sum, Finset.sum_sub_distrib]

end IsSum

section
variable (M : Mold D X) (κ : Type) [Finite κ]

/-- Multiple identical copies. -/
def copies : Mold D (D.A.N.pi (fun _ : κ => X)) :=
  sum (.pi _) M.shift (fun _ => M)

theorem isSum_copies : (M.copies κ).IsSum (.pi _) (fun _ => M) := isSum _ _ _ (fun _ => rfl)

@[simp] theorem copies_shift : (M.copies κ).shift = M.shift := rfl

@[simp] theorem copies_cut : (M.copies κ).cut = Cut.pi (fun _ : κ => M.cut) := rfl

@[simp] theorem copies_blank : (blank D X).copies κ = blank D _ :=
  ((blank D X).isSum_copies κ).eq (isSum_blank _) rfl

theorem Good.copies {M : Mold D X} (h : M.Good) : (M.copies κ).Good :=
  (M.isSum_copies κ).good fun _ => h

theorem Good.tr_copies {M : Mold D X} (h : M.Good) (z) :
    (M.copies κ).tr z = (M.tr z).copies κ :=
  ((M.isSum_copies κ).tr (fun _ => h) z).eq ((M.tr z).isSum_copies κ) rfl

theorem via_copies {T : D.A.N.Obj} (f : X ⟶ₒ T) :
    (M.copies κ).via (Hom.piMap (fun _ => f)) = (M.via f).copies κ :=
  Mold.ext (Cut.piMap_map_pi (fun _ : κ => D.A.nG.map f) (fun _ => M.cut)) rfl

theorem len_copies : len (M.copies κ).cut = Nat.card κ * len M.cut := by
  cases nonempty_fintype κ
  rw [(M.isSum_copies κ).len_eq]
  simp [Nat.card_eq_fintype_card]

theorem W_copies (t) (p : Penalty X.Cut) :
    (M.copies κ).W t (p.push (fun u => Cut.pi (fun _ => u))) = Nat.card κ * M.W t p := by
  cases nonempty_fintype κ
  simpa [Nat.card_eq_fintype_card] using (M.isSum_copies κ).W_split t p (fun _ => id)

theorem d_copies {U} (h : (D.A.nb X).Good U) :
    (M.copies κ).d (Cut.pi (fun _ => U)) = Nat.card κ * M.d U := by
  cases nonempty_fintype κ
  simpa [Nat.card_eq_fintype_card] using! (M.isSum_copies κ).d_eq (fun _ => h)

theorem mom_copies (h : (D.A.nb X).Good M.cut) :
    (M.copies κ).mom = Nat.card κ * M.mom := by
  cases nonempty_fintype κ
  rw [(M.isSum_copies κ).mom_eq (fun _ => h)]
  simp [Nat.card_eq_fintype_card]

end
end C10.Mold
end OAI.NumberTheory.BSD

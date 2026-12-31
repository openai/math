module

public import OAI.NumberTheory.Langlands.DisplayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Rectangles
import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeClean
import OAI.NumberTheory.Langlands.AF.AFProdSb
import OAI.NumberTheory.Langlands.ObsBasic

/-! Rank of a finite join as a Cloud.Test (hence also *after* washing the inputs). -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open LatticeModifications

open scoped Ac

variable {A B : Cloud} {F : AF A.N B.N} (s : A.Spree B F)
variable {d : ℝ} {X Y : A.N}

private lemma ker_split (u : Mor Y X) (h : ∃ v, v ≫ₐ u = aid X) :
    s.sp ((A.W.eval d).map u).ker = ((F.seq (B.W.eval d)).map u).ker := by
  obtain ⟨v, h⟩ := h
  rw [← Mor.pull_bot, ← Mor.pull_bot ((F.seq _).map _), ← s.sp_bot d X]
  exact (s.obs d).toSpMap.sp_pre_of_split u v h ⊥

private lemma join_push {C D : Ac} [Abel D] (E : AF C D) {X Y : C} (u : Mor Y X)
    (p : Sb (E X)) (q : Sb (E Y)) :
    (E.map (bip.desc (aid X) u)).push (E.prodSb p q) = p ⊔ (E.map u).push q := by
  rw [E.prodSb_eq_sup, Mor.push_sup, ← Mor.seq_push, ← Mor.seq_push,
    ← E.map_seq, ← E.map_seq]
  simp

variable {ι : Type*} (S : Finset ι) (p : ι → Sb (A.W.eval d X))

private lemma spine :
    ∃ (Y : A.N) (u : Mor Y X) (q : Sb (A.W.eval d Y)), (∃ v, v ≫ₐ u = aid X) ∧
    ((A.W.eval d).map u).push q = S.sup p ∧
    ∀ {B : Cloud} {F} (s : A.Spree B F),
      ((F.seq (B.W.eval d)).map u).push (s.sp q) = S.sup (fun i => s.sp (p i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨X, aid _, ⊥, ⟨aid _, by simp⟩, by simp, fun s => ?_⟩
    rw [s.sp_bot, Mor.push_bot, Finset.sup_empty]
  | @insert i S _ ih =>
    obtain ⟨Y, u, q, _, h, h'⟩ := ih
    refine ⟨_, bip.desc (aid X) u, (A.W.eval d).prodSb (p i) q,
      ⟨bip.inl, by simp⟩, ?_, fun s => ?_⟩
    · rw [join_push, h, Finset.sup_insert]
    · rw [s.prodSb, join_push, h', Finset.sup_insert]

lemma test_sup : ∃ t : A.Test, t.gap = rk (S.sup p) ∧
    ∀ {B : Cloud} {F} (s : A.Spree B F),
      (t.sp s).gap = rk (S.sup fun i => s.sp (p i)) := by
  obtain ⟨Y, u, q, hu, h, h'⟩ := spine S p
  refine ⟨⟨d, Y, q, ((A.W.eval d).map u).ker⟩, ?_, fun s => ?_⟩
  · rw [← h]
    exact Epic.gap_kernel _ _
  · change gap (s.sp q) (s.sp ((A.W.eval d).map u).ker) = _
    rw [ker_split _ _ hu, Epic.gap_kernel, h']

end OAI.NumberTheory.Langlands.Cloud

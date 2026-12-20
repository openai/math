module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.TrayProducts

public section

namespace Finset
variable {ι : Type*} {M : Type*} [Monoid M]

lemma ten_slot [DecidableEq ι] {S : Finset ι} {g : ι → M} (i : ι) (hi : i ∈ S)
    (hc : Pairwise fun i j => Commute (g i) (g j)) :
    S.ten g = g i * (S.filter (· ≠ i)).ten g := by
  have he : insert i (S.filter (· ≠ i)) = S := by
    ext j
    by_cases h : j = i
    · simp [h, hi]
    · simp [h]
  conv => lhs; rw [← he]
  exact ten_insert (by simp) (fun _ _ _ _ h => hc h)

lemma ten_univ_slot [DecidableEq ι] [Fintype ι] {g : ι → M} (i : ι)
    (hc : Pairwise fun i j => Commute (g i) (g j)) :
    univ.ten g = g i * (univ.filter (· ≠ i)).ten g :=
  ten_slot i (mem_univ _) hc

end Finset

namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open Sheet
open scoped Classical

variable (s : Kit) [s.PlugLaw] {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)

section Individual

variable (k : A.K) (l r : ℝ)

lemma tray_slot : s.tray A = s.full (A.ind k) (A.ink k) * s.trayErase A k :=
  Finset.ten_univ_slot k (s.commuteTrayFull A)

lemma board_ind :
    s.board t A = s.full (A.ind k) (A.ink k) * s.restInd t A k := by
  rw [board, panel, s.tray_slot A k, Commute.left_comm _ (s.trayErase A k),
    Commute.left_comm]
  · rfl
  all_goals apply Ob.Apart.commute; kit_apart

lemma apart_trayErase (p) :
    (s.plug (.ind (A.ink k)) p).Apart (s.trayErase A k) := by
  kit_apart
  rename_i i hi
  exact A.ink.injective.ne (Finset.mem_filter.mp hi).2.symm

lemma apart_restInd (p) :
    (s.plug (.ind (A.ink k)) p).Apart (s.restInd t A k) := by
  unfold restInd
  exact Ob.Apart.mul_right (by kit_apart) (.mul_right (by kit_apart) (s.apart_trayErase ..))

lemma exitInd_on :
    s.exitInd t A k l r :ₒ s.board t A ⟶ s.window (A.ind k) (A.ink k) l r * s.restInd t A k := by
  rw [s.board_ind t A k, exitInd]
  wt

@[simp, wt]
lemma src_exitInd : (s.exitInd t A k l r).src = s.board t A :=
  (s.exitInd_on ..).src

@[simp, wt]
lemma tgt_exitInd :
    (s.exitInd t A k l r).tgt = s.window (A.ind k) (A.ink k) l r * s.restInd t A k :=
  (s.exitInd_on ..).tgt

lemma exitInd_self : s.exitInd t A k 0 (A.ind k).h = (s.board t A).id := by
  rw [exitInd, project_self, ← Ob.id_mul, ← board_ind]

lemma exitInd_epi {l r : ℝ} (h : Set.Ico l r ⊆ Set.Ico 0 (A.ind k).h) :
    (s.exitInd t A k l r).Epi :=
  (s.project_epi _ _ h).mul (by wt)

lemma trayProject_slot (l r : A.K → ℝ)
    (h : ∀ i, i ≠ k → l i = 0 ∧ r i = (A.ind i).h) :
    s.trayProject A l r =
      s.project (A.ind k) (A.ink k) (l k) (r k) * (s.trayErase A k).id := by
  rw [trayProject, Finset.ten_univ_slot k (s.commuteTrayProject A l r)]
  apply congrArg
  rw [trayErase, trayOn, Ob.id_ten]
  refine Finset.ten_congr' ?_
  intro i hi
  obtain ⟨hl, hr⟩ := h i (Finset.mem_filter.mp hi).2
  rw [hl, hr, s.project_self]

lemma exitInd_trayProject (l r : A.K → ℝ)
    (h : ∀ i, i ≠ k → l i = 0 ∧ r i = (A.ind i).h) :
    s.exitInd t A k (l k) (r k) =
      (s.anc t).id * ((s.plate A.spr A.tint).id * s.trayProject A l r) := by
  rw [exitInd, restInd, Ob.id_mul, Ob.id_mul, s.trayProject_slot A k _ _ h,
    Commute.left_comm, Commute.left_comm _ (s.trayErase A k).id]
  all_goals
    apply Arr.commute_of_apart <;> simp <;> kit_apart

end Individual

section Pin

variable (P : Pins I) (c : P.J ↪ Shade)

lemma plate_slot (j : P.J) :
    s.plate P c =
      s.plug (.spr (c j)) (s.sprPlug P j 1) * s.plateErase P c j :=
  Finset.ten_univ_slot j (s.commutePin c 1)

lemma apart_plateErase (j : P.J) (p) :
    (s.plug (.spr (c j)) p).Apart (s.plateErase P c j) := by
  kit_apart
  rename_i i hi
  exact c.injective.ne (Finset.mem_filter.mp hi).2.symm

lemma pinProject_slot (j : P.J) (r : P.J → ℝ) (h : ∀ i, i ≠ j → r i = 1) :
    s.pinProject P c r =
      s.exit (.spr (c j)) (s.sprPlug P j 1) (s.sprPlug P j (r j)) *
      (s.plateErase P c j).id := by
  refine (Finset.ten_univ_slot j (s.commutePinExit c 1 r)).trans ?_
  apply congrArg
  rw [plateErase, plateOn, Ob.id_ten]
  refine Finset.ten_congr' ?_
  intro i hi
  rw [h i (Finset.mem_filter.mp hi).2, Pi.one_apply, s.exit_self]

variable (j : A.spr.J) (r : ℝ)

lemma board_spr :
    s.board t A =
      s.plug (.spr (A.tint j)) (s.sprPlug A.spr j 1) * s.restSpr t A j := by
  rw [board, panel, s.plate_slot A.spr A.tint j, mul_assoc, Commute.left_comm]
  · rfl
  · apply Ob.Apart.commute; kit_apart

lemma apart_restSpr (p) :
    (s.plug (.spr (A.tint j)) p).Apart (s.restSpr t A j) := by
  unfold restSpr
  exact Ob.Apart.mul_right (by kit_apart) ((s.apart_plateErase ..).mul_right (by kit_apart))

lemma exitSpr_on :
    s.exitSpr t A j r :ₒ s.board t A ⟶
      s.plug (.spr (A.tint j)) (s.sprPlug A.spr j r) * s.restSpr t A j := by
  rw [s.board_spr t A j, exitSpr]
  wt

@[simp, wt]
lemma src_exitSpr : (s.exitSpr t A j r).src = s.board t A :=
  (s.exitSpr_on ..).src

@[simp, wt]
lemma tgt_exitSpr :
    (s.exitSpr t A j r).tgt =
      s.plug (.spr (A.tint j)) (s.sprPlug A.spr j r) * s.restSpr t A j :=
  (s.exitSpr_on ..).tgt

lemma exitSpr_self : s.exitSpr t A j 1 = (s.board t A).id := by
  rw [exitSpr, s.exit_self, ← Ob.id_mul, ← board_spr]

lemma exitSpr_epi {r : ℝ} (h : r ∈ Set.Ioc (0 : ℝ) 1) :
    (s.exitSpr t A j r).Epi :=
  (s.exit_epi _ (.spr h.1 h.2 le_rfl)).mul (by wt)

lemma exitSpr_pinProject (r : A.spr.J → ℝ) (h : ∀ i, i ≠ j → r i = 1) :
    s.exitSpr t A j (r j) =
      (s.anc t).id * (s.pinProject A.spr A.tint r * (s.tray A).id) := by
  rw [exitSpr, restSpr, Ob.id_mul, Ob.id_mul, s.pinProject_slot _ _ j r h,
    Commute.left_comm, mul_assoc]
  apply Arr.commute_of_apart <;> simp <;> kit_apart

end Pin
end OAI.NumberTheory.BSD.RADCOM.C10.Kit

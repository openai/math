module

import OAI.NumberTheory.Langlands.AFBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Header
public import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Entry windows
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

theorem Win.Exact.rk_split {C : Ac} [Abel C] [Measured C] {X : Win C} (e : Exact X)
    {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) (S : Sb (X a c)) :
    rk S = rk ((X.ch a b a c).pull S) + rk ((X.ch a c b c).push S) := by
  change (len C).sb _ = (len C).sb _ + (len C).sb _
  rw [add_comm, Length.sb_pull, (e.monic _ k).ker,Length.sb_bot,add_zero,
    (e.cut h k).exact.range]
  exact (Length.sb_push_add ..).symm

namespace ArithmeticIntersections.First.Disk

open OrdFrame Digit Filter
open scoped Ac

variable [Fire] {o : OrdFrame} {p : Nat.Primes} {F : GField}
  (L : Disk o p)
  {a b c d : ℝ} {X Y : o.plan.rows}

lemma ch_push (h : a ≤ c) (k : b ≤ d) (f : Mor X Y)
    (S : Sb (L.seg a b X)) :
    ((L.W.win Y).ch a b c d).push (((L.seg a b).map f).push S) =
      ((L.seg c d).map f).push (((L.W.win X).ch a b c d).push S) := by
  rw [← Mor.seq_push, ← Mor.seq_push]
  exact congrArg (fun g => Mor.push g S) ((L.W.win.map f).seg_nat h k).symm

lemma move_push (t : ℝ) (f : Mor X Y) (S : Sb (L.seg a b X)) :
    (L.W.clock Y).move t (((L.seg a b).map f).push S) =
      ((L.seg (a+t) (b+t)).map f).push ((L.W.clock X).move t S) := by
  rw [L.W.move_eq,L.W.move_eq,(L.W.shift_exact t).sub_push, ← Mor.seq_push, ← Mor.seq_push]
  exact congrArg (fun g => (Mor.seg g a b).push ((L.W.shift t).sub S))
    ((L.W.iso t).natural f)

namespace Works

open ArithmeticGeometry.Langlands

variable [BoxBranchAPI] {L} {r : Header p F} (e : L.Works r) (m : o.Axes) (W : Width o)
include e

lemma move (hab : a ≤ b) (t : ℝ) :
    (L.W.clock _).move t (L.entry r m W a b) = L.entry r m W (a+t) (b+t) := by
  obtain ⟨U,hu⟩ := (e.good.larger (sub_nonneg.mpr hab)).exists
  have k := add_le_add_left hab t
  have hv : r.Exact U ((b+t) - (a+t)) := by simpa using hu
  rw [← e.send m W hu hab, ← e.send m W hv k, L.move_push]
  have hx := e.tag m hv k
  rw [add_sub_add_right_eq_sub] at hx
  congr 1
  exact ((e.tag m hu hab).move t).unique hx

lemma sub : Win.IsSub (L.W.win _) (L.entry r m W) := by
  intro a b c d h k
  have law := (L.W.law (tape F m W)).toExact
  rcases le_total b c with bc|bc
  · rw [law.ch_zero h k bc, Mor.zero_push]
    exact bot_le
  have ab := h.trans bc
  have cd := bc.trans k
  obtain ⟨U,hu,hv⟩ := ((e.good.larger (sub_nonneg.mpr ab)).and
    (e.good.larger (sub_nonneg.mpr cd))).exists
  rw [← e.send m W hu ab, ← e.send m W hv cd, L.ch_push h k]
  refine Mor.push_mono _ (((e.tag m hu ab).lc h k (e.tag m hv cd)).mpr ?_)
  exact ord_gap_zero ((slotV_progress _ _ _ _ _ (sub_nonneg.mpr cd)
    (sub_nonneg.mpr h) (by linarith : b-a ≤ d-c+(c-a))).mono fun _ g _ _ => g _)

lemma prefix_exact (h : a ≤ b) (k : b ≤ c) (hu : r.Exact W (c-a)) :
    ((L.W.win _).ch a b a c).pull (L.entry r m W a c) = L.entry r m W a b := by
  have hb := sub_nonneg.mpr h
  have hk : b-a ≤ c-a := by linarith
  have tx := (e.tag m hu (h.trans k)).short h k
  refine (tx.congr (slotV_valid _ _ _ _ e.good.step hb)
    ((slotV_cap _ _ _ _ _ hb hk).mono fun _ g _ _ => g _)).unique (e.tag m (hu.shorter hk) h)

lemma suffix_exact (h : a ≤ b) (k : b ≤ c) (hu : r.Exact W (c-a)) :
    ((L.W.win _).ch a c b c).push (L.entry r m W a c) = L.entry r m W b c := by
  refine eq_of_le_of_rk_ge (e.sub m W h le_rfl) ?_
  have hl := (L.W.law _).toExact.rk_split h k (L.entry r m W a c)
  rw [e.prefix_exact m W h k hu] at hl
  have hb := e.fit m (hu.shorter (by linarith : b-a ≤ c-a)) h
  have hc := e.fit m (hu.shorter (by linarith : c-b ≤ c-a)) k
  have ht := e.fit m hu (h.trans k)
  unfold Fits at hb hc ht
  linarith

lemma suffix_push (h : a ≤ b) (k : b ≤ c) :
    ((L.W.win _).ch a c b c).push (L.entry r m W a c) = L.entry r m W b c := by
  have hs := h.trans k
  obtain ⟨U,hu⟩ := (e.good.larger (sub_nonneg.mpr hs)).exists
  rw [← e.send m W hu hs, L.ch_push h le_rfl, e.suffix_exact m U h k hu]
  exact e.send m W (hu.shorter (by linarith)) k

lemma superadd (h : a ≤ b) (k : b ≤ c) :
    rk (L.entry r m W a b) + rk (L.entry r m W b c) ≤ rk (L.entry r m W a c) := by
  rw [(L.W.law _).toExact.rk_split h k (L.entry r m W a c), e.suffix_push m W h k]
  exact add_le_add_left (rk_mono (Mor.push_le_iff.mp (e.sub m W le_rfl k))) _

lemma fits_chain (h : a ≤ b) (k : b ≤ c) (hx : L.Fits r m W a b) (hy : L.Fits r m W b c) :
    L.Fits r m W a c := by
  unfold Fits at *
  have s := e.superadd m W h k
  refine le_antisymm (e.size_le m W (h.trans k)) ?_
  linarith

lemma fits_chain_all {t : ℝ} (ht : 0 < t)
    (h : ∀ ⦃a b : ℝ⦄, a ≤ b → b-a ≤ t → L.Fits r m W a b)
    (hab : a ≤ b) : L.Fits r m W a b := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/t)
  rw [div_lt_iff₀ ht] at hn
  induction n generalizing a with
  | zero => push_cast at hn; linarith
  | succ n ih =>
    rcases le_total (b-a) t with j|j
    · exact h hab j
    · push_cast at hn
      exact e.fits_chain m W (b := a+t) (by linarith) (by linarith)
        (h (by linarith) (by linarith)) (ih (by linarith) (by linarith))

lemma strict (fit : ∀ ⦃a b⦄, a ≤ b → L.Fits r m W a b) :
    Win.Strict (L.W.win _) (L.entry r m W) (r.size m) where
  isSub := e.sub m W
  pull h k := by
    symm
    refine eq_of_le_of_rk_ge (Mor.push_le_iff.mp (e.sub m W le_rfl k)) ?_
    have hl := (L.W.law _).toExact.rk_split h k (L.entry r m W _ _)
    unfold Fits at fit
    rw [e.suffix_push m W h k, fit k, fit (h.trans k)] at hl
    rw [fit h]
    linarith
  push := e.suffix_push m W
  len h := fit h

end Works
end ArithmeticIntersections.First.Disk
end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Win
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Total

/-!
# Finite averages and local windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable {R : Arith} (v : R.Place) (a b : ℝ) {ι : Type} (X : ι → R.Bundle)

namespace Fold

variable (t : Fold ι)

theorem win_length (s) :
    v.len (t.win v a b X s).obj = t.total (fun i => v.len (s i).obj) := by
  induction t with
  | leaf => rw [total_leaf]; rfl
  | pair _ _ ih ik => rw [total_pair, win, bipWin.length, ih, ik]

theorem win_sp {m} (hm : SpecWin v a b m) (c) :
    t.win v a b X (fun i => m.sp a b (X i) (c i)) =
      m.sp a b (t.bundle X) (t.cut X c) := by
  induction t with
  | leaf => rfl
  | pair _ _ ih ik => rw [win, ih, ik, ← hm.bip]; rfl

theorem win_top : t.win v a b X (fun _ => ⊤) = ⊤ := by
  induction t with
  | leaf => rfl
  | pair _ _ ih ik => rw [win, ih, ik, bipWin.top]

theorem win_bot : t.win v a b X (fun _ => ⊥) = ⊥ := by
  induction t with
  | leaf => rfl
  | pair _ _ ih ik => rw [win, ih, ik, bipWin.bot]

theorem win_inf (s u) :
    t.win v a b X (fun i => s i ⊓ u i) = t.win v a b X s ⊓ t.win v a b X u := by
  induction t with
  | leaf => rfl
  | pair _ _ ih ik => rw [win, ih, ik, bipWin.inf]; rfl

theorem win_sup (s u) :
    t.win v a b X (fun i => s i ⊔ u i) = t.win v a b X s ⊔ t.win v a b X u := by
  induction t with
  | leaf => rfl
  | pair _ _ ih ik => rw [win, ih, ik, bipWin.sup]; rfl

end Fold

namespace Avg

variable (t : Avg R ι)

theorem Valid.win_length (ht : t.Valid) (s) :
    v.len (t.win v a b X s).obj = avgReal (fun i => v.len (s i).obj) := by
  rw [win, Fold.win_length]
  exact ht.total_eq _ (fun _ => ampWin.length ..)

theorem win_sp {m} (hm : SpecWin v a b m) (c) :
    t.win v a b X (fun i => m.sp a b (X i) (c i)) =
      m.sp a b (t.bundle X) (t.cut X c) := by
  simp only [win, ← hm.amp]
  exact Fold.win_sp _ _ _ _ _ hm _

theorem win_top : t.win v a b X (fun _ => ⊤) = ⊤ := by
  simp only [win, ampWin.top, Fold.win_top]

theorem win_bot : t.win v a b X (fun _ => ⊥) = ⊥ := by
  simp only [win, ampWin.bot, Fold.win_bot]

theorem win_inf (s u) :
    t.win v a b X (fun i => s i ⊓ u i) = t.win v a b X s ⊓ t.win v a b X u := by
  simp only [win, ampWin.inf, Fold.win_inf]

theorem win_sup (s u) :
    t.win v a b X (fun i => s i ⊔ u i) = t.win v a b X s ⊔ t.win v a b X u := by
  simp only [win, ampWin.sup, Fold.win_sup]

end Avg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

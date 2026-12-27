module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Advance

/-! # Chamber-supported propagation -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rope

open Relay (chamber sector_chamber)

variable {P : Config} {C : Type*} [Category* C] {X : Sys P C}

abbrev Test.watch (a : Test P) := chamber a.face a.center

abbrev Sys.watch (X : Sys P C) (a : Test P) := X.cut a a.watch

@[reassoc] lemma active_watch [Preadditive C] (l : X.Laws) (k n i) :
    X.active k n i ≫ X.watch _ = X.active k n i := by
  unfold Sys.active
  rw [assoc]
  exact congrArg _ ((l.proj _).comp_of_subset (P.sector_zone ..) (sector_chamber ..)
    Set.inter_subset_left)

end BSD.P4.Rope

namespace BSD.P4.Rec

open Rope P3.Stars

variable {P : Config} {C : Type*} [Category* C] [Preadditive C]

namespace Scan.Gain

variable {A B D K L M : C} {S : Scan A K} {T : Scan B L} {U : Scan D M}

lemma join {f : A ⟶ B} {g : B ⟶ D} {o a b c d : ℝ}
    (hf : S.Gain T f (o+b) a b) (hg : T.Gain U g (o+d) c d)
    (hb : 0 ≤ b) {x y} (hx : x ≤ a+c) (hy : b+d ≤ y) :
    S.Gain U (f ≫ g) (o+y) x y :=
  (hf.comp hg (by linarith) (by linarith)).relax le_rfl hx hy

end Scan.Gain

structure Sentinel {X : Sys P C} {K : Test P → C} (σ : ∀ a, Scan (X.obj a) (K a))
    (S : Set Window) (o : ℝ) : Prop where
  post {a b} (e : Step P a b) (c : a.center = b.center) :
    X.watch a ≫ X.step e ≫ X.watch b = X.step e ≫ X.watch b
  step {a b} (e : Step P a b) : a.Windows S → b.Windows S →
    (σ a).Gain (σ b) (X.step e) (o + max 0 e.hi) e.lo e.hi
  watch {a b} (e : Step P a b) : a.Windows S → b.Windows S →
    (σ a).Gain (σ b) (X.step e ≫ X.watch b) (o + max 0 e.hi) (max 0 e.lo) (max 0 e.hi)

namespace Sentinel
variable {X : Sys P C} {K : Test P → C} {σ : ∀ a, Scan (X.obj a) (K a)}
variable {S : Set Window} {o : ℝ} {a b : Test P}

private lemma budget (e : Step P a b) (le : -0.1 ≤ e.lo) :
    max 0 e.hi ≤ e.hi + e.slow :=
  max_le ((e.lo_add_slow_nonneg le).trans (add_le_add e.lo_le_hi le_rfl))
    (by simp)

variable (h : Sentinel σ S o)
include h

lemma stable (w : Word (Step P) a b)
    (hw : w.On (fun t => t.Windows S)) (hl : w.All (fun e => -0.1 ≤ e.lo)) :
    (σ a).Gain (σ b) (w.eval X.val)
      (o + (w.weight Step.hi + w.weight Step.slow))
      (w.weight Step.lo) (w.weight Step.hi + w.weight Step.slow) := by
  induction w with
  | nil =>
    simp only [Word.weight, Nat.cast_zero, add_zero]
    exact Scan.Gain.id _ _
  | snoc p e ih =>
    simp only [Word.weight, Nat.cast_add]
    have z := (h.step e hw.1.dst hw.2).relax le_rfl le_rfl (le_max_right 0 _)
    exact (ih hw.1 hl.1).join z (weight_hi_add_slow_nonneg p hl.1) le_rfl
      (by linarith only [budget e hl.2])

lemma guarded (w : Word (Step P) a b)
    (hw : w.On (fun t => t.Windows S)) (hl : w.All (fun e => -0.1 ≤ e.lo))
    (k : w.weight Step.slow ≤ 1) :
    (σ a).Gain (σ b) (w.eval X.val ≫ X.watch b)
      (o + (w.weight Step.hi + w.weight Step.slow))
      (max 0 (w.weight Step.lo)) (w.weight Step.hi + w.weight Step.slow) := by
  induction w with
  | nil =>
    let e : Step P a a := .cut a.watch (Relay.sector_chamber ..)
    have z := h.step e hw hw
    rw [e.hi_eq_zero rfl,e.lo_eq_zero rfl] at z
    simp only [Word.weight, Nat.cast_zero, add_zero, max_self] at z ⊢
    change (σ a).Gain _ (𝟙 (X.obj a) ≫ _) _ _ _
    rw [id_comp]
    exact z
  | @snoc x y p e ih =>
    have z := h.watch e hw.1.dst hw.2
    have n := weight_hi_add_slow_nonneg p hl.1
    simp only [Word.weight, Word.eval, Nat.cast_add, assoc] at k ⊢
    by_cases c : x.center = y.center
    · rw [show X.val.step e = X.step e from rfl, ← h.post e c, ← assoc]
      exact (ih hw.1 hl.1 (by omega)).join z n
        (max_le (add_nonneg (le_max_left ..) (le_max_left ..))
          (add_le_add (le_max_right ..) (le_max_right ..)))
        (by linarith only [budget e hl.2])
    · refine (h.stable p hw.1 hl.1).join z n
        (max_le ?_ (add_le_add le_rfl (le_max_right ..)))
        (by linarith only [budget e hl.2])
      have s : ((p.weight Step.slow : ℕ) : ℝ) ≤ max 0 e.lo := by
        by_cases f : 4 ≤ e.lo
        · have : p.weight Step.slow ≤ 4 := by omega
          exact le_max_of_le_right (le_trans (by exact_mod_cast this) f)
        · have : e.slow = 1 := _root_.ite_eq_right (not_or.mpr ⟨c,f⟩)
          simp [show p.weight Step.slow = 0 by omega]
      exact (weight_lo_add_slow_nonneg p hl.1).trans (add_le_add le_rfl s)

lemma eval {l N} {d D} {p : Expr (Step P) a b} (g : GoodExpr S l N 1 d D p)
    (le : max 0 d ≤ D+1) :
    (σ a).Gain (σ b) (X.eval p ≫ X.watch b) (o + (D+1)) (max 0 d) (D+1) := by
  replace g := g.all
  unfold Sys.eval
  induction p using Multiset.induction with
  | empty =>
    rw [Expr.eval_zero,zero_comp]
    exact Scan.Gain.zero _ _ le
  | cons x p ih =>
    rw [Expr.all_cons] at g
    rw [Expr.eval_cons,add_comp]
    refine Scan.Gain.add ?_ (ih g.2)
    have k := g.1
    have r := add_le_add k.hi (Nat.cast_le (α := ℝ) |>.mpr k.slow)
    rw [Nat.cast_one] at r
    have z := (h.guarded _ k.windows k.stable_lo k.slow).relax
      (add_le_add (le_refl o) r) (max_le_max le_rfl k.lo) r
    cases x.1
    · rw [Expr.sign, neg_comp]; exact z.neg
    · exact z

lemma run {i j k m} {p : Grid P i j k m} (l : X.Laws) (x y)
    {S₀ T d D}
    (g : GoodExpr S S₀ T 1 d D (p x y))
    (le : max 0 d ≤ D+1)
    (post : X.run p x y ≫ X.active k _ y = X.run p x y) :
    (σ _).Gain (σ _) (X.run p x y) (o + (D+1)) (max 0 d) (D+1) := by
  have e : X.run p x y ≫ X.watch _ = X.run p x y := by
    rw [← post, assoc, active_watch l]
  rw [← e]
  exact h.eval g le

end Sentinel
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer

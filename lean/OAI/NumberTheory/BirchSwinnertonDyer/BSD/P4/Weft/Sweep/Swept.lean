module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Lines

/-!
# Winding through the fixed-window program

A sweep twists the star system by charging the spokes crossed. On
residual blocks in lane coordinates, because of the recurrence advance
bounds, we can carry the winding all the way out of the program and
determine it at the endpoints. (The bin errors only apply at steps
that actually change center.)

We also include invariance of the active projectors — they use
no center changes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open CategoryTheory Limits

open Rope P5.Delta P3

variable {ι : Type} {k : Schedule ι}
  {P : Config} {a b : Test P}
  {C : Type*} [Category* C] [Preadditive C] {X : Sys P C}

namespace Sweep

/-! ## Active invariance -/

variable (s : Sweep k X) (u : Wheel C)

lemma wind_rm {j} (e : a.Rem b j) :
    (s.wind u).rm e = X.rm e := by
  rw [Sys.rm, s.wind_fixed u _ e.shrink.center]
  rfl

lemma twine_rm {j} (e : a.Rem b j) :
    Twine (s.m b) (s.m a) (X.rm e) :=
  (s.fixed e.shrink.le e.shrink.center).comp (s.direct e.direct)

section
variable (l : ℕ) (n : ℤ) (i : Center n)

lemma wind_factor (j : ℕ) :
    (s.wind u).factor l n i j = X.factor l n i j := by
  rw [Sys.factor, Sys.factor]
  split
  · rename_i p
    let h := Test.erase_rem p (P.F_window l)
    change 𝟙 _ - (s.wind u).rm h ≫ (s.wind u).arr h.le = _
    rw [s.wind_rm, s.wind_fixed u _ h.center.symm]
  · rfl

lemma wind_factors (j : ℕ) :
    (s.wind u).factors l n i j = X.factors l n i j := by
  induction j <;> simp [*, wind_factor]

lemma wind_active :
    (s.wind u).active l n i = X.active l n i := by
  rw [Sys.active, Sys.residual, s.wind_factors]
  rfl

abbrev cellMark := s.m (P.cell l n i)

lemma twine_factor (j : ℕ) :
    Twine (s.cellMark l n i) (s.cellMark l n i) (X.factor l n i j) := by
  rw [Sys.factor]
  split
  · rename_i p
    let h := Test.erase_rem p (P.F_window l)
    change Twine _ _ (𝟙 _ - _)
    rw [sub_eq_add_neg]
    exact (Twine.id _).add (((s.twine_rm h).comp (s.fixed h.le h.center.symm)).neg)
  · exact .id _

lemma twine_factors (j : ℕ) :
    Twine (s.cellMark l n i) (s.cellMark l n i) (X.factors l n i j) := by
  induction j with
  | zero => exact .id _
  | succ j h => exact h.comp (s.twine_factor l n i j)

lemma twine_residual :
    Twine (s.cellMark l n i) (s.cellMark l n i) (X.residual l n i) :=
  s.twine_factors l n i _

end

variable {R : ℤ → C}

abbrev lines (L : Lines X R) : Lines (s.wind u) R := ⟨L.give, L.take⟩

lemma fits {L : Lines X R} (h : L.Fits) : (s.lines u L).Fits where
  diag n i := by rw [s.wind_active]; exact h.diag ..
  off d := by rw [s.wind_active]; exact h.off d

/-! ## Winding bounds for programs -/

def lower (w : Word (Step P) a b) :=
  w.weight Step.lo - (w.weight Step.changes : ℕ) / 1000

def upper (w : Word (Step P) a b) :=
  w.weight Step.hi + (w.weight Step.changes : ℕ) / 1000

lemma lower_snoc (w : Word (Step P) a b) {c} (e : Step P b c) :
    lower (w.snoc e) = lower w + lo b c := by
  simp only [lower, Word.weight, lo_step e, Nat.cast_add]
  ring

lemma upper_snoc (w : Word (Step P) a b) {c} (e : Step P b c) :
    upper (w.snoc e) = upper w + hi b c := by
  simp only [upper, Word.weight, hi_step e, Nat.cast_add]
  ring

lemma flow_word (w : Word (Step P) a b)
    (e : upper w - lower w < k.l) :
    Flow (s.m a) (s.m b) u (lower w) (upper w)
      (w.eval X.val) (w.eval (s.wind u).val) := by
  induction w with
  | nil =>
    simp only [lower, upper, Word.weight, Nat.cast_zero, zero_div, sub_zero, add_zero]
    exact (Twine.id _).flow
  | @snoc b c w f ih =>
    rw [lower_snoc, upper_snoc] at *
    have : lo b c ≤ hi b c := by
      rw [lo_step f, hi_step f]
      linarith [f.lo_le_hi, show (0 : ℝ) ≤ f.changes by positivity]
    exact (ih (by linarith)).comp (s.flow_step u f) e

open Stars

variable {S : Set Window} {l N : ℕ}

/-- Coarse delay window for perturbation words,
including the bin errors. -/
lemma slack {w : Word (Step P) a b}
    (h : GoodWord S l N 1 (P.lo-0.1) (6*P.T+0.1) w) :
    9 ≤ lower w ∧ upper w ≤ 7 * P.T := by
  have : ((w.weight Step.slow : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast h.slow
  constructor
  · unfold lower
    linarith [P.min_le, h.lo, weight_changes_bound w h.stable_lo]
  · unfold upper
    have t := h.changes_bound
    rw [Nat.cast_one] at t
    linarith [P.large, h.hi]

include s in
lemma narrow : 7 * P.T - 9 < k.l := by linarith [s.room, P.large]

lemma flow_good (w : Word (Step P) a b)
    (h : GoodWord S l N 1 (P.lo-0.1) (6*P.T+0.1) w) :
    Flow (s.m a) (s.m b) u 9 (7 * P.T)
      (w.eval X.val) (w.eval (s.wind u).val) := by
  obtain ⟨i,j⟩ := slack h
  exact (s.flow_word u w (by linarith [s.narrow])).mono i j

lemma flow_expr (f : Expr (Step P) a b)
    (h : f.All (GoodWord S l N 1 (P.lo-0.1) (6*P.T+0.1))) :
    Flow (s.m a) (s.m b) u 9 (7 * P.T)
      (f.eval X.val) (f.eval (s.wind u).val) := by
  induction f using Multiset.induction with
  | empty => rw [Expr.eval_zero, Expr.eval_zero]; exact .zero
  | cons x r ih =>
    rw [Expr.all_cons] at h
    rw [Expr.eval_cons, Expr.eval_cons]
    refine .add ?_ (ih h.2) s.narrow
    have q := s.flow_good u x.2 h.1
    cases x.1
    · exact q.neg
    · exact q

lemma flow_delta {p : Script P} (q : p.Quality) (t n i j) :
    Flow (s.cellMark 0 n i) (s.cellMark 0 (t.dst n) j) u 9 (7*P.T)
      (X.run (p.delta t n) i j) ((s.wind u).run (p.delta t n) i j) := by
  obtain ⟨S,c,-,f⟩ := q 0
  exact s.flow_expr u _ (f.delta t n i j).all

/-- Every residual block, including those with echo source or
target, acquires the single winding determined by phase bin order. -/
lemma flow_perturbation {p : Script P} (q : p.Quality)
    (L : Lines X R) (m : ∀ n, Mark k (R n))
    (give : ∀ n i, Twine (s.cellMark 0 n i) (m n) (L.give n i))
    (take : ∀ n i, Twine (m n) (s.cellMark 0 n i) (L.take n i))
    (t n) :
    Flow (m n) (m (t.dst n)) u 9 (7*P.T)
      ((p.perturbation L).get t n)
      ((p.perturbation (s.lines u L)).get t n) := by
  rw [Script.perturbation_get, Script.perturbation_get]
  refine .sum (fun i _ => .sum (fun j _ => ?_) s.narrow) s.narrow
  exact ((s.flow_delta u q t n i j).right (give _ j)).left (take _ i)

end Sweep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

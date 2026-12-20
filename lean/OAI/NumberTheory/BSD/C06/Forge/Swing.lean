module

public import OAI.NumberTheory.BSD.C06.Forge.Boundary
public import OAI.NumberTheory.BSD.C06.Forge.Cycles
public import OAI.NumberTheory.BSD.C06.Forge.Quad
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import Mathlib.Tactic.Module
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.C06.Poly.Basic

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Scene

open EP FMat
open scoped ComplexOrder

variable {A : Scene} {P : A.Piece → Poly} {i j : Color}

structure Actual (P : A.Piece → Poly) (L : A.Piece → Width → ℝ) : Prop where
  nn (p) (W) : 0 ≤ L p W
  pd (p) {W} : GoodWidthIn (A.scope p) W → W.PD (A.scope p) → L p W = P p W
  rename {p f} : Renames (A.scope p) f → ∀ ⦃W⦄, GoodWidthIn (A.scope p) W →
    L (A.rename p f) (pullW (graphW (A.scope p) f) W) = L p W
  split {p q} : Disjoint (A.scope p) (A.scope q) → ∀ ⦃W V⦄, GoodWidthIn (A.scope p) W →
    GoodWidthIn (A.scope q) V → L (A.join p q) (W+V) = L p W * L q V
  rising (p) {W} : GoodWidthIn (A.scope p) W → ∀ ⦃c z⦄, GoodRowIn (A.scope p) c z →
    Boundary.Rising (fun r => L p (W + (r:ℝ) • outer z))

namespace Actual

private theorem rot (x y : MarkRow) (k t n : ℝ) :
    (t/2) • (outer x + outer y) + (t/4) • outer ((k+1) • x + (k-1) • y) +
      (n+t/4-(t/4)*k^2) • outer (x+y) =
    ribbon x y (k*t/2+t) (-(k*t/2)+t) + n • outer (x+y) := by
  simp only [outer_add, square_smul, crossW_smul_left, crossW_smul_right, ribbon]
  module

private theorem rot_le (x y : MarkRow) {r t n : ℝ} (ht : 0 < t) (hn : r^2 / t < n) :
    (t/2) • (outer x + outer y) ≤ ribbon x y (r+t) (-r+t) + n • outer (x+y) := by
  have m := rot x y (2*r/t) t n
  rw [div_mul_cancel₀ _ ht.ne', mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at m
  rw [← m]
  apply le_add_of_le_of_nonneg
  · exact le_add_of_nonneg_right (smul_nonneg (by positivity) (outer_nonneg _))
  · apply smul_nonneg _ (outer_nonneg _)
    rw [show t/4 * (2*r/t)^2 = r^2/t by field_simp; ring]
    linarith

variable {s : Scope} {x y x' y' : MarkRow}

private theorem swing_le (x y x' y' : MarkRow)
    {r t n : ℝ} (ht : 0 < t) (hn : r^2 / t < n) :
    (t/2) • checkered x y x' y' 1 1 1 1 ≤
    checkered x y x' y' (r+t) (-r+t) (-r+t) (r+t) +
      n • outer (x+x') + n • outer (y+y') := by
  have m := add_le_add (rot_le x x' ht hn)
    (rot_le y y' (r := -r) (n := n) ht (by rwa [neg_sq]))
  rw [neg_neg, ← smul_add] at m
  simp only [checkered, ribbon, one_smul] at m ⊢
  apply le_trans _ (m.trans (le_of_eq (by abel)))
  exact le_of_eq (congrArg _ (by abel))

private theorem swing_sub_le (x y x' y' : MarkRow)
    {r t n : ℝ} (ht : 0 < t) (hn : r^2 / t < n) :
    (t/2) • checkered x y x' y' 1 1 1 1 ≤
    checkered x y x' y' (r+t) (-r+t) (-r+t) (r+t) +
      n • outer (x-x') + n • outer (y-y') := by
  have e (z : MarkRow) : outer (-z) = outer z := by ext : 1; simp
  simpa only [checkered, ribbon, e, sub_eq_add_neg] using swing_le x y (-x') (-y') ht hn

private def push (x y x' y' : MarkRow) (r a b c d : ℝ) : Width :=
  checkered x y x' y' r (-r) (-r) r +
    (a • outer (x+x') + b • outer (y+y') + (c • outer (x-x') + d • outer (y-y')))

private theorem push_diag (x y x' y' : MarkRow) (r t : ℝ) :
    push x y x' y' r (t/2) (t/2) (t/2) (t/2) =
      checkered x y x' y' (r+t) (-r+t) (-r+t) (r+t) := by
  simp only [push, checkered, ribbon, outer_add, outer_sub]
  module

private theorem push_p (x y x' y' : MarkRow) (r t n : ℝ) :
    push x y x' y' r (t/2+n) (t/2+n) (t/2) (t/2) =
    checkered x y x' y' (r+t) (-r+t) (-r+t) (r+t) + n • outer (x+x') + n • outer (y+y') := by
  rw [← push_diag]; simp only [push, add_smul]; abel

private theorem push_m (x y x' y' : MarkRow) (r t n : ℝ) :
    push x y x' y' r (t/2) (t/2) (t/2+n) (t/2+n) =
    checkered x y x' y' (r+t) (-r+t) (-r+t) (r+t) + n • outer (x-x') + n • outer (y-y') := by
  rw [← push_diag]; simp only [push, add_smul]; abel

private theorem sq_good (h : GoodRowIn s i x) (d : AllDiv s) (r : ℚ) :
    GoodWidthIn s ((r:ℝ) • outer x) := by
  rw [Rat.cast_smul_eq_qsmul]
  exact GoodWidthIn.qsmul (GoodRowIn.outer h) d r

variable {L : A.Piece → Width → ℝ}
variable (a : Actual P L)

include a in
private theorem rise {p : A.Piece} (f : ℚ → Width) (g : GoodRowIn (A.scope p) i x)
    (g0 : GoodWidthIn (A.scope p) (f 0))
    (e : ∀ r, f r = f 0 + (r:ℝ) • outer x) :
    Boundary.Rising (fun r => L p (f r)) := by
  rw [show (fun r => L p (f r)) = (fun r : ℚ => L p (f 0 + (r:ℝ) • outer x)) from
    funext fun r => congrArg _ (e r)]
  exact a.rising p g0 g

section double

variable {ℓ : ℚ → ℚ → ℝ} {p : A.Piece}
variable (q : Quad (A.scope p) (P p) x y x' y')
    (tr : opTrace (e x x' * e y y') (P p) = 1)
variable (hx : GoodRowIn (A.scope p) i x) (hx' : GoodRowIn (A.scope p) i x')
    (hy : GoodRowIn (A.scope p) j y) (hy' : GoodRowIn (A.scope p) j y')
variable (sp : ∀ r s t u : ℚ, L p (checkered x y x' y' r s t u) = ℓ r s * ℓ t u)
include hx hx' hy hy'

private theorem push_good (r a b c d : ℚ) :
    GoodWidthIn (A.scope p) (push x y x' y' r a b c d) := by
  have div := A.allDiv p
  unfold push
  rw [← Rat.cast_neg]
  repeat' first | apply GoodWidthIn.add | apply sq_good | apply GoodRowIn.add | apply GoodRowIn.sub | assumption

include a q tr

private theorem swings (r t n : ℚ) (ht : 0 < t) (hn : r^2/t < n) :
    L p (push x y x' y' r (t/2+n) (t/2+n) (t/2) (t/2)) =
      4 * (t:ℝ)^2 + 8 * (n:ℝ) * t ∧
    L p (push x y x' y' r (t/2) (t/2) (t/2+n) (t/2+n)) =
      4 * (t:ℝ)^2 + 8 * (n:ℝ) * t := by
  have ax : Aligned x x' := ⟨_, hx.1.toRealRow, hx'.1.toRealRow⟩
  have ay : Aligned y y' := ⟨_, hy.1.toRealRow, hy'.1.toRealRow⟩
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hn' : (r:ℝ)^2/t < n := by exact_mod_cast hn
  have pos : (((t:ℝ)/2) • checkered x y x' y' 1 1 1 1).PD (A.scope p) := by
    rw [q.one]
    exact PD.proj.smul (by positivity)
  constructor
  · have g := push_good hx hx' hy hy' r (t/2+n) (t/2+n) (t/2) (t/2)
    push_cast at g
    rw [push_p] at g ⊢
    rw [a.pd _ g (pos.mono g.2 (swing_le _ _ _ _ ht' hn')), q.swing_add ax ay tr]; ring
  · have g := push_good hx hx' hy hy' r (t/2) (t/2) (t/2+n) (t/2+n)
    push_cast at g
    rw [push_m] at g ⊢
    rw [a.pd _ g (pos.mono g.2 (swing_sub_le _ _ _ _ ht' hn')), q.swing ax ay tr]; ring

include sp

private theorem double (r : ℚ) :
    Boundary.Double ℓ r (fun v w c d => L p (push x y x' y' r v w c d)) where
  nn _ _ _ _ := a.nn _ _
  m₁ _ _ _ := by
    refine a.rise _ (GoodRowIn.add hx hx') (push_good hx hx' hy hy' ..) ?_
    intro; simp only [push, Rat.cast_zero, zero_smul]; abel
  m₂ _ _ _ := by
    refine a.rise _ (GoodRowIn.add hy hy') (push_good hx hx' hy hy' ..) ?_
    intro; simp only [push, Rat.cast_zero, zero_smul]; abel
  m₃ _ _ _ := by
    refine a.rise _ (GoodRowIn.sub hx hx') (push_good hx hx' hy hy' ..) ?_
    intro; simp only [push, Rat.cast_zero, zero_smul]; abel
  m₄ _ _ _ := by
    refine a.rise _ (GoodRowIn.sub hy hy') (push_good hx hx' hy hy' ..) ?_
    intro; simp only [push, Rat.cast_zero, zero_smul]; abel
  diag t := by
    have e := sp (r+t) (-r+t) (-r+t) (r+t)
    push_cast at e ⊢
    rw [push_diag, e]
  swing t ht := ⟨_, fun n hn => by
    push_cast; exact a.swings q tr hx hx' hy hy' r t n ht hn⟩

end double

end Actual

namespace Pair
variable (x : A.Pair i j)

theorem goodA : GoodRowIn x.scope i x.a.row := .axis x.am x.ac x.adiv
theorem goodB : GoodRowIn x.scope j x.b.row := .axis x.bm x.bc x.bdiv

theorem stripe_good (r t : ℚ) : GoodWidthIn x.scope (x.stripe r t) :=
  GoodWidthIn.add (Actual.sq_good x.goodA (A.allDiv _) r) (Actual.sq_good x.goodB (A.allDiv _) t)

theorem stripe_pd {r t : ℝ} (hr : 0 < r) (ht : 0 < t) : (x.stripe r t).PD x.scope := by
  have p (i : Axis) : i.sq.PD {i} := by rw [i.sq_eq_proj]; exact .proj
  have e : x.scope = {x.a} ∪ {x.b} := by simp [scope, x.scope_eq]
  rw [e]
  exact ((p _).smul hr).add_union ((p _).smul ht)

end Pair

namespace Actual

variable {L : A.Piece → Width → ℝ} (a : Actual P L)
include a

private theorem single {x : A.Pair i j} (nx : x.Normalized P) :
    Boundary.Single (fun r t => L x.p (x.stripe r t)) where
  nn _ _ := a.nn _ _
  first _ := a.rise _ x.goodA (x.stripe_good ..) (by intro; simp [Pair.stripe, ribbon, add_comm])
  second _ := a.rise _ x.goodB (x.stripe_good ..) (by intro; simp [Pair.stripe, ribbon])
  pos hr ht := by rw [a.pd _ (x.stripe_good ..)
    (x.stripe_pd (by positivity) (by positivity)), nx.stripe]

theorem stripe_rename (x : A.Pair i j) {f : Axis → Axis} (hf : Renames x.scope f)
    (r t : ℚ) :
    L (x.rename f hf).p ((x.rename f hf).stripe r t) = L x.p (x.stripe r t) := by
  rw [← a.rename hf (x.stripe_good ..), Pair.stripe, Pair.stripe, ribbon, ribbon,
    pullW_add, pullW_smul, pullW_smul,
    pullW_graph_sq x.am, pullW_graph_sq x.bm]
  rfl

/-- Through the boundary for a normalized, backtracking pair. -/
theorem through (h : A.Law P) (pos : A.Positive P)
    {x : A.Pair i j} (nx : x.Normalized P) (px : pairing x.arr x.arr P = 1)
    {u v : ℚ} (huv : 0 < u+v) : L x.p (x.stripe u v) = (u:ℝ) + v := by
  apply Boundary.continue_sum (a.single nx) _ huv
  intro r _
  let y := x.fresh x.scope
  have ny : y.Normalized P := nx.rename h _
  have e (t u : ℚ) : L y.p (y.stripe t u) = L x.p (x.stripe t u) := a.stripe_rename ..
  have d : Disjoint x.scope y.scope := (x.disjoint _).symm
  have sub : x.scope ⊆ A.scope (A.join x.p y.p) := by
    rw [A.scope_join d]
    exact Finset.subset_union_left
  have sub' : y.scope ⊆ A.scope (A.join x.p y.p) := by
    rw [A.scope_join d]
    exact Finset.subset_union_right
  rw [pairing_def, ← x.arr_fresh, Pair.rawPair_arr] at px
  refine ⟨_, a.double (h.quad pos nx ny d) px
    (GoodRowIn.mono x.goodA sub) (GoodRowIn.mono y.goodA sub')
    (GoodRowIn.mono x.goodB sub) (GoodRowIn.mono y.goodB sub') ?_ r⟩
  intro α β γ δ
  exact (a.split d (x.stripe_good α β) (y.stripe_good γ δ)).trans
    (congrArg (_ * ·) (e γ δ))

theorem through_test {s : A.Anchor P} (pos : A.Positive P)
    {p : A.Piece} {t : Test} (h : s.Realizes p t)
    {u v : ℚ} (huv : 0 < u+v) : L p (t.diag u v) = (u:ℝ) + v :=
  a.through s.law pos h.norm ((s.norm_one _).mp (by rw [h.val]; simp)) huv

end Actual
end OAI.NumberTheory.BSD.C06.Scene

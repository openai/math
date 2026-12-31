module

public import OAI.NumberTheory.Langlands.AG.HeightBasic
public import OAI.NumberTheory.Langlands.AG.NormalDefs
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import OAI.NumberTheory.Langlands.AG.Rows

/-!
# Existence of rows on a normal charted space

Detection of effectiveness by the vertical components. Also, at the
generic point of each such component a vertical divisor agrees with a
rational multiple of the parameter divisor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X : Space k} {G : GD X} {t : Parameter G}

def Parameter.RootPoint (t : Parameter G) (x : X.Pt) : Prop :=
  Minimal (· ∈ t.sec.zeroSet) x

def Parameter.Rows.Exact (R : t.Rows) : Prop :=
  ∀ x, t.RootPoint x ↔ ∃ i, (R.row i).center = x

/-- Restrict to a subset, forgetting equivariance. -/
def VDiv.onSet (s : Set X.Pt) :
    VDiv t →+ VDiv (t.over (X.onSet s).ι) :=
  pull (GD.fromDiscrete _ _) (t.over_away _)

variable (k) in
class RowsAPI : Prop where
  rows_exact {X : Space k} {G : GD X} (t : Parameter G)
    (hx : Charted X) (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ) :
    ∃ R : t.Rows, R.Exact
  ratio {X : Space k} {G : GD X} {t : Parameter G} {x}
    (hr : t.RootPoint x) (hx : Charted X) (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ)
    (d : VDiv t) :
    ∃ (n : ℕ) (m : ℤ) (s : Set X.Pt), 0 < n ∧ IsOpen s ∧ x ∈ s ∧
      VDiv.onSet s (n • d - m • VDiv.scalar t) = 0

lemma Parameter.Touch.val_zero (a : t.Touch) {s : Set X.Pt} (hs : IsOpen s)
    (ha : a.center ∈ s) {d : VDiv t} (hd : VDiv.onSet s d = 0) :
    a.val d = 0 := by
  have hm : (X.onSet s).mem a.x := fun p =>
    ((IsLocalRing.specializes_closedPoint p).map (continuous_point a.x)).mem_open hs ha
  have : VDiv.eval (t := t.over (X.onSet s).ι) a.A ⟨a.x, hm⟩ a.hx (VDiv.onSet s d) = 0 := by rw [hd, map_zero]
  erw [VDiv.onSet, VDiv.eval_pull] at this
  exact this

lemma Parameter.Touch.val_ratio (a : t.Touch) {s : Set X.Pt} (hs : IsOpen s)
    (ha : a.center ∈ s) {n : ℕ} {m : ℤ} {d : VDiv t}
    (hd : VDiv.onSet s (n • d - m • VDiv.scalar t) = 0) :
    (n : ℝ) * a.val d = (m : ℝ) := by
  have h := a.val_zero hs ha hd
  rw [map_sub, sub_eq_zero, map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul,
    show a.val (VDiv.scalar t) = 1 from (VDiv.eval_scalar ..).trans a.norm, mul_one] at h
  exact h

alias Parameter.rows_exact := RowsAPI.rows_exact
alias Parameter.RootPoint.ratio := RowsAPI.ratio

namespace Parameter

variable [RowsAPI k] {x : X.Pt}

lemma rows (t : Parameter G) (hx : Charted X) (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ) :
    Nonempty t.Rows := by
  obtain ⟨R, -⟩ := t.rows_exact hx hn hd
  exact ⟨R⟩

lemma RootPoint.touch (hr : t.RootPoint x)
    (hx : Charted X) (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ) :
    ∃ a : t.Touch, a.center = x := by
  obtain ⟨R, hR⟩ := t.rows_exact hx hn hd
  obtain ⟨i, hi⟩ := (hR x).mp hr
  exact ⟨_, hi⟩

lemma RootPoint.eval_unique (hr : t.RootPoint x)
    (hx : Charted X) (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ)
    {a b : t.Touch} (ha : a.center = x) (hb : b.center = x) :
    a.eval = b.eval := by
  apply RealCoeff.ext
  intro d
  obtain ⟨n, m, s, hpos, hs, hm, hd⟩ := hr.ratio hx hn hd d
  rw [Touch.eval_of, Touch.eval_of]
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 from by positivity)
  rw [a.val_ratio hs (ha.symm ▸ hm) hd, b.val_ratio hs (hb.symm ▸ hm) hd]

end Parameter

end OAI.NumberTheory.Langlands.AG

module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Labels
public import OAI.NumberTheory.BSD.RADCOM.C04.Index
public import OAI.NumberTheory.BSD.RADCOM.HMat.Span

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

/-- A row on which we want single-column profiles (both signs). -/
structure Probe (s : Finset ℕ) (v : QRow ℕ) : Prop extends v.Primitive where
  cols : v.Cols s

open QMat in
lemma probe_unitRow {s : Finset ℕ} {i} (h : i ∈ s) : Probe s (unitRow i) :=
  ⟨(normed_unitRow _).toPrimitive, cols_unitRow h⟩

open QMat in
lemma probe_pair {s : Finset ℕ} {i j} (hi : i ∈ s) (hj : j ∈ s) (h : i ≠ j)
    {n : ℤ} (hn : n = 1 ∨ n = -1) :
    Probe s (unitRow i + n • unitRow j) := by
  rcases hn with rfl|rfl
  · rw [one_smul]
    exact ⟨(normed_unitRow_add h).toPrimitive, (cols_unitRow hi).add (cols_unitRow hj)⟩
  · rw [neg_smul, one_smul, ← sub_eq_add_neg]
    refine ⟨?_, (cols_unitRow hi).sub (cols_unitRow hj)⟩
    rcases h.lt_or_gt with h | h
    · exact (normed_unitRow_sub h).toPrimitive
    · rw [← neg_sub]
      exact (normed_unitRow_sub h).toPrimitive.neg

/-- Positive integer triple. -/
structure Triple where
  g : ℕ
  R : ℕ
  W : ℕ
  gpos : 0 < g
  Rpos : 0 < R
  Wpos : 0 < W

namespace Triple
variable (p : Triple)

/-- Axes in use. -/
def axes := Finset.range p.g

/-- Normalization from intrinsic rank units to measured units (mass 1). -/
def scale : ℝ := (p.W * (p.R : ℝ)^p.g)⁻¹

lemma scale_pos : 0 < p.scale := by
  have := p.Wpos
  have := p.Rpos
  unfold scale
  positivity

/-- Matrix width at index. -/
def A (x : TI) : HMat ℕ := (p.R : ℝ) • HMat.diagId p.axes - WI.wt x.1

/-- Scalar width at index. -/
def w (x : TI) : ℝ := p.W - DI.wt x.2

/-- Span. -/
def span (x : TI) (v : QRow ℕ) : ℝ := (p.A x).span p.axes v

/-- Density at index. -/
def ρ (x : TI) : ℝ := p.scale * ((p.A x).restr p.axes).detP

/-- Tape index. -/
abbrev Index (E : Curve) := TI.Legal E.PGood p.axes

/-- Legal index with positive widths. -/
structure Live (E : Curve) (x : TI) : Prop where
  index : p.Index E x
  pd : (p.A x).PosDefOn p.axes
  pos : 0 < p.w x

lemma A_add (x y : TI) : p.A (x+y) = p.A x - WI.wt y.1 := by
  simp [A, sub_add_eq_sub_sub]

lemma w_add (x y : TI) : p.w (x+y) = p.w x - DI.wt y.2 := by
  simp [w, sub_add_eq_sub_sub]

end Triple
end OAI.NumberTheory.BSD.RADCOM.C04.FA

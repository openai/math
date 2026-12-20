module

public import OAI.NumberTheory.BSD.AG.Widths.Unimodular
public import OAI.NumberTheory.BSD.Dyad
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.Widths.Scale

public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.Horiz

/-- Integral nonzero row on the scope. Fixed color (`E` or `M`). -/
structure WallRow (J : Scope) (c : Color) (v : MarkRow) : Prop where
  row : AGRow false c v
  support : v.support ⊆ J
  ne : v ≠ 0

namespace WallRow

variable {I J : Scope} {c : Color} {i : Axis} {v w : MarkRow}

lemma axis (hi : i ∈ J) : WallRow J i.color i.row :=
  ⟨i.agRow, Axis.support_row_subset hi, fun e => by simpa [e] using i.support_row⟩

lemma axis' (hi : i ∈ J) (hc : i.color = c) : WallRow J c i.row :=
  hc ▸ .axis hi

lemma axis_uniform (hi : i ∈ J) (u : Uniform J c) : WallRow J c i.row :=
  axis' hi (u.1 hi)

lemma mono (h : WallRow I c v) (hs : I ⊆ J) : WallRow J c v :=
  ⟨h.row, h.support.trans hs, h.ne⟩

lemma neg (h : WallRow J c v) : WallRow J c (-v) :=
  ⟨h.row.neg, by simpa using h.support, neg_ne_zero.mpr h.ne⟩

lemma add (h : WallRow J c v) (g : WallRow J c w) (e : v+w ≠ 0) :
    WallRow J c (v+w) :=
  ⟨h.row.add g.row, Finsupp.support_add.trans (Finset.union_subset h.support g.support), e⟩

lemma sub (h : WallRow J c v) (g : WallRow J c w) (e : v ≠ w) :
    WallRow J c (v-w) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg (by rwa [← sub_eq_add_neg, sub_ne_zero])

lemma zsmul (h : WallRow J c v) {n : ℤ} (hn : n ≠ 0) :
    WallRow J c (n • v) :=
  ⟨h.row.zsmul n, Finsupp.support_smul.trans h.support, smul_ne_zero hn h.ne⟩

lemma vecMul {A : Width} (h : WallRow I c v) (ha : IntegralUnimod I J A) :
    WallRow J c (A.vecMul v) :=
  ⟨h.row.vecMul ha.sub, ha.cols.support_vecMul _, ha.vecMul_ne_zero h.support h.ne⟩

lemma good (h : WallRow J c v) (d : AllDiv J) : GoodRowIn J c v :=
  ⟨d.goodRow h.row.toRatRow h.support, h.support⟩

lemma width (h : WallRow J c v) (d : AllDiv J) :
    GoodWidthIn J (FMat.outer v) :=
  (h.good d).outer

lemma smul (h : WallRow J c v) (d : AllDiv J) (r : ℚ) :
    GoodWidthIn J (r • FMat.outer v) :=
  (h.width d).qsmul d r

end WallRow
end OAI.NumberTheory.BSD.Horiz

lemma OAI.NumberTheory.BSD.Dyad.isOfFinAddOrder (P : OAI.NumberTheory.BSD.Dyad) : IsOfFinAddOrder P.val := by
  obtain ⟨n, hn⟩ := P.exists_mem_grid
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2^n, pow_pos (by decide) _, hn⟩

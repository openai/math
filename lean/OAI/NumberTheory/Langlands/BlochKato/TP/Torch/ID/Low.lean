module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Kite
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Estimates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.WeightSum

/-!
# Making defect witnesses for arch-place comparison

The data are made for each testing position separately. When the
lenses at two positions are paired, common tests give a Kite.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Arith _root_.NumberField Filter
open scoped Ac

variable {B : Base} {A : B.R.Bundle}

private lemma low (l : Lens A) (Y : A.Cut) (v : B.R.Place) {d ε : ℝ}
    (hy : A.Clear Y) (full : gap Y l.K = l.S.rank) (hd : 0 ≤ d) (pos : 0 < l.S.rank)
    (cheap : l.S.deg ≤ (v.weight*d + ε/2)*l.S.rank)
    (small : rk (l.beam v d Y) ≤ ε/4*l.S.rank) :
    LowKite A l.K Y v d ε := by
  refine ⟨l.rational,?_,pos,?_⟩
  · rw [gap_eq,l.rank_S,sup_comm] at full
    exact eq_of_le_of_rk_ge le_top (by rw [Sb.rk_top]; exact (sub_left_inj.mp full).ge)
  let X := (A.sat l.K ⊔ A.sat Y).quot
  let q : Mor l.S.obj X := Sb.quotOfLE le_sup_left
  have ep : q.Epic := Sb.quotOfLE_epic _
  have ex : ExactA (l.hit Y) q := by
    rw [ExactA.iff_range,l.range_hit]
    apply (A.sat l.K).proj_epic.pull_injective
    rw [Mor.pull_push,Sb.ker_proj,←Mor.ker_seq,Sb.proj_quotOfLE,Sb.ker_proj,sup_comm]
  have gx := B.R.deg_exact ⟨Sb.incl_monic _,Mor.exact_ker _,ep⟩
  rw [←ex.range] at gx
  have nn := ((Generated.mk (l.neutral_tail hy)).range (l.hit Y)).nonneg
  obtain ⟨ex',ep'⟩ := v.reduce_rightExact (-d) 0 ex ep
  have gy := B.R.deg_exact ⟨Sb.incl_monic _,Mor.exact_ker _,ep'⟩
  rw [←ex'.range,v.deg_reduce, show width (-d) 0 = d by simp [width,hd],
    ← l.S.rank_eq_rk] at gy
  rw [rk_sb] at small
  change B.R.deg ((v.reduce (-d) 0).map (l.hit Y)).range.obj ≤ _ at small
  change B.R.deg l.S.obj ≤ _ at cheap
  change B.R.deg X + v.weight*d*l.S.rank - 2*B.R.deg (v.reduce (-d) 0 X) ≤ ε*l.S.rank
  linarith

public lemma Tests.kite [B.Regular]
    {w r : ℝ} {χ : Pin → A.Cut} {anchor : A.Cut → ℝ → Prop}
    {f : Filter (Lens A)} {F : GField} {σ : F.G}
    (t : Tests w χ anchor r f) (cold : Cold χ r f F σ)
    (est : Estimates B)
    (v : InfinitePlace F) {d δ ε : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (he : 0 < ε)
    (cap : Place.weight (.infinite v)*d + δ < w)
    (pay : r*w < Place.weight (.infinite v)*(r*d) + ε/2) :
    ∀ᶠ l in f, LowKite A l.K (χ (markHot v d δ)) (B.place F (σ • Place.infinite v)) (r*d) ε := by
  have nn := mark_nn (v := v) hd.le hδ.le
  have lt : Pin.width (markHot v d δ) < w := by simpa [markHot,Pin.width_stud,mul_comm] using cap
  filter_upwards [t.gap nn lt,t.positive,t.cheap _ pay,
    est t cold v d δ hd hδ cap (ε/4) (by positivity)] with l a b c h
  refine low l _ _ (t.wick.clean _ nn) a (mul_pos t.r_pos hd).le b ?_ h
  rwa [Base.Regular.weight, Place.weight_smul]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

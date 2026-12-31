module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Join criterion for reduction isomorphisms

Used for ordinary coprimality and divisor splitting.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac


variable {R : Arith} (v : R.Place)

private lemma iso_deg {X Y : R.C} [IsTorsion X]
    {f : Mor X Y} (hf : f.Epic) (he : R.deg X = R.deg Y) : f.IsIso := by
  have h := R.deg_exact ⟨f.ker.incl_monic, f.exact_ker, hf⟩
  rw [he] at h
  exact (Mor.monic_iff_ker.mpr (R.eq_bot_of_deg_eq_zero (by simpa using h.symm))).isIso hf

lemma reduce_iso_of_lub {a b : ℝ} (A B : R.Bundle) (e : IsoA A.gen B.gen)
    {f : Mor A.obj B.obj} (he : A.map B f = e.hom)
    (hl : a ≤ b → IsLUB {(A.shift v b).form.reframe e, (B.shift v a).form}
        (B.shift v b).form) :
    ((v.reduce a b).map f).IsIso := by
  apply iso_deg
  swap
  · rw [deg_reduce,deg_reduce,← Bundle.rank_eq_rk,← Bundle.rank_eq_rk]
    exact congrArg (_ * ·) (R.rank_iso e)
  rcases le_total a b with h|h
  swap
  · apply Mor.epic_iff_range.mpr
    rw [← Mor.range_aid _]
    rw [(v.reduce_isZero h _).eq_to ((v.reduce _ _).map f),(v.reduce_isZero h _).eq_to (aid _),
      Mor.range_zero,Mor.range_zero]
  obtain ⟨l,ls⟩ := (B.shift v b).shadow_reframe (A.shift v b) e _
    ((v.map_shift_map b A B f).trans he)
  have t := (B.shift v b).shadow_reframe (B.shift v a) (.refl _) _ (v.map_trans h B)
  rw [Form.reframe_refl] at t
  have sh := (B.shift v b).shadow_lub l t.1 (hl h)
  rw [Bundle.shadow_self,ls,t.2] at sh
  have eqn : (v.proj a b B.obj).push ⊤ =
      (v.proj a b B.obj).push (((v.shift b).map f).range ⊔ (v.trans a b B.obj).range) :=
    congrArg (v.proj a b B.obj).push sh
  rw [Mor.push_top,(v.proj_epic a b B.obj).range,Mor.push_sup,← Mor.range_seq,
    ← Mor.range_seq,v.trans_proj,Mor.range_zero,sup_bot_eq,v.proj_nat,Mor.range_seq,
    (v.proj_epic a b A.obj).range,Mor.push_top] at eqn
  exact Mor.epic_iff_range.mpr eqn.symm

private lemma shift_line (a : ℝ) (w : R.Place) (b : ℝ) :
    ((v.lineBundle a).shift w b).form = (v.twist a + w.twist b).form := by
  change ((v.lineBundle a).twist (w.twist b)).form = _
  rw [Bundle.form_twist,v.form_lineBundle,Twist.form_add]
  rw [add_comm]
  rfl

lemma coprime_of_lub (w : R.Place)
    (hl : ∀ a b c d, a ≤ b → c ≤ d →
      IsLUB {(v.twist a + w.twist d).form,(v.twist b + w.twist c).form}
        (v.twist b + w.twist d).form) :
    v.Coprime w := by
  intro a b c d
  change IsZeroA (w.reduce c d (v.window a b))
  rcases le_total b a with h|h
  · exact (w.reduce c d).map_isZero (v.window_isZero h)
  have e := (w.reduce_iso_of_lub (a := c) (b := d)
    (v.lineBundle a) (v.lineBundle b) (.refl _) (v.map_step h)
    (fun k ↦ by erw [Form.reframe_refl,shift_line,shift_line,shift_line]; exact hl a b c d h k))
  obtain ⟨hk,he⟩ := w.reduce_rightExact c d (v.windowProj_short h).exact (v.windowProj_epic a b)
  rw [IsZeroA.iff_elements]
  intro x
  obtain ⟨y,rfl⟩ := he x
  rw [hk.epic_iff.mp e.epic]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

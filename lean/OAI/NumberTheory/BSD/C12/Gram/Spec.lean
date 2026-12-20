module

public import OAI.NumberTheory.BSD.C12.Gram.Defs
public import OAI.NumberTheory.BSD.C06.Poly.Degree
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
import OAI.NumberTheory.BSD.C06.Poly.Calc
public import OAI.NumberTheory.BSD.C06.Poly.Grid
import Mathlib.Algebra.QuadraticDiscriminant
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.AG.Widths.ProjectPull
import OAI.NumberTheory.BSD.AG.Widths.Cross

public section

namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open scoped ComplexOrder

class ScoreAPI : Prop where
  rankEuler {E : Geo} {s : Scope} {A : AC} {F : BLex (widthChart E s) A}
    (h : F.Exact) (W : Width) :
    F.rankEuler W = F.base.rank
  degreeEuler {E : Geo} {s : Scope} {A : AC} {F : BLex (widthChart E s) A}
    (h : F.Exact) (W : Width) :
    F.degreeEuler W = F.base.mass + F.base.rank * F.score W
  score_nonneg {E : Geo} {s : Scope} {A : AC} {F : BLex (widthChart E s) A}
    (h : F.Exact) {W : Width} (hw : 0 ≤ W) :
    0 ≤ F.score W
  rank_eval {E : Geo} {s : Scope} {A : AC} {F : BLex (widthChart E s) A}
    (h : F.Exact) (W : Width) :
    (F.eval W).rank = F.base.rank
  mass_eval {E : Geo} {s : Scope} {A : AC} {F : BLex (widthChart E s) A}
    (h : F.Exact) {W : Width} (hw : GoodWidthIn s W) :
    (F.eval W).mass = F.base.mass + F.base.rank * F.score W

variable {E : Geo} {s : Scope} {A : AC} {F : BLex (widthChart E s) A}
section
variable [ScoreAPI]

namespace Exact

export ScoreAPI (rankEuler degreeEuler score_nonneg rank_eval mass_eval)

variable (h : F.Exact)
include h

theorem rankEuler_grad (W) : F.rankEuler.grad W = 0 := by
  apply LinearMap.ext
  intro U
  apply (F.rankEuler.hasDerivAt_zero W U).unique
  simp_rw [h.rankEuler]
  exact hasDerivAt_const ..

theorem degreeEuler_grad (W) :
    F.degreeEuler.grad W = F.base.rank • F.score := by
  apply LinearMap.ext
  intro U
  apply (F.degreeEuler.hasDerivAt_zero W U).unique
  simp_rw [h.degreeEuler, _root_.map_add, map_smul, smul_eq_mul]
  have d := (hasDerivAt_id' (0 : ℝ)).mul_const (F.score U)
  rw [one_mul] at d
  exact ((d.const_add _).const_mul _).const_add _

theorem score_mono : Monotone F.score := by
  intro U V huv
  rw [← sub_nonneg, ← _root_.map_sub]
  exact h.score_nonneg (sub_nonneg.mpr huv)

theorem pair_nonneg (x) : 0 ≤ F.pair x x := by
  rw [pair_self]
  exact h.score_nonneg (FMat.outer_nonneg x)

theorem pair_sq_le (x y) :
    (F.pair x y)^2 ≤ F.pair x x * F.pair y y := by
  have d : discrim (F.pair x x) (2 * F.pair x y) (F.pair y y) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have m := h.pair_nonneg (t • x + y)
    simp only [_root_.map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at m
    rw [pair_comm _ y x] at m
    exact m.trans (le_of_eq (by ring))
  unfold discrim at d
  linarith only [d]

theorem pair_zero_iff (x) : F.pair x = 0 ↔ F.pair x x = 0 := by
  refine ⟨fun e => by rw [e]; rfl, fun e => LinearMap.ext fun y => ?_⟩
  have m := h.pair_sq_le x y
  rw [e, zero_mul] at m
  exact sq_eq_zero_iff.mp (m.antisymm (sq_nonneg _))

theorem pair_eq_iff (x y) : F.pair x = F.pair y ↔ F.pair (x-y) (x-y) = 0 := by
  rw [← h.pair_zero_iff, _root_.map_sub, sub_eq_zero]

end Exact

namespace IsLine

variable [A.Tensor] {κ : A.KLin Kalg} (h : F.IsLine κ)
include h

theorem rankEuler (W) : F.rankEuler W = 1 := by
  rw [h.exact.rankEuler, h.rank]

theorem degreeEuler (W) : F.degreeEuler W = F.score W := by
  rw [h.exact.degreeEuler, h.rank, h.mass, zero_add, one_mul]

theorem degreeEuler_grad (W) : F.degreeEuler.grad W = F.score := by
  rw [h.exact.degreeEuler_grad, h.rank, one_smul]

theorem rank_eval (W) : (F.eval W).rank = 1 :=
  (h.exact.rank_eval W).trans h.rank

theorem mass_eval {W} (hw : GoodWidthIn s W) :
    (F.eval W).mass = F.score W := by
  rw [h.exact.mass_eval hw, h.rank, h.mass, zero_add, one_mul]

theorem slope_eval {W} (hw : GoodWidthIn s W)
    (p : ∃ t, (F.eval W).Semistable t) :
    (F.eval W).Semistable (F.score W) := by
  obtain ⟨t,p⟩ := p
  rw [← h.mass_eval hw, p.1, h.rank_eval, mul_one]
  exact p

end IsLine

end

/-! ### Comparison on blocks -/

theorem dir_good (d : EP.Dir s) : GoodWidthIn s d.step := by
  unfold EP.Dir.step
  cases h : d.divided with
  | false =>
    obtain ⟨i, hi, _, e⟩ := d.ord h
    rw [e]
    exact ⟨i.goodWidth_two_smul, (FMat.In.sq hi).smul _⟩
  | true =>
    obtain ⟨_, g⟩ := d.div h
    exact g.outer.nsmul _

theorem linear_ext_real {f g : Width →ₗ[ℝ] ℝ}
    (h : ∀ U, GoodWidthIn s U → f U = g U) {W} (hw : RealWidthIn s W) :
    f W = g W := by
  obtain ⟨ι, _, d, hd⟩ := EP.exists_grid s
  rw [← hd hw, _root_.map_sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, h _ (dir_good _)]

variable {E' : Geo} {t : Scope} {B : AC} {G : BLex (widthChart E' t) B}

/-- Agreement of scores on an axis block. Scopes need not be equal. -/
structure Agree (F : BLex (widthChart E s) A) (G : BLex (widthChart E' t) B) (u : Scope) : Prop where
  score : ∀ {W : Width}, W.In u → F.score W = G.score W

variable {u v : Scope}

namespace Agree

theorem of_good (h : ∀ W, GoodWidthIn u W → F.score W = G.score W) :
    F.Agree G u where
  score {W} hw := by
    rw [← score_project, ← G.score_project W]
    exact linear_ext_real h ⟨realWidth_projectWidth _, hw.projectWidth⟩

theorem of_eq (h : F.score = G.score) : F.Agree G u := ⟨fun _ => by rw [h]⟩

theorem of_iso {G : BLex (widthChart E s) A} (e : F.Iso G) : F.Agree G u :=
  of_eq e.score

theorem symm (h : F.Agree G u) : G.Agree F u := ⟨fun hw => (h.score hw).symm⟩

theorem trans {E'' : Geo} {C : AC} {H : BLex (widthChart E'' v) C}
    (h : F.Agree G u) (k : G.Agree H u) : F.Agree H u :=
  ⟨fun hw => (h.score hw).trans (k.score hw)⟩

theorem mono (h : F.Agree G u) (e : v ⊆ u) : F.Agree G v :=
  ⟨fun hw => h.score (hw.mono e)⟩

theorem pair (h : F.Agree G u) {x y : MarkRow} (hx : x.support ⊆ u) (hy : y.support ⊆ u) :
    F.pair x y = G.pair x y := by
  rw [pair_apply, pair_apply, h.score (FMat.In.crossW hx hy)]

theorem row (h : F.Agree G u) {i j} (hi : i ∈ u) (hj : j ∈ u) :
    F.pair i.row j.row = G.pair i.row j.row :=
  h.pair (Axis.support_row_subset hi) (Axis.support_row_subset hj)

theorem score_eq {G : BLex (widthChart E' s) B} (h : F.Agree G s) :
    F.score = G.score :=
  LinearMap.ext fun W =>
    (F.score_restrict W).symm.trans ((h.score .restrict).trans (G.score_restrict W))

theorem pair_eq {G : BLex (widthChart E' s) B} (h : F.Agree G s) :
    F.pair = G.pair :=
  LinearMap.ext fun x => LinearMap.ext fun y => by rw [pair_apply, pair_apply, h.score_eq]

end Agree

/-! ### Normalization and tensor invariance -/

namespace Exact

variable [ScoreAPI] (h : F.Exact)
include h

theorem mass_rawEval {W : Width} (hw : GoodWidthIn s W) :
    (F.rawEval W).mass = F.base.mass + F.base.rank * F.score W :=
  (F.evalIso hw).mass_eq.symm.trans (h.mass_eval hw)

theorem mass_eval_round (W : Width) :
    (F.eval W).mass = F.base.mass + F.base.rank * F.score (roundWidth s W) :=
  (F.evalIsoOfEq rfl).mass_eq.trans (h.mass_rawEval (good_roundWidth ..))

theorem mass_sub {W : Width} (hw : GoodWidthIn s W) :
    (F.eval W).mass - F.base.mass = F.base.rank * F.score W :=
  sub_eq_iff_eq_add'.mpr (h.mass_eval hw)

theorem score_eq {W : Width} (hw : GoodWidthIn s W) :
    F.score W = ((F.eval W).mass - F.base.mass) / F.base.rank := by
  by_cases h0 : F.base.rank = 0
  · rw [F.score_zero_of_rank_zero h0, h0, div_zero]
    rfl
  rw [h.mass_sub hw, mul_div_cancel_left₀ _ h0]

theorem score_compare {U V : Width} (k : G.Exact)
    (hu : GoodWidthIn s U) (hv : GoodWidthIn t V)
    (hr : F.base.rank = G.base.rank)
    (hm : (F.eval U).mass - F.base.mass = (G.eval V).mass - G.base.mass) :
    F.score U = G.score V := by
  rw [h.score_eq hu, k.score_eq hv, hm, hr]

variable {G : BLex (widthChart E' t) A}

theorem score_congr_iso {U V : Width} (k : G.Exact)
    (hu : GoodWidthIn s U) (hv : GoodWidthIn t V)
    (e : F.base ≅ᵦ G.base) (d : F.eval U ≅ᵦ G.eval V) :
    F.score U = G.score V :=
  h.score_compare k hu hv e.rank_eq (congrArg₂ (· - ·) d.mass_eq e.mass_eq)

theorem agree (k : G.Exact)
    (hs : u ⊆ s) (ht : u ⊆ t)
    (d : ∀ W, GoodWidthIn u W → F.eval W ≅ᵦ G.eval W) :
    F.Agree G u := by
  have r := (d 0 .zero).rank_eq
  have m := (d 0 .zero).mass_eq
  rw [h.rank_eval, k.rank_eval] at r
  rw [h.mass_eval .zero, k.mass_eval .zero] at m
  simp only [_root_.map_zero, mul_zero, add_zero] at m
  exact .of_good fun W hw =>
    h.score_compare k (hw.mono hs) (hw.mono ht) r (congrArg₂ (· - ·) (d W hw).mass_eq m)

variable [A.Tensor] {X : A.Bundle}

theorem score_tensLeft (hx : 0 < X.rank) :
    (F.tensLeft X).score = F.score := by
  apply Agree.score_eq
  apply Agree.of_good
  intro W hw
  rw [(h.tensLeft X).score_eq hw, h.score_eq hw]
  change ((X ⊗ᵦ F.eval W).mass - (X ⊗ᵦ F.base).mass) / (X ⊗ᵦ F.base).rank = _
  rw [AC.Bundle.rank_tens, AC.Bundle.mass_tens, AC.Bundle.mass_tens,
    h.rank_eval, add_sub_add_left_eq_sub, ← mul_sub,
    mul_div_mul_left _ _ hx.ne']

theorem score_tensRight (hx : 0 < X.rank) :
    (F.tensRight X).score = F.score :=
  (F.tensBraid X).score.symm.trans (h.score_tensLeft hx)

theorem score_tw (L : A.Form A.G.unit) :
    (F.tw L).score = F.score :=
  (F.twIso L).score.symm.trans
    (h.score_tensLeft (show 0 < A.unit.rank by rw [AC.Bundle.rank_unit]; exact zero_lt_one))

end Exact

end OAI.NumberTheory.BSD.BLex

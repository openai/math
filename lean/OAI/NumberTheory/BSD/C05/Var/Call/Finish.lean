module

import OAI.NumberTheory.BSD.C05.Flags.Grading
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Stairs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OAI.NumberTheory.BSD.C05.Var.Call.Gain
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.Prob.Degree.Deriv
public import OAI.NumberTheory.BSD.C05.Var.Call.Euler
public import OAI.NumberTheory.BSD.C05.Var.Call.Draft
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Static

/-!
# Closure and chain criteria from the two-endpoint inequality
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open Filter hiding map_inf map_sup map_bot
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Paints

variable {P : Paint}

open Tick

namespace Canvas

variable {C : Canvas P} (hd : C.Drop) (ht : C.Tilt)

def single {X} (hx : P.PD X) (U : C.Cut) : Game.{0} C where
  drop := hd
  tilt := ht
  D := X
  pd := hx
  J := Unit
  pt := fun _ => C.cut U
  a := fun _ => 1
  nn := fun _ => zero_le_one
  m := fun _ => C.d U
  recover := fun _ _ => U
  lim_pt := fun _ => tendsto_const_nhds
  lim_d := fun _ => tendsto_const_nhds

lemma single_scalar {X} (hx : P.PD X) (U : C.Cut) (Y) :
    (single hd ht hx U).scalar Y = (C.draft.view Y).feeOne (C.cut U) := rfl

lemma single_base {X} (hx : P.PD X) (U : C.Cut) (Y) :
    (single hd ht hx U).base Y = C.euler X Y + Y ⬝ₘ C.d U := by
  rw [Game.base]
  change C.euler X Y + ∑ _j : Unit, 1 * (Y ⬝ₘ C.d U) = _
  simp

include hd ht in
public lemma draft_good (hk : ∀ i, P.k i = 1) : C.draft.Good C.euler where
  finite hx := by
    simpa [single_scalar] using (single hd ht P.pd_one ⊥).finite hx
  gain hx i y U := by
    have h := (single hd ht hx U).simple_gain (hk i) y
    rw [single_base, ← add_assoc] at h
    exact h

end Canvas

/-! ### Exposures via a closure -/

namespace Game

variable {C : Canvas P} (G : Game C) {M : MatrixDegree P C.L}
  (h : C.draft.IsClose M) {X : P.Swatch}

def closedGame (M : MatrixDegree P C.L) (X) :=
  (M.view X).fee G.pt G.a

lemma closed_d {w} (hw : M.reg w) (hX : 0 ≤ X) :
    (G.closedGame M X).d w = X ⬝ₘ M.d w + Degree.receipt G.pt G.a w := by
  rw [closedGame, Degree.d_fee_eq _ _ _ hw, M.d_view hX]

include h

lemma closed_call (hX : 0 ≤ X) :
    (G.closedGame M X).call = (G.scalar X).call := (h.call_fee hX _ _).symm

lemma closed_put (hX : 0 ≤ X) :
    (G.closedGame M X).put = (G.scalar X).put := by
  funext t
  rw [Degree.put_eq, Degree.put_eq, G.closed_call h hX,
    G.scalar_top hX, G.closed_d M.reg_top hX, ← h.top, Canvas.draft_d]

lemma closed_energy (hX : 0 ≤ X) :
    (G.closedGame M X).energy = (G.scalar X).energy :=
  (G.finite hX).energy_eq (G.closed_call h hX) (G.closed_put h hX)

lemma exposes {t w} (hd : DifferentiableAt ℝ (G.closedGame M G.D).call t)
    (hw : (G.closedGame M G.D).Opt t w) :
    G.Exposes t w (M.d w) where
  eqn := by
    rw [H, ← G.closed_call h G.pd.nonneg, ← hw.eq, G.closed_d hw.reg G.pd.nonneg,
      award, add_sub_assoc]
  greatest U m' hu hm :=
    (h.cap hw.reg hu).limit_le hm (Eventually.of_forall fun _ => le_rfl)
  near U hu := by
    rw [H, ← G.closed_call h G.pd.nonneg] at hu
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r,hr,hs⟩ := Degree.stable_call _ hd hε
    filter_upwards [hu.eventually_const_le (sub_lt_self _ hr)] with τ hτ
    have hm : M.reg (C.cut (U τ)) := h.reg _
    refine hs hm (hτ.trans ?_) hw.reg ((sub_le_self _ hr.le).trans hw.eq.ge)
    rw [raw, award, G.closed_d hm G.pd.nonneg, add_sub_assoc]
    exact add_le_add (P.dot_mono_right G.pd.nonneg (h.le _)) le_rfl

lemma exists_bot :
    ∃ t, DifferentiableAt ℝ (G.closedGame M G.D).call t ∧ (G.closedGame M G.D).Opt t ⊥ := by
  let A := G.closedGame M G.D
  obtain ⟨t,ht⟩ := exists_gt (G.width G.D)
  have e : A.call =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [eventually_ge_nhds ht] with s hs
    rw [show A.call = _ from G.closed_call h G.pd.nonneg]
    exact G.call_tail G.pd.nonneg hs
  refine ⟨t,(differentiableAt_const _).congr_of_eventuallyEq e,A.opt_iff.mpr ⟨A.reg_bot,?_⟩⟩
  rw [e.eq_of_nhds]
  simp

lemma exists_top :
    ∃ t, DifferentiableAt ℝ (G.closedGame M G.D).call t ∧ (G.closedGame M G.D).Opt t ⊤ := by
  let A := G.closedGame M G.D
  obtain ⟨t,ht⟩ := exists_lt (-(G.width G.D))
  have e : A.call =ᶠ[𝓝 t] (fun s => A.d ⊤ - s * total C.L) := by
    filter_upwards [eventually_le_nhds ht] with s hs
    have h₀ : A.put s = 0 := by
      rw [show A.put = _ from G.closed_put h G.pd.nonneg, ← neg_neg s]
      exact G.put_tail G.pd.nonneg (by linarith only [hs])
    rw [Degree.put_eq] at h₀
    linarith only [h₀]
  exact ⟨t,((differentiableAt_const _).sub
      (differentiableAt_id.mul_const _)).congr_of_eventuallyEq e,
    A.opt_iff.mpr ⟨A.reg_top,e.eq_of_nhds.symm⟩⟩

/-! ### The chain criterion -/

/-- A supervised grading gives a sweep with the grading mean squares. -/
lemma graded_line {g : Grading C.L} (hg : (G.closedGame M G.D).Supervised g) :
    ∃ F : G.Sweep, ∀ Y, F.square Y = M.squareMean g Y := by
  let A := G.closedGame M G.D
  have hstrike (w) : g.Vertex w → ∃ t, DifferentiableAt ℝ A.call t ∧ A.Opt t w := by
    rintro (rfl|⟨j,rfl⟩)
    · exact G.exists_bot h
    · by_cases e : g.hi j = ⊤
      · rw [e]
        exact G.exists_top h
      exact hg j e
  choose! t hd ho using hstrike
  let knot (w) (hw : g.Vertex w) : G.Knot :=
    ⟨t w,w,M.d w,G.exposes h (hd w hw) (ho w hw)⟩
  have ht (j) : t (g.hi j) ≤ t (g.lo j) := by
    by_contra! hlt
    have e := (Degree.OptBetween.le
      (ho _ (g.vertex_hi j)) (ho _ (g.vertex_lo j)) hlt).antisymm (g.le j)
    exact hlt.ne (congrArg t e.symm)
  refine ⟨⟨g.I, fun j => ⟨knot _ (g.vertex_hi j),knot _ (g.vertex_lo j),ht j,
    total (g.Cell j),len_nonneg _,M.cellMean g j,rfl,
    (M.total_smul_cellMean g j).symm⟩, t ⊤,t ⊥,fun f => g.tele (f ∘ t)⟩,fun _ => rfl⟩

lemma chain_gain {g : Grading C.L} (hg : (G.closedGame M G.D).Supervised g)
    {i : P.I} (hk : P.k i = 1) {x} (hx : P.probe i x ≤ G.D) (y) :
    (G.closedGame M G.D).energy + G.base (P.probe i y) + M.squareMean g (P.mix i x y) ≤
      (G.closedGame M (G.D + P.probe i y)).energy := by
  obtain ⟨F,hF⟩ := G.graded_line h hg
  rw [G.closed_energy h G.pd.nonneg,
    G.closed_energy h (add_nonneg G.pd.nonneg (P.probe_nonneg _ _)), ← hF]
  exact G.gain F hk hx y

end Game

namespace Canvas

variable {C : Canvas P} (hd : C.Drop) (ht : C.Tilt)
  (hk : ∀ i, P.k i = 1) {M : MatrixDegree P C.L}
  (h : C.draft.IsClose M)
include hd ht hk h

public lemma stairs : M.BasicStairs C.euler := by
  intro i x y X hX hx ι fi ord U a _ hU ha g _ _ hg
  choose p hp using fun j => h.recover (hU j)
  let G : Game C := {
    drop := hd
    tilt := ht
    D := X
    pd := hX
    J := ι
    pt := U
    a := a
    nn := fun j => (ha j).le
    m := fun j => M.d (U j)
    recover := fun n j => p j n
    lim_pt := fun j => (hp j).cut
    lim_d := fun j => (hp j).d
  }
  rw [M.stairBonus_zero, hk, one_mul, add_assoc _ (C.euler X (P.probe i y))]
  exact G.chain_gain h hg (hk i) hx y

public lemma closed_finite {X} (hx : 0 ≤ X) : (M.view X).Finite := by
  have hf := (draft_good hd ht hk).finite hx
  have he : (C.draft.view X).put = (M.view X).put := by
    funext t
    rw [Degree.put_eq, Degree.put_eq, h.call hx,
      C.draft.view_top hx, M.d_view hx, h.top]
  exact (Degree.finite_iff_of_call_eq (h.call hx) he).mp hf

end Canvas
end OAI.NumberTheory.BSD.C05.Variation

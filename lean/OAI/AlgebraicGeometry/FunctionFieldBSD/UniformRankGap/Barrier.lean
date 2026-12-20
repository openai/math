module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Shore
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BrauerRestriction.RankOne
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Pure
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutFiltration
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Negative
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sections
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassBound

/-!
# Charged section obstruction

For a pair of opposite classes with a generic line obstruction, uniformly
one class has no sections at any sufficiently thick level provided:

* bound on each class over D,
* surface bound on their product.

The rank-one threshold first gives this at a single thickening. Then the
layer tails have no sections.
-/

open _root_.AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open Scheme Scheme.TC

variable {k : Type} [Field k] {d q : ℕ} (B : Board k d q)

@[expose] public def NoSec (n : ℕ) (A : B.X.TC) : Prop :=
  ∀ m ≥ n, B.hD m A 0 = 0

@[expose] public def Barrier (b : ℤ) (n : ℕ) : Prop :=
  ∀ {g : B.X.Gerb}, ¬ g.GenericLine →
    ∀ {A C : B.X.TC}, A.Charge g → C.Charge g⁻¹ →
      B.Shore A b → B.Shore C b → (A * C).Bound B.F.H b →
      B.NoSec n A ∨ B.NoSec n C

private lemma tails (b : ℤ) :
    ∀ᶠ n in atTop, ∀ {A : B.X.TC}, B.Shore A b → B.hD n A 0 = 0 → B.NoSec n A := by
  obtain ⟨c,_,neg⟩ := B.pure_D.negative_bound (B.ι 1 ≫ B.π) (B.polarized_D 1).ample
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (b+c).toNat]
    with n hn hn' A ha hz m le
  have hm := lt_of_lt_of_le hn le
  obtain ⟨u,hu⟩ := ha.calm.isBC_thin hm hm
  obtain ⟨v,hv⟩ := ha.calm.isBC_thin hm le
  have := ((ha.calm hn).vb.fp.h_eq_zero_iff (B.ι n ≫ B.π) 0).mp hz
  apply ModSh.h_eq_zero
  refine Function.Injective.subsingleton (f := (v.H 0)) ?_
  refine ((ha.calm hm).vb.powFlat (B.reg_x_H.thick m) B.surface.x_regular).injective_tail_H
    (B.reg_x_H.pull _) (B.reg_x_H.thickIncl_one hm) hu le
    (B.reg_x_H.thickIncl_pow le) hv ?_
  intro k hk _
  rw [thickIncl_lineMap]
  exact neg ha.bound.bd (by omega) 0 (by decide)

private lemma input {n : ℕ} (hn : 0 < n) {b : ℤ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {E : B.X.TB ι}
    (h : B.Shore E.cls b) (nz : B.hD n E.cls 0 ≠ 0) :
    let V := E.pull (B.ι n)
    V.Neutral ∧
    (V.pull (B.X.thickIncl B.F.x hn)).sheaf.HasBound (B.HD 1) b ∧
    Nontrivial V.sheaf.Sections := by
  intro V
  have hv : V.Neutral := h.calm hn
  refine ⟨hv, (Bound.cls_iff.mp ?_).2, not_subsingleton_iff_nontrivial.mp ?_⟩
  · rw [cls_pull, show V.cls = B.tcD n E.cls from rfl, Panel.tcD_thin]
    exact h.bound
  · intro z
    exact nz ((h_cls (B.ι n ≫ B.π) hv 0).trans
      ((hv.vb.fp.h_zero_eq_zero_iff (B.ι n ≫ B.π)).mpr z))

public lemma barrier [Slab.RankOne] (b : ℤ) : ∀ᶠ n in atTop, B.Barrier b n := by
  have : IsIntegral (B.X.thick B.F.x 1) := B.integral_D
  obtain ⟨c,_,th⟩ := Slab.RankOne.exists_threshold B.π B.surface.ample B.reg_x_H
    B.surface.x_regular B.pure_X B.pure_D le_rfl le_rfl
  filter_upwards [tails B b, eventually_gt_atTop 0, eventually_ge_atTop (2*b+c).toNat]
    with n tail hn hn' g bad A C
  induction A using TC.induction with | _ E =>
  induction C using TC.induction with | _ F =>
  intro ge gf he hf bd
  by_cases ze : B.hD n E.cls 0 = 0
  · exact .inl (tail he ze)
  by_cases zf : B.hD n F.cls 0 = 0
  · exact .inr (tail hf zf)
  obtain ⟨en,be,ne⟩ := input B hn he ze
  obtain ⟨fn,bf,nf⟩ := input B hn hf zf
  exact (bad (th.detect (A := E) (B := F) (b := b) hn (by omega) ge gf en fn
    (E.pull_tensor F _) (Bound.cls_iff.mp bd).2 be bf ne nf)).elim

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board

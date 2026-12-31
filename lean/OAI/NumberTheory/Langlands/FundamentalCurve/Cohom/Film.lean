module

public import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.Langlands.FundamentalCurve.CohomBasic
public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity

/-!
# Input to the Čech construction: left-exact sections and two-place capacity bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H}

structure Film [TensorMeasured H] (i : TFun H R.C) (t : CohomTape H) where
  still {w : ℝ} (hw : 0 < w) {X : H} : Sb (i X) → Sb (t.T hw ⊗ₒ X)

  neutral (X) : NeutralObj (i X)
  rank (X) : R.rk (i X) = len H X
  exact : i.Exact
  dense : i.SubquotDense
  width {w} (hw : 0 < w) : len H (t.T hw) = w

  id (p) {u} (hu : 0 < u) : t.rad p hu hu = aid _
  trans (p) {u v w} (hu : 0 < u) (h : u ≤ v) (h' : v ≤ w) :
    t.rad p hu (hu.trans_le h) ≫ₐ t.rad p _ ((hu.trans_le h).trans_le h') =
      t.rad p hu ((hu.trans_le h).trans_le h')
  comm (p q) {u v w z} (hu : 0 < u) (h : u ≤ v) (h' : u ≤ w)
      (hz : 0 < z) (he : u+z=v+w) :
    t.rad p hu (hu.trans_le h) ≫ₐ t.rad q _ hz =
      t.rad q hu (hu.trans_le h') ≫ₐ t.rad p _ hz
  monic (p) {u v} (hu : 0 < u) (h : u ≤ v) : (t.rad p hu (hu.trans_le h)).Monic
  carry (p) {u v} (hu : 0 < u) (h : u ≤ v) {X} (S : Sb (i X)) :
    (t.rad p hu (hu.trans_le h) ▷ₐ X).push (still hu S) ≤ still (hu.trans_le h) S

  top {w} (hw : 0 < w) (X) : still hw (⊤ : Sb (i X)) = ⊤
  bot {w} (hw : 0 < w) (X) : still hw (⊥ : Sb (i X)) = ⊥
  inf {w} (hw : 0 < w) {X} (S T : Sb (i X)) :
    still hw (S ⊓ T) = still hw S ⊓ still hw T
  pull {w} (hw : 0 < w) {X Y} (f : Mor X Y) (T : Sb (i Y)) :
    still hw ((i.map f).pull T) = (t.T hw ◁ₐ f).pull (still hw T)
  tensor {w} (hw : 0 < w) {X} (S : Sb (i X)) (Y : H) :
    (tAssoc _ _ _).hom.push ((tRight Y).sub (still hw S)) ≤
      still hw ((i.mul X Y).hom.push ((tRight (i Y)).sub S))

  bound {w} (hw : 0 < w) {X} (S : Sb (i X)) :
    (len H).sb (still hw S) ≤ R.capacity w S.obj
  pair {p q} (hp : p ≠ q) {u v z}
      (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (h : u ≤ z) (h' : v ≤ z)
      {X} {S T : Sb (i X)} {Y : R.C} {g : Mor S.obj Y} (hg : S.incl.push g.ker = T) :
    (len H).sb ((still hu S).prod (still hv S) ⊓
      (bip.desc (t.rad p hu hz ▷ₐ X) (-(t.rad q hv hz ▷ₐ X))).pull (still hz T)) ≤
    R.capacity (u + v - z) Y + R.capacity u T.obj + R.capacity v T.obj

abbrev Wide := {w : ℝ // 0 < w}
def wide : Filter Wide := comap Subtype.val atTop
theorem tendsto_wide : Tendsto Subtype.val wide atTop := tendsto_comap

namespace Film

variable [TensorMeasured H] (k : Film i t)

/-- Continuous-width samples that attain the target asymptotic length. -/
structure Hit {X} (S : Sb (i X)) (a : ∀ w : Wide, Sb (t.T w.2 ⊗ₒ X)) : Prop where
  le (w) : a w ≤ k.still w.2 S
  tends : Tendsto (fun w => (len H).sb (a w) - R.chi w.1 S.obj) wide (𝓝 0)

class Ready : Prop where
  hit {X} (S : Sb (i X)) : k.Hit S (fun w => k.still w.2 S)

export Ready (hit)

end Film

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

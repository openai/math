module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Chart.Pass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Approach
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Hit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTail

/-!
# Chart with moving width
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} (k : Film i t)
    (d : Anchor)

structure Node where
  r : Page
  w : ℝ
  c : k.Chart d r w

variable {k d}

omit [Serre.Available.{0}] in
private theorem mask_mono {w} (x : Guard w) {X : H} :
    Monotone (k.mask x (X := X)) := by
  cases x with
  | yes hw => exact k.mono hw
  | no => exact fun _ _ _ => le_rfl

namespace Node
variable (A : k.Node d) {X : H}

abbrev span := A.r.span A.w
abbrev slot := A.r.slot A.w
abbrev val (S : Sb (i X)) (n) := k.mask (A.slot n) S

theorem high : Tendsto A.span atTop atTop := A.r.tends A.w

theorem pos : ∀ᶠ n in atTop, 0 < A.span n := A.r.pos A.w

theorem mono {S T : Sb (i X)} (h : S ≤ T) (n) : A.val S n ≤ A.val T n :=
  mask_mono (A.slot n) h

theorem err [k.Ready] (S : Sb (i X)) :
    Tendsto (fun n => (len H).sb (A.val S n) - R.chi (A.span n) S.obj) atTop (𝓝 0) := by
  refine ((k.hit S).tends.comp (A.r.wide A.w)).congr' ?_
  filter_upwards [A.pos] with n hn
  dsimp only [Function.comp_apply,val]
  rw [Subsingleton.elim (A.slot n) (.yes hn),fill,dite_eq_left hn]
  rfl


theorem tail [R.Coherent] (Y) :
    Tendsto (fun n => R.capacity (A.span n) Y - R.chi (A.span n) Y) atTop (𝓝 0) :=
  (R.tendsto_capacity_sub_chi Y).comp A.high

theorem loss [R.Coherent] [k.Ready] (S : Sb (i X)) :
    Tendsto (fun n => R.capacity (A.span n) S.obj - (len H).sb (A.val S n))
      atTop (𝓝 0) := by
  simpa using (A.tail S.obj).sub (A.err S)

end Node

structure Strut (A B : k.Node d) where
  p : Nat.Primes
  le : ∀ n, A.span n ≤ B.span n
  f : AT A.c.F B.c.F
  passes : A.c.Passes B.c p f

namespace Strut

open CategoryTheory.Langlands

variable {A B : k.Node d} (u : Strut A B)

abbrev run (X : H) (n) := k.step u.p (A.slot n) (B.slot n) ▷ₐ X

theorem pose (X : H) :
    (A.c.shot X).Pose (B.c.shot X) (u.f.app (i X)) (u.run X) :=
  u.passes X

theorem monic (X n) : (u.run X n).Monic :=
  (tRight_exact X).map_monic (k.step_monic _ _ _ (u.le n))

theorem sends {X} (S : Sb (i X)) (n) : (u.run X n).Sends (A.val S n) (B.val S n) :=
  Mor.push_le_iff.mp (k.step_push _ _ _ (u.le n) S)

end Strut

variable (k d)
structure Loom where
  A : k.Node d
  B : k.Node d
  C : k.Node d
  a : Strut A C
  b : Strut B C
  ne : a.p ≠ b.p
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

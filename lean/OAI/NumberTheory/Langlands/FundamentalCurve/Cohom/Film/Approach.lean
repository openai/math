module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Hit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Chart
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot.ShotGap

/-!
# Equalizing two chart predicates with asymptotically matching samples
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

variable {d : Anchor} {r : Page} {w} {X : H} {S : Sb (i X)}

/-- Extend distinct stage widths to all naturals. -/
def fill (s : ℝ) : Wide := if h : 0 < s then ⟨s,h⟩ else ⟨1,one_pos⟩

omit [Serre.Available.{0}] in
theorem Page.pos (r : Page) (w : ℝ) : ∀ᶠ n in atTop, 0 < r.span w n :=
  (r.tends w).eventually (eventually_gt_atTop _)

omit [Serre.Available.{0}] in
theorem Page.wide (r : Page) (w : ℝ) :
    Tendsto (fun n => fill (r.span w n)) atTop wide :=
  tendsto_comap_iff.mpr ((r.tends w).congr' <| (r.pos w).mono fun _ h =>
    by simp only [Function.comp_apply,fill,dite_eq_left h])

theorem approach [k.Ready]
    (a : ∀ {u} (x : Guard u), Sb (k.obj x ⊗ₒ X))
    (ha : k.Hit S (fun u => a (.yes u.2)))
    {A} (e : IsoA (Q H (k.spool d r w X)) A) {U V : Sb A}
    (h : (Shot.mk _ e).Veil U (fun n => a (r.slot w n)))
    (h' : (Shot.mk _ e).Veil V (fun n => k.mask (r.slot w n) S)) :
    U = V := by
  refine h.close h' (((k.hit S).slack ha).comp (r.wide w)) ?_
  filter_upwards [r.pos w] with n hn
  dsimp only [Function.comp_apply]
  change a (r.slot w n) ≤ k.mask _ S ∧ (len H).sb (k.mask (r.slot w n) S) -
      (len H).sb (a (r.slot w n)) = _
  rw [Subsingleton.elim (r.slot w n) (.yes hn),fill,dite_eq_left hn]
  exact ⟨ha.le ⟨_,hn⟩, rfl⟩
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

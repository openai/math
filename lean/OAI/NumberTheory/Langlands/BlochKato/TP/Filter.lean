module

import OAI.NumberTheory.Langlands.Sb.Prod
public import OAI.NumberTheory.Langlands.BlochKato.TP.Camera
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart

/-!
# Camera with a negative filter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}
namespace Shade

variable {X Y : R.C} {u : R.UnitForm}

lemma prod (u : R.UnitForm) (a : Sb X) (b : Sb Y) :
    u.eclipse (a.prod b) = (u.eclipse a).prod (u.eclipse b) := by
  have desc (a : Sb X) (b : Sb Y) : a.prod b = bip.inl.push a ⊔ bip.inr.push b := by
    apply eq_of_forall_ge_iff
    intro c
    rw [Sb.prod_le, sup_le_iff, Mor.push_le_iff, Mor.push_le_iff]
  rw [desc, u.eclipse_sup, u.eclipse_push, u.eclipse_push, desc]

variable [IsBundle X]

/-- Stitching under a saturated cut. -/
lemma stitch (hu : u ≤ 0) (a : Sb X) {c : Sb X} (hc : IsBundle c.quot) :
    u.eclipse (a ⊓ c) = u.eclipse a ⊓ c := by
  rw [u.eclipse_inf, (Bundle.of X).eclipse_sat hu c hc, ← inf_assoc,
    ← (Bundle.of X).eclipse_top hu, inf_eq_left.mpr (u.eclipse_monotone le_top)]

lemma ker [IsBundle Y] (hu : u ≤ 0) (a : Sb X) (f : Mor X Y) :
    u.eclipse (a ⊓ f.ker) = u.eclipse a ⊓ f.ker :=
  stitch hu a (R.isBundle_quot_ker f)

lemma chi (hu : u ≤ 0) (a : Sb X) (w : ℝ) :
    R.chi w (u.eclipse a).obj = R.chi (w + u.deg) a.obj := by
  unfold Arith.chi
  rw [Form.deg_eclipse hu, Form.rk_eclipse hu]; ring

lemma capacity [R.Coherent] (hu : u ≤ 0) (a : Sb X) (w : ℝ) :
    R.capacity w (u.eclipse a).obj = R.capacity (w + u.deg) a.obj := by
  let A := Bundle.of X
  apply le_antisymm
  · refine afterimage.capacity_le _ _ fun b h ↦ ?_
    let c := A.sat (A.fiber b)
    have rational := A.rational_fiber b
    let x := a ⊓ c
    have xe : u.eclipse x = u.eclipse a ⊓ c := stitch hu a rational.isSat.2
    have le : b ≤ u.eclipse x :=
      xe.symm ▸ le_inf h (rational.le_sat_iff.mpr le_rfl)
    have fib : A.fiber b = A.fiber (u.eclipse x) := by
      rw [xe, A.fiber_inf, rational.fiber_sat]
      exact (inf_eq_right.mpr (A.monotone_fiber h)).symm
    have rk : R.rk b.obj = R.rk (u.eclipse x).obj := by
      rw [← A.rank_fiber, fib, A.rank_fiber]
    have less : R.chi w b.obj ≤ R.chi w (u.eclipse x).obj :=
      add_le_add (R.deg_le_of_le le rk) (by rw [rk])
    rw [chi hu] at less
    exact less.trans (R.monic_le_capacity _ (Sb.ofLE_monic (show x ≤ a from inf_le_left)))
  · refine afterimage.capacity_le _ _ fun b h ↦ ?_
    rw [← chi hu]
    exact R.monic_le_capacity _ (Sb.ofLE_monic (u.eclipse_monotone h))

lemma fade [R.Coherent] (hu : u ≤ 0) (a : Sb X) (w : ℝ) :
    afterimage w (u.eclipse a) = afterimage (w + u.deg) a := by
  unfold afterimage
  rw [capacity hu, chi hu]

end Shade

namespace Camera

variable [R.Coherent] {Y : R.Bundle} {w : ℝ} (s : Camera Y w) {u : R.UnitForm}

/-- Fit a negative filter. -/
def tint (hu : u ≤ 0) : Camera Y (w + u.deg) where
  read a := s.read (u.eclipse a)
  seen a := s.seen (u.eclipse a)
  upper hx a := by
    have := hx.isBundle
    rw [← Shade.capacity hu]
    exact s.upper hx _
  cost hx := by
    have := hx.isBundle
    intro a ha
    rw [← Shade.capacity hu]
    exact s.cost hx ha
  read_inf hx a b := by
    have := hx.isBundle
    rw [u.eclipse_inf, s.read_inf hx]
  seen_inf hx := by
    intro a b ha hb
    have := hx.isBundle
    rw [u.eclipse_inf]
    exact s.seen_inf hx ha hb
  read_prod hx hz a b := by rw [Shade.prod, s.read_prod hx hz]
  seen_prod hx hz := by
    intro a b ha hb
    rw [Shade.prod]
    exact s.seen_prod hx hz ha hb
  read_res hx hz f a := by
    have := hx.isBundle
    have := hz.isBundle
    rw [Shade.ker hu, s.read_res hx hz]
  seen_res hx hz f := by
    intro a ha
    have := hx.isBundle
    have := hz.isBundle
    rw [Shade.ker hu]
    exact s.seen_res hx hz f ha

lemma wire_tint (hu : u ≤ 0) (A : R.Bundle) (a : Sb A.obj) :
    (s.tint hu).wire A a = s.wire A (u.eclipse a) := rfl

/-- Width zero, seeing everything. -/
def blind (Y : R.Bundle) : Camera Y 0 where
  read _ := ⊥
  seen _ := True
  upper _ _ := by simpa using R.capacity_nonneg _ _
  cost hx := by
    intro a _
    apply le_antisymm
    · simpa using R.capacity_nonneg _ _
    rw [Arith.rk_bot]
    exact afterimage.capacity_le _ _ fun b _ ↦ by simpa [Arith.chi] using hx.nonpos b
  read_inf _ _ _ := by simp
  read_prod _ _ _ _ := by rw [AF.prodSb_bot]
  read_res _ _ _ _ := by simp
  seen_inf _ := by simp
  seen_prod _ _ := by simp
  seen_res _ _ _ := by simp

end Camera
end OAI.NumberTheory.Langlands.BlochKato.TP

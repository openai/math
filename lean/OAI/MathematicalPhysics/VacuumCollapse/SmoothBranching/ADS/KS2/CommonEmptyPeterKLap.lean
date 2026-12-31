module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI

/-!
# S² Laplacian as a linear operator of order two

In particular it is local, acts on jointly smooth families, and pays
a specified price for a given width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Set

variable [Zoom] {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {f g : KS2 → B} {x : KS2} {r : ℝ}

omit [Arcs B] [Cart B] in
lemma lap_apply (f : KS2 → B) (x) : lap f x = ∑ i, kRderiv i (kRderiv i f) x :=
  Finset.sum_apply ..

lemma kR_const (b : B) (i) : kRderiv i (fun _ => b) = 0 :=
  funext fun _ => (HasDifZ.const b).difZ

lemma lap_const (b : B) : lap (fun _ => b) = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [kR_const]; exact kR_const 0 i

lemma lap_zero : lap (0 : KS2 → B) = 0 := lap_const 0

variable [KmanTheory]

instance : WidthOp (lap (B := B)) 2 where
  congr e _ hx := by
    rw [lap_apply, lap_apply]
    exact Finset.sum_congr rfl fun i _ => (WidthOp.get (kRderivs [i,i])).congr e hx
  hol hr hf := by
    rw [funext (lap_apply _)]
    exact .sum fun i _ => (WidthOp.get (kRderivs [i,i])).hol hr hf
  price hr hf hp _ hx := by
    rw [lap_apply]
    exact .sum fun i _ => (WidthOp.get (kRderivs [i,i])).price hr hf hp _ hx
  arc hr hf ha _ hx := by
    simp only [lap_apply]
    exact .sum fun i _ => (WidthOp.get (kRderivs [i,i])).arc hr hf ha _ hx

lemma lap_congr : EqOn f g (kBall r x) → EqOn (lap f) (lap g) (kBall r x) :=
  (WidthOp.get lap).congr

variable {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] {s : Set KS2}

instance : LiftOp (lap (B := B)) where
  liftsOn {A _ _ f _ _} hr hs hf hl := by
    simp only [lap_apply]
    exact LiftsOn.sum (s := Finset.univ) (f := fun i (z : A × KS2) => kRderivs [i,i] (f z.1) z.2)
      (fun i _ => (LiftOp.get (kRderivs [i,i])).liftsOn hr hs hf hl)

lemma regular_lap (hr : 0 ≤ r) (hf : RegularZ r f s) : RegularZ r (lap f) s := hf.op lap hr

lemma smooth_lap (hf : SmoothZ f s) : SmoothZ (lap f) s := hf.op lap

variable [ArcTheory]

omit [AddCommGroup R] [Module ℝ R] [RepsCart B R] in
lemma kR_add (hf : SmoothZ f univ) (hg : SmoothZ g univ) (i) :
    kRderiv i (f+g) = kRderiv i f + kRderiv i g := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hg⟩ := hg
  exact funext fun x => (((hf.hol x trivial).has_kRderiv i).add
    ((hg.hol x trivial).has_kRderiv i)).difZ

lemma lap_add (hf : SmoothZ f univ) (hg : SmoothZ g univ) :
    lap (f+g) = lap f + lap g := by
  unfold lap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kR_add hf hg, kR_add (hf.op _) (hg.op _)]

variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

omit [AddCommGroup R] [Module ℝ R] [RepsCart B R] in
lemma kR_linear (hf : SmoothZ f univ) (L : B →ₗ[K] C) (i) :
    kRderiv i (fun x => L (f x)) = fun x => L (kRderiv i f x) :=
  let ⟨_, h⟩ := hf
  funext fun x => (((h.hol x trivial).has_kRderiv i).linear L).difZ

lemma lap_linear (hf : SmoothZ f univ) (L : B →ₗ[K] C) :
    lap (fun x => L (f x)) = fun x => L (lap f x) := by
  funext x
  rw [lap_apply, lap_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [kR_linear hf, kR_linear (hf.op _)]

lemma lap_smul (hf : SmoothZ f univ) (c : K) : lap (c • f) = c • lap f := by
  let L : B →ₗ[K] B := c • LinearMap.id
  have h (u : KS2 → B) : c • u = fun x => L (u x) := rfl
  rw [h, h, lap_linear hf]

lemma lap_neg (hf : SmoothZ f univ) : lap (-f) = -lap f := by
  simpa only [neg_smul, one_smul] using lap_smul hf (-1)

lemma lap_sub (hf : SmoothZ f univ) (hg : SmoothZ g univ) :
    lap (f-g) = lap f - lap g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, lap_add (g := -g) hf hg.neg, lap_neg hg]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2

module
-- factored from work of 111
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.WaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Bills
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.BillSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarThread
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape.ShapeAlgebra

/-!
# Factoring equations and coefficients

Exhibit transport sources using factored couplings. In particular,
for the stronger variables `deep` we have exact decoupling from
P-curvature. Also the tame price rule for factored coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra Jet
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}
variable {P W A : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

namespace Law
open SmoothBranching
variable (L : Law P W A) (w : Wave d P W A)

def sourceW := (L.fj w).ap ((L.basic w).pair w.q)

def sourceA := (L.hj w).ap (w.a.pair w.q)

def RP : Jet d.zone (W →L[ℝ] A) :=
  Jet.bilin (ContinuousLinearMap.compL ℝ _ _ _) (L.Rj w) (L.shape.Pj d)

def SR : Jet d.zone (W →L[ℝ] A) :=
  Jet.bilin (ContinuousLinearMap.compL ℝ _ _ _) (L.splitJ d) (L.Rj w)

lemma ang_unit [UIdx] (z : d.zone.Loc) : rad (ang z) = 1 :=
  rad_ang (d.good.x_lt z.property)

end Law

lemma FactorsOn.prices {z : Zone} {ι : Type*} {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : Counter z ι} {ε T r : Hy ℝ} {b : Bool}
    {s : Set X} {g : X → Y} {f : X → Z} (h : FactorsOn s g f)
    {x x' : Jet z X} {y y' : Jet z Y} {u u' : Jet z Z}
    (hT : 1 ≲ T)
    (hx : Quote c ε T false x x' 1) (hu : Quote c ε T b u u' r)
    (he : ∀ [UIdx] (p : z.Loc), x p ∈ s ∧ y p = g (x p) ∧ u p = f (x p))
    (he' : ∀ [UIdx] (p : z.Loc), x' p ∈ s ∧ y' p = g (x' p) ∧ u' p = f (x' p)) :
    Quote c ε T b y y' r := by
  obtain ⟨m, hm, heq⟩ := h
  have eq {x : Jet z X} {y : Jet z Y} {u : Jet z Z}
      (h : ∀ [UIdx] (p : z.Loc), x p ∈ s ∧ y p = g (x p) ∧ u p = f (x p)) :
      y = (x.post m (fun _ => hm.contDiffAt)).ap u :=
    Jet.ext fun p => by rw [(h p).2.1, heq _ (h p).1, ← (h p).2.2]; rfl
  rw [eq he, eq he']
  simpa only [Bool.false_or, one_mul] using (hx.smooth hT hm).ap hu self_boost

variable {L : Law P W A} {w w' : Wave d P W A}
variable {t : d.Time}

namespace Law

lemma Good.coupling_prices [FiniteDimensional ℝ P] [FiniteDimensional ℝ A]
    (h : L.Good)
    {ι : Type*} {c : Counter d.zone ι} {ε T r : Hy ℝ} (hT : 1 ≲ T)
    (ha : Quote c ε T false (L.slot w) (L.slot w') 1)
    (hx : Quote c ε T false d.jx d.jx r) :
    Quote c ε T false (L.RP w) (L.RP w') r ∧
    Quote c ε T false (L.SR w) (L.SR w') r := by
  let := FiniteDimensional.complete ℝ A
  exact ⟨h.factorRP.prices hT ha hx
      (fun z => ⟨ang_unit z, rfl, rfl⟩) (fun z => ⟨ang_unit z, rfl, rfl⟩),
    h.factorSR.prices hT ha hx
      (fun z => ⟨ang_unit z, rfl, rfl⟩) (fun z => ⟨ang_unit z, rfl, rfl⟩)⟩

lemma shallow_eq (hf : L.Follows w t)
    (z : ∀ [UIdx], d.zone.Loc) (ht : Ev (z.val 0 ≤ t.val)) (hx : x z ≺ 1) :
    Around z (D d.thread w.a)
      (L.sourceA w + ((L.RP w).ap w.u + (L.Rj w).ap (L.v w))) := by
  have he : (L.RP w).ap w.u + (L.Rj w).ap (L.v w) = (L.Rj w).ap w.u := by
    refine Jet.ext fun y => ?_
    change L.Rj w y (L.shape.P (ang y) (w.u y)) + L.Rj w y (L.shape.Q (ang y) (w.u y))
      = L.Rj w y (w.u y)
    rw [← map_add, Shape.P_add_Q]
  rw [he]
  exact (hf z ht hx).2

lemma deep_eq (h : L.Good) (hf : L.Follows w t)
    (z : ∀ [UIdx], d.zone.Loc) (ht : Ev (z.val 0 ≤ t.val)) (hx : x z ≺ 1) :
    Around z (D d.thread (L.deep w))
      ((L.splitJ d).ap (L.sourceA w) + (L.SR w).ap (L.v w)) := by
  have hs : D d.thread (L.splitJ d) = 0 := by
    rw [splitJ, D_post, d.D_thread_jang]
    exact Jet.ext fun _ => map_zero _
  rw [deep, D_ap, hs]
  filter_upwards [shallow_eq hf z ht hx] with i hi
  filter_upwards [hi] with y hy
  have hz : L.splitJ d y ((L.RP w).ap w.u y) = 0 :=
    h.SRP (u := L.slot w y) (ang_unit y) (w.u y)
  rw [run_add, run_ap, run_zero, zero_apply, zero_add,
    run_ap, hy, run_add, map_add, run_add, map_add, hz, zero_add]
  rfl

end Law

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

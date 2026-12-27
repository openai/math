module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Positivity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rules

/-!
# Testing by compact smooth forms

If a cohomology class can be represented near the support of a test
by a particular form, we can compute its pairing against the test
on that open. We give a uniform bound for this pairing.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open TopologicalSpace

variable {X : Type} [TopologicalSpace X] {M : Stage X}

namespace Stage.Orientation
variable (o : M.Orientation)

theorem integral_mul_congr {a : M.Form} (ha : M.Test a) (da : M.d a = 0)
    {b c : M.dR} (db : M.dR.Cycle b) (dc : M.dR.Cycle c)
    (e : M.dR.cl b db = M.dR.cl c dc) :
    o.integral (a * b.val) = o.integral (a * c.val) := by
  obtain ⟨w, dw⟩ := (DG.cl_eq _ _).mp e
  have e' : M.d w.val = b.val - c.val := congrArg Subtype.val dw
  have h := o.integral_d_mul ha.odd.good w.property
    (ha.odd.mul_of_good fun x _ => w.property x).compact
  rw [M.d_odd, M.odd_odd, da, e', mul_sub] at h
  exact sub_eq_zero.mp (by simpa only [map_zero, neg_zero, zero_mul, map_sub, zero_eq_neg] using h)

theorem integral_of_local (U : Opens X)
    {a : M.Form} (ha : M.Test a) (da : M.d a = 0) (hs : M.supp a ⊆ U)
    {b : M.dR} (db : M.dR.Cycle b)
    {c : (M.cut U).dR} (dc : (M.cut U).dR.Cycle c)
    (e : ((M.cut U).dRPull M (M.smooth_cut U)).H (M.dR.cl b db) =
      (M.cut U).dR.cl c dc) :
    o.integral (a * b.val) =
      (o.cut U).integral (((fun x => a x) : (M.cut U).Form) * c.val) := by
  have hb := ha.mul_of_good fun x _ => M.dR_good b x
  have d : (M.cut U).d (fun x => a x) = 0 := by
    funext x
    rw [(ha.good x).d_cut, da]
    rfl
  rw [DG.Hom.H_cl] at e
  rw [← (o.cut U).integral_mul_congr (ha.cut U hs) d _ dc e,
    dRPull_val, pull_cut]
  exact (o.integral_cut U hb ((M.supp_mul_left ..).trans hs)).symm

end Stage.Orientation

theorem Scene.integral_of_local (C : Scene X) (U : Opens X)
    {a : C.Form} (ha : C.Test a) (da : C.d a = 0) (hs : C.supp a ⊆ U)
    {b : C.dR} (db : C.dR.Cycle b)
    {c : (C.cut U).dR} (dc : (C.cut U).dR.Cycle c)
    (e : ((C.cut U).dRPull C.toStage (C.smooth_cut U)).H (C.dR.cl b db) =
      (C.cut U).dR.cl c dc) :
    C.integral (a * b.val) =
      (C.cut U).integral (((fun x => a x) : (C.cut U).Form) * c.val) := by
  unfold Scene.integral
  rw [orientation_cut]
  exact C.orientation.integral_of_local U ha da hs db dc e

namespace Stage.Orientation
variable (o : M.Orientation) {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Graph relation controlled on the compact support of the test form.
Only needs to test global classes and their representatives on opens
containing the support. The vector space and map allow us to phrase the
estimate on period coordinates directly. -/
theorem controlled_graph
    {a α : M.Form} (ha : M.Test a) (da : M.d a = 0)
    (hα : ∀ x, M.Good α x)
    (per : M.dR.H → V) (L : V →ₗ[ℂ] ℂ)
    (rep : ∀ (b : M.dR) (db : M.dR.Cycle b),
      L (per (M.dR.cl b db)) = o.integral (a * b.val)) :
    ∃ s : Submodule ℂ ((X → ℂ) × V),
      (∃ C : ℝ, ∀ f y, (f, y) ∈ s → ∀ b : ℝ, 0 ≤ b →
        (∀ x ∈ M.supp a, ‖f x‖ ≤ b) → ‖L y‖ ≤ C * b) ∧
      (∀ (f : X → ℂ) (b : M.dR) (db : M.dR.Cycle b),
        b.val = f • α → (f, per (M.dR.cl b db)) ∈ s) ∧
      ∀ (U : Opens X), M.supp a ⊆ U →
        ∀ (f : X → ℂ) y (c : (M.cut U).dR) (dc : (M.cut U).dR.Cycle c),
          ((M.cut U).dRPull M (M.smooth_cut U)).H y =
            (M.cut U).dR.cl c dc →
          (∀ x : U, c.val x = (f • α) x.val) → (f, per y) ∈ s := by
  let interp : (X → ℂ) →ₗ[ℂ] M.Form :=
    (LinearMap.toSpanSingleton (X → ℂ) _ (a*α)).restrictScalars ℂ
  have val (f : X → ℂ) : interp f = a * (f • α) :=
    (mul_smul_comm f a α).symm
  refine ⟨{
    carrier := {p | M.Test (interp p.1) ∧ L p.2 = o.integral (interp p.1)}
    zero_mem' := by simpa using M.test_zero
    add_mem' := by
      rintro p q ⟨hp, ep⟩ ⟨hq, eq⟩
      simpa [ep, eq] using hp.add hq
    smul_mem' := by
      rintro c p ⟨hp, ep⟩
      simpa [ep] using hp.smul c
  }, ?_, ?_, ?_⟩
  · obtain ⟨C, -, bnd⟩ := o.integral_bound (ha.mul_of_good fun x _ => hα x)
    refine ⟨C, ?_⟩
    rintro f y ⟨hp, ep : L y = _⟩ b hb h
    rw [ep]
    exact bnd f b hb (fun x hx => h x (M.supp_mul_left a α hx)) hp.good
  · intro f b db e
    change M.Test (interp f) ∧ L (per _) = _
    rw [rep, val, ← e]
    exact ⟨ha.mul_of_good fun x _ => M.dR_good b x, rfl⟩
  · intro U hs f y c dc pull e
    have ec : c.val = fun x : U => (f • α) x.val := funext e
    have ht : M.Test (a * (f • α)) := ha.mul_of_good fun x hx => by
      apply (M.good_cut U (x := ⟨x, hs hx⟩)).mp
      rw [← ec]
      exact c.property _
    obtain ⟨b, db, rfl⟩ := M.dR.exists_cl y
    change M.Test (interp f) ∧ L (per _) = o.integral (interp f)
    rw [rep, val]
    refine ⟨ht, ?_⟩
    rw [o.integral_of_local U ha da hs db dc pull, ec]
    exact o.integral_cut U ht ((M.supp_mul_left ..).trans hs)

end Stage.Orientation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

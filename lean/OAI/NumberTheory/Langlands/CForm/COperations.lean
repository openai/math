module

public import OAI.NumberTheory.Langlands.CForm
public import OAI.NumberTheory.Langlands.LRestrict

/-! Basic operations on completed forms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac ENNReal
open Filter Topology

universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}

namespace CForm

open Geometry.Langlands
open Finish EBT

variable {S : FG C} {x x' : CForm P} {y y' : CForm Q} {z : CForm R}

def sum : CForm P → CForm Q → CForm (bip P Q) := Finish.map₂ LForm.sum

def restrict {i : Mor P Q} (hi : i.Monic) : CForm Q → CForm P :=
  Finish.map (fun L ↦ L.restrict hi)

def project {p : Mor P Q} (hp : p.Epic) : CForm P → CForm Q :=
  Finish.map (fun L ↦ L.project hp)

def reframe (e : IsoA P Q) : CForm P → CForm Q :=
  Finish.map (fun L ↦ L.reframe e)

def push (f : Mor P Q) (x : CForm P) (y : CForm Q) : CForm Q :=
  project (LForm.short_graph f).epic (sum y x)

def pull (f : Mor P Q) (x : CForm P) (y : CForm Q) : CForm P :=
  restrict (LForm.short_graph f).monic (sum y x)

@[simp] theorem sum_mk (L : LForm P) (M : LForm Q) :
    sum (mk L) (mk M) = mk (L.sum M) := by
  apply map₂_mk
  apply uniform_two
  intro _ _ _ _
  simp_rw [LForm.edist_eq, LForm.egap_sum]
  exact (add_add_add_comm ..).le

@[simp] theorem restrict_mk {i : Mor P Q} (hi : i.Monic) (L : LForm Q) :
    restrict hi (mk L) = mk (L.restrict hi) := by
  apply map_mk
  refine LipschitzWith.uniformContinuous (K := 1) (fun _ _ ↦ ?_)
  simp only [ENNReal.coe_one, one_mul, LForm.edist_eq]
  exact add_le_add (LForm.egap_restrict ..) (LForm.egap_restrict ..)

@[fun_prop] theorem continuous_restrict {i : Mor P Q} (hi : i.Monic) : Continuous (restrict hi) :=
  continuous_map _

theorem egap_restrict {i : Mor P Q} (hi : i.Monic) (x x' : CForm Q) :
    egap (restrict hi x) (restrict hi x') ≤ egap x x' := by
  refine ind₂ x x' (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro _ _
  simp only [restrict_mk, egap_mk]
  exact LForm.egap_restrict ..

@[simp] theorem project_mk {p : Mor P Q} (hp : p.Epic) (L : LForm P) :
    project hp (mk L) = mk (L.project hp) := by
  apply map_mk
  refine LipschitzWith.uniformContinuous (K := 1) (fun _ _ ↦ ?_)
  simp only [ENNReal.coe_one, one_mul, LForm.edist_eq]
  exact add_le_add (LForm.egap_project ..) (LForm.egap_project ..)

@[fun_prop] theorem continuous_project {p : Mor P Q} (hp : p.Epic) : Continuous (project hp) :=
  continuous_map _

theorem egap_project {p : Mor P Q} (hp : p.Epic) (x x' : CForm P) :
    egap (project hp x) (project hp x') ≤ egap x x' := by
  refine ind₂ x x' (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro _ _
  simp only [project_mk, egap_mk]
  exact LForm.egap_project ..

@[simp] theorem reframe_mk (e : IsoA P Q) (L : LForm P) :
    reframe e (mk L) = mk (L.reframe e) := by
  apply map_mk
  refine LipschitzWith.uniformContinuous (K := 1) (fun _ _ ↦ ?_)
  simp only [ENNReal.coe_one, one_mul, LForm.edist_eq]
  simp

@[fun_prop] theorem continuous_reframe (e : IsoA P Q) : Continuous (reframe e) :=
  continuous_map _

theorem egap_reframe (e : IsoA P Q) (x x' : CForm P) :
    egap (reframe e x) (reframe e x') = egap x x' := by
  refine ind₂ x x' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp


theorem mono_restrict {i : Mor P Q} (hi : i.Monic) : Monotone (restrict hi) := by
  intro x y h
  apply egap_zero.mp
  exact le_zero_iff.mp ((egap_restrict hi x y).trans_eq (egap_zero.mpr h))

theorem restrict_eshift {i : Mor P Q} (hi : i.Monic) (x : CForm Q) (t : ℝ) :
    restrict hi (eshift x t) = eshift (restrict hi x) t := by
  refine ind x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.shift_restrict]

theorem mono_project {p : Mor P Q} (hp : p.Epic) : Monotone (project hp) := by
  intro x y h
  apply egap_zero.mp
  exact le_zero_iff.mp ((egap_project hp x y).trans_eq (egap_zero.mpr h))

theorem project_eshift {p : Mor P Q} (hp : p.Epic) (x : CForm P) (t : ℝ) :
    project hp (eshift x t) = eshift (project hp x) t := by
  refine ind x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.shift_project]

theorem mono_reframe (e : IsoA P Q) : Monotone (reframe e) := by
  intro x y h
  apply egap_zero.mp
  exact le_zero_iff.mp ((egap_reframe e x y).le.trans_eq (egap_zero.mpr h))

theorem reframe_eshift (e : IsoA P Q) (x : CForm P) (t : ℝ) :
    reframe e (eshift x t) = eshift (reframe e x) t := by
  refine ind x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.shift_reframe]

omit [GenericSeed] in
/-- Four-variable completion induction. -/
@[elab_as_elim] theorem ind₄ {X Y Z W : Type*}
    [EMetricSpace X] [EMetricSpace Y] [EMetricSpace Z] [EMetricSpace W]
    {p : Finish X → Finish Y → Finish Z → Finish W → Prop}
    (x : Finish X) (y : Finish Y) (z : Finish Z) (w : Finish W)
    (cl : IsClosed {x : Finish X × Finish Y × Finish Z × Finish W |
      p x.1 x.2.1 x.2.2.1 x.2.2.2})
    (ih : ∀ x y z w, p (mk x) (mk y) (mk z) (mk w)) : p x y z w := by
  refine ind x (cl.preimage (continuous_id.prodMk (continuous_const (y := (y,z,w))))) ?_
  intro x
  exact ind₃ y z w (cl.preimage ((continuous_const (y := mk x)).prodMk continuous_id)) (ih x)

@[fun_prop] theorem continuous_sum {X : Type*} [TopologicalSpace X]
    {u : X → CForm P} {v : X → CForm Q} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ sum (u x) (v x)) := by
  unfold sum
  fun_prop

theorem egap_sum (x x' : CForm P) (y y' : CForm Q) :
    egap (sum x y) (sum x' y') = egap x x' + egap y y' := by
  refine ind₄ x x' y y' (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _ _ _ _
  simp only [sum_mk, egap_mk]
  exact LForm.egap_sum ..

theorem mono_sum (h : x ≤ x') (k : y ≤ y') : sum x y ≤ sum x' y' := by
  rw [← egap_zero, ← le_zero_iff]
  exact ((egap_sum ..).le.trans_eq (by rw [egap_zero.mpr h, egap_zero.mpr k, add_zero]))

@[simp] theorem push_mk (f : Mor P Q) (L : LForm P) (M : LForm Q) :
    push f (mk L) (mk M) = mk (LForm.push f L M) := by simp [push, LForm.push]

@[fun_prop] theorem continuous_push (f : Mor P Q) {X : Type*} [TopologicalSpace X]
    {u : X → CForm P} {v : X → CForm Q} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ push f (u x) (v x)) := by
  unfold push
  fun_prop

theorem egap_push (f : Mor P Q) (x x' : CForm P) (y y' : CForm Q) :
    egap (push f x y) (push f x' y') ≤ egap x x' + egap y y' := by
  refine ind₄ x x' y y' (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro _ _ _ _
  simp only [push_mk, egap_mk]
  exact LForm.egap_push ..

theorem mono_push (f : Mor P Q) (h : x ≤ x') (k : y ≤ y') : push f x y ≤ push f x' y' := by
  rw [← egap_zero, ← le_zero_iff]
  exact ((egap_push ..).trans_eq (by rw [egap_zero.mpr h, egap_zero.mpr k, add_zero]))

@[simp] theorem pull_mk (f : Mor P Q) (L : LForm P) (M : LForm Q) :
    pull f (mk L) (mk M) = mk (LForm.pull f L M) := by simp [pull, LForm.pull]

@[fun_prop] theorem continuous_pull (f : Mor P Q) {X : Type*} [TopologicalSpace X]
    {u : X → CForm P} {v : X → CForm Q} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ pull f (u x) (v x)) := by
  unfold pull
  fun_prop

theorem egap_pull (f : Mor P Q) (x x' : CForm P) (y y' : CForm Q) :
    egap (pull f x y) (pull f x' y') ≤ egap x x' + egap y y' := by
  refine ind₄ x x' y y' (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro _ _ _ _
  simp only [pull_mk, egap_mk]
  exact LForm.egap_pull ..

theorem mono_pull (f : Mor P Q) (h : x ≤ x') (k : y ≤ y') : pull f x y ≤ pull f x' y' := by
  rw [← egap_zero, ← le_zero_iff]
  exact ((egap_pull ..).trans_eq (by rw [egap_zero.mpr h, egap_zero.mpr k, add_zero]))

theorem sum_eshift (x : CForm P) (y : CForm Q) (t : ℝ) :
    sum (eshift x t) (eshift y t) = eshift (sum x y) t := by
  refine ind₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp [LForm.shift_sum]

theorem push_eshift (f : Mor P Q) (x : CForm P) (y : CForm Q) (t : ℝ) :
    push f (eshift x t) (eshift y t) = eshift (push f x y) t := by
  simp only [push, sum_eshift, project_eshift]

theorem pull_eshift (f : Mor P Q) (x : CForm P) (y : CForm Q) (t : ℝ) :
    pull f (eshift x t) (eshift y t) = eshift (pull f x y) t := by
  simp only [pull, sum_eshift, restrict_eshift]

theorem egap_restrict_project {i : Mor P Q} {p : Mor Q R}
    (h : ShortExactA i p) (k : y ≤ y') :
    egap y' y = egap (restrict h.monic y') (restrict h.monic y) +
      egap (project h.epic y') (project h.epic y) := by
  refine ind_le k (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro _ _ l
  simp only [egap_mk, restrict_mk, project_mk]
  exact LForm.egap_restrict_project h l

end CForm
end OAI.NumberTheory.Langlands

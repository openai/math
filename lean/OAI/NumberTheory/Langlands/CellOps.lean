module

public import OAI.NumberTheory.Langlands.CLaws
public import OAI.NumberTheory.Langlands.EBT.MapEBT

/-! Operations on based d₂ cells. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac ENNReal
open Filter Topology

universe u
variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}

open Geometry.Langlands.Finish EBT

namespace CForm

theorem lip_restrict {i : Mor P Q} (hi : i.Monic) : Lip 1 (restrict hi) := by
  intro _ _ _
  rw [← restrict_eshift, ENNReal.coe_one, one_mul]
  exact egap_restrict ..

theorem lip_project {p : Mor P Q} (hp : p.Epic) : Lip 1 (project hp) := by
  intro _ _ _
  rw [← project_eshift, ENNReal.coe_one, one_mul]
  exact egap_project ..

theorem lip_reframe (e : IsoA P Q) : Lip 1 (reframe e) := by
  intro _ _ _
  rw [← reframe_eshift, ENNReal.coe_one, one_mul]
  exact (egap_reframe ..).le

theorem lip_sum : LipPair (sum (P := P) (Q := Q)) := by
  intro _ _ _ _ _
  rw [← sum_eshift]
  exact (egap_sum ..).le

theorem lip_push (f : Mor P Q) : LipPair (push f) := by
  intro _ _ _ _ _
  rw [← push_eshift]
  exact egap_push ..

theorem lip_pull (f : Mor P Q) : LipPair (pull f) := by
  intro _ _ _ _ _
  rw [← pull_eshift]
  exact egap_pull ..

end CForm

namespace LForm.Cell

section
variable {L : LForm Q}
def restrict {i : Mor P Q} (hi : i.Monic) (x : Cell L) : Cell (L.restrict hi) :=
  ⟨CForm.restrict hi x.val, by rw [← CForm.restrict_mk]; exact (CForm.lip_restrict hi).same x.same⟩

@[simp] theorem val_restrict {i : Mor P Q} (hi : i.Monic) (x : Cell L) :
    (restrict hi x).val = CForm.restrict hi x.val := rfl

@[simp] theorem restrict_zero {i : Mor P Q} (hi : i.Monic) : restrict hi (0 : Cell L) = 0 := EBT.Cell.ext (CForm.restrict_mk ..)

end

section
variable {L : LForm P}
def project {p : Mor P Q} (hp : p.Epic) (x : Cell L) : Cell (L.project hp) :=
  ⟨CForm.project hp x.val, by rw [← CForm.project_mk]; exact (CForm.lip_project hp).same x.same⟩

@[simp] theorem val_project {p : Mor P Q} (hp : p.Epic) (x : Cell L) :
    (project hp x).val = CForm.project hp x.val := rfl

@[simp] theorem project_zero {p : Mor P Q} (hp : p.Epic) : project hp (0 : Cell L) = 0 := EBT.Cell.ext (CForm.project_mk ..)

end

section
variable {L : LForm P}
def reframe (e : IsoA P Q) (x : Cell L) : Cell (L.reframe e) :=
  ⟨CForm.reframe e x.val, by rw [← CForm.reframe_mk]; exact (CForm.lip_reframe e).same x.same⟩

@[simp] theorem val_reframe (e : IsoA P Q) (x : Cell L) :
    (reframe e x).val = CForm.reframe e x.val := rfl

@[simp] theorem reframe_zero (e : IsoA P Q) : reframe e (0 : Cell L) = 0 := EBT.Cell.ext (CForm.reframe_mk ..)

end

section
variable {L : LForm Q}

theorem dist_restrict {i : Mor P Q} (hi : i.Monic) (x y : Cell L) :
    dist (restrict hi x) (restrict hi y) ≤ dist x y := by
  refine le_trans ((CForm.lip_restrict hi).dist (val_restrict ..) (val_restrict ..)) ?_
  simp

@[fun_prop] theorem continuous_restrict {i : Mor P Q} (hi : i.Monic) : Continuous (restrict (L := L) hi) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  simpa using dist_restrict (L := L) hi

theorem restrict_shift {i : Mor P Q} (hi : i.Monic) (x : Cell L) (t : ℝ) :
    restrict hi (BT.shift x t) = BT.shift (restrict hi x) t :=
  EBT.Cell.ext (CForm.restrict_eshift ..)

end

section
variable {L : LForm P}

theorem dist_project {p : Mor P Q} (hp : p.Epic) (x y : Cell L) :
    dist (project hp x) (project hp y) ≤ dist x y := by
  refine le_trans ((CForm.lip_project hp).dist (val_project ..) (val_project ..)) ?_
  simp

@[fun_prop] theorem continuous_project {p : Mor P Q} (hp : p.Epic) : Continuous (project (L := L) hp) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  simpa using dist_project (L := L) hp

theorem project_shift {p : Mor P Q} (hp : p.Epic) (x : Cell L) (t : ℝ) :
    project hp (BT.shift x t) = BT.shift (project hp x) t :=
  EBT.Cell.ext (CForm.project_eshift ..)

end

section
variable {L : LForm P}

theorem dist_reframe (e : IsoA P Q) (x y : Cell L) :
    dist (reframe e x) (reframe e y) ≤ dist x y := by
  refine le_trans ((CForm.lip_reframe e).dist (val_reframe ..) (val_reframe ..)) ?_
  simp

@[fun_prop] theorem continuous_reframe (e : IsoA P Q) : Continuous (reframe (L := L) e) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  simpa using dist_reframe (L := L) e

theorem reframe_shift (e : IsoA P Q) (x : Cell L) (t : ℝ) :
    reframe e (BT.shift x t) = BT.shift (reframe e x) t :=
  EBT.Cell.ext (CForm.reframe_eshift ..)

end

variable {L : LForm P} {M : LForm Q}

def sum (x : Cell L) (y : Cell M) : Cell (LForm.sum L M) :=
  ⟨CForm.sum x.val y.val, by
    rw [← CForm.sum_mk]
    exact (CForm.lip_sum).same x.same y.same⟩

@[simp] theorem val_sum (x : Cell L) (y : Cell M) :
    (sum x y).val = CForm.sum x.val y.val := rfl

@[simp] theorem sum_zero : sum (0 : Cell L) (0 : Cell M) = 0 :=
  EBT.Cell.ext (CForm.sum_mk ..)

def push (f : Mor P Q) (x : Cell L) (y : Cell M) : Cell (LForm.push f L M) :=
  ⟨CForm.push f x.val y.val, by
    rw [← CForm.push_mk]
    exact (CForm.lip_push f).same x.same y.same⟩

@[simp] theorem val_push (f : Mor P Q) (x : Cell L) (y : Cell M) :
    (push f x y).val = CForm.push f x.val y.val := rfl

@[simp] theorem push_zero (f : Mor P Q) : push f (0 : Cell L) (0 : Cell M) = 0 :=
  EBT.Cell.ext (CForm.push_mk ..)

def pull (f : Mor P Q) (x : Cell L) (y : Cell M) : Cell (LForm.pull f L M) :=
  ⟨CForm.pull f x.val y.val, by
    rw [← CForm.pull_mk]
    exact (CForm.lip_pull f).same x.same y.same⟩

@[simp] theorem val_pull (f : Mor P Q) (x : Cell L) (y : Cell M) :
    (pull f x y).val = CForm.pull f x.val y.val := rfl

@[simp] theorem pull_zero (f : Mor P Q) : pull f (0 : Cell L) (0 : Cell M) = 0 :=
  EBT.Cell.ext (CForm.pull_mk ..)

theorem dist_sum (x x' : Cell L) (y y' : Cell M) :
    dist (sum x y) (sum x' y') ≤ dist x x' + dist y y' :=
  (CForm.lip_sum).dist rfl rfl

@[fun_prop] theorem continuous_sum {X : Type*} [TopologicalSpace X]
    {x : X → Cell L} {y : X → Cell M} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t ↦ sum (x t) (y t)) := by
  have h : UniformContinuous₂ (sum (L := L) (M := M)) := by
    apply EBT.uniform_two
    intro _ _ _ _
    simp_rw [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (dist_sum ..)
  exact h.continuous.comp (hx.prodMk hy)

theorem sum_shift (x : Cell L) (y : Cell M) (t : ℝ) :
    sum (BT.shift x t) (BT.shift y t) = BT.shift (sum x y) t :=
  EBT.Cell.ext (CForm.sum_eshift ..)

theorem dist_push (f : Mor P Q) (x x' : Cell L) (y y' : Cell M) :
    dist (push f x y) (push f x' y') ≤ dist x x' + dist y y' :=
  (CForm.lip_push f).dist rfl rfl

@[fun_prop] theorem continuous_push (f : Mor P Q) {X : Type*} [TopologicalSpace X]
    {x : X → Cell L} {y : X → Cell M} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t ↦ push f (x t) (y t)) := by
  have h : UniformContinuous₂ (push (L := L) (M := M) f) := by
    apply EBT.uniform_two
    intro _ _ _ _
    simp_rw [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (dist_push ..)
  exact h.continuous.comp (hx.prodMk hy)

theorem push_shift (f : Mor P Q) (x : Cell L) (y : Cell M) (t : ℝ) :
    push f (BT.shift x t) (BT.shift y t) = BT.shift (push f x y) t :=
  EBT.Cell.ext (CForm.push_eshift ..)

theorem dist_pull (f : Mor P Q) (x x' : Cell L) (y y' : Cell M) :
    dist (pull f x y) (pull f x' y') ≤ dist x x' + dist y y' :=
  (CForm.lip_pull f).dist rfl rfl

@[fun_prop] theorem continuous_pull (f : Mor P Q) {X : Type*} [TopologicalSpace X]
    {x : X → Cell L} {y : X → Cell M} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t ↦ pull f (x t) (y t)) := by
  have h : UniformContinuous₂ (pull (L := L) (M := M) f) := by
    apply EBT.uniform_two
    intro _ _ _ _
    simp_rw [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (dist_pull ..)
  exact h.continuous.comp (hx.prodMk hy)

theorem pull_shift (f : Mor P Q) (x : Cell L) (y : Cell M) (t : ℝ) :
    pull f (BT.shift x t) (BT.shift y t) = BT.shift (pull f x y) t :=
  EBT.Cell.ext (CForm.pull_eshift ..)

@[simp] theorem gap_reframe (e : IsoA P Q) (x y : Cell L) :
    gap (reframe e x) (reframe e y) = gap x y := by
  rw [EBT.Cell.gap_eq, val_reframe, val_reframe, CForm.egap_reframe, EBT.Cell.gap_eq]

theorem isometry_reframe (e : IsoA P Q) : Isometry (reframe (L := L) e) := by
  refine Isometry.of_dist_eq (fun x y ↦ ?_)
  simp [dist_eq_d₂, d₂, ← reframe_shift]

theorem gap_sum (x x' : Cell L) (y y' : Cell M) :
    gap (sum x y) (sum x' y') = gap x x' + gap y y' := by
  simp only [EBT.Cell.gap_eq, val_sum, CForm.egap_sum]
  exact ENNReal.toReal_add (EBT.Cell.finite _ _) (EBT.Cell.finite _ _)

theorem gap_restrict_project {i : Mor P Q} {p : Mor Q R} (h : ShortExactA i p)
    {x y : Cell M} (k : y ≤ x) :
    gap x y = gap (restrict h.monic x) (restrict h.monic y) +
      gap (project h.epic x) (project h.epic y) := by
  simp only [EBT.Cell.gap_eq]
  rw [← ENNReal.toReal_add (EBT.Cell.finite _ _) (EBT.Cell.finite _ _),
    CForm.egap_restrict_project h (EBT.Cell.val_le.mpr k)]
  rfl

theorem mono_restrict {i : Mor P Q} (hi : i.Monic) : Monotone (restrict (L := M) hi) :=
  fun _ _ h ↦ CForm.mono_restrict hi (EBT.Cell.val_le.mpr h)

theorem mono_project {p : Mor P Q} (hp : p.Epic) : Monotone (project (L := L) hp) :=
  fun _ _ h ↦ CForm.mono_project hp (EBT.Cell.val_le.mpr h)

theorem rk_restrict_project {i : Mor P Q} {p : Mor Q R} (h : ShortExactA i p) (x : Cell M) :
    rk x = rk (restrict h.monic x) + rk (project h.epic x) := by
  have aux {x y : Cell M} (k : y ≤ x) :
      rk x - rk y = rk (restrict h.monic x) - rk (restrict h.monic y) +
        (rk (project h.epic x) - rk (project h.epic y)) := by
    simpa only [gap, inf_eq_right.mpr k, inf_eq_right.mpr (mono_restrict h.monic k),
      inf_eq_right.mpr (mono_project h.epic k)] using gap_restrict_project h k
  have e := aux (show x ⊓ 0 ≤ 0 from inf_le_right)
  simp only [restrict_zero, project_zero, EBT.Cell.rk_zero] at e
  linarith [aux (show x ⊓ 0 ≤ x from inf_le_left)]

end LForm.Cell
end OAI.NumberTheory.Langlands

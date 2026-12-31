module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalRaw
public import OAI.NumberTheory.Langlands.LMS.RevalueAPI
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp

/-!
# System associated to a state
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v : R.Place}

open MeasureTheory

/-- A dense realization of the system for a state. -/
structure StateModel (v : R.Place) (f : R.C → ℝ) where
  system : LMS R.B
  hom : v.raw.Hom system
  value : ∀ {A : Row R.B} (x : v.Lat A.bdl), Ranked.rk (hom x.inRaw) = stateValue f x / A.dim
  dense : ∀ A, DenseRange (hom.toFun : v.raw A → system A)

variable {f : R.C → ℝ}

private theorem int {A : Row R.B} (u : v.raw A → ℝ) (hu : Monotone u) (x y : v.raw A) :
    IntegrableOn (fun r => u y - u (y ⊓ BT.shift x r)) (Set.Ici 0) := by
  obtain ⟨t, ht⟩ : ∃ t, y ≤ BT.shift x t :=
    let ⟨_, t, _, ht⟩ := x.val.near_pair y.val
    ⟨t, ht⟩
  have hm : Antitone fun r => u y - u (y ⊓ BT.shift x r) :=
    fun _ _ h => sub_le_sub_left (hu (inf_le_inf_left y (shift_mono le_rfl h))) _
  apply IntegrableOn.mono_set (t := Set.Icc 0 t ∪ Set.Ici t)
  · refine ((hm.antitoneOn _).integrableOn_isCompact isCompact_Icc).union ?_
    apply (integrableOn_zero ..).congr_fun _ measurableSet_Ici
    intro r hr
    simp [inf_eq_left.mpr (ht.trans (shift_mono le_rfl hr))]
  · intro r hr
    exact (le_total t r).symm.imp (fun h => ⟨hr, h⟩) id

variable [LMS.RevalueAPI.{0}]

theorem IsState.exists_model (hf : v.IsState f) : Nonempty (v.StateModel f) := by
  let u {A} (x : v.raw A) := stateValue f x.val / A.dim
  have hm (A) : Monotone (u (A := A)) :=
    fun x y h => div_le_div_of_nonneg_right (hf.value_mono h) A.dim_pos.le
  have ht (A) (x : v.raw A) : A.dim * u x = stateValue f x.val :=
    mul_div_cancel₀ _ A.dim_ne_zero
  refine (LMS.RevalueAPI.exists_hom v.raw u
    (fun {A _ _} h => hm A h) ?_ ?_ ?_ ?_ ?_ ?_ (fun {A} => int u (hm A))).elim fun S ⟨g, h, d⟩ =>
    ⟨S, g, fun x => h x.inRaw, d⟩
  · intro A x y
    apply mul_left_cancel₀ A.dim_ne_zero
    rw [mul_add, mul_add, ht, ht, ht, ht]
    exact hf.value_modular x.val y.val
  · intro A
    change stateValue f (0 : v.Lat A.bdl) / _ = 0
    simp
  · intro A x r
    apply mul_left_cancel₀ A.dim_ne_zero
    rw [mul_add, ht, ht]
    exact hf.value_shift x.val r
  · intro A B e x
    apply mul_left_cancel₀ B.dim_ne_zero
    rw [ht, ← e.dim_eq, ht]
    exact hf.value_act e.toIsoA x.val
  · intro A B k x y
    rw [ht, ht, ht]
    exact hf.value_bip x.val y.val
  · intro A B x y
    apply mul_left_cancel₀ (A * B).dim_ne_zero
    rw [ht]
    refine (hf.value_tensor x.val y.val).trans ?_
    rw [← ht, ← ht, Row.rank_bdl, Row.rank_bdl, Row.dim_mul]
    ring

def IsState.model (hf : v.IsState f) : v.StateModel f := hf.exists_model.some

namespace Eval

variable (e : v.Eval) {A B : Row R.B}

/-- Completed local system for an evaluation. -/
def system : LMS R.B := e.isState.model.system

def hom : v.raw.Hom e.system := e.isState.model.hom

theorem denseRange_hom (A) : DenseRange (e.hom.toFun : v.raw A → _) := e.isState.model.dense A

/-- The point of the evaluation system given by a lattice. -/
def pt (x : v.Lat A.bdl) : e.system A := e.hom x.inRaw

theorem denseRange_pt (A) : DenseRange (e.pt (A := A)) := by
  refine Dense.mono ?_ (e.denseRange_hom A)
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := Lat.bijective_inRaw.2 x
  exact ⟨y, rfl⟩

theorem rank_pt (x : v.Lat A.bdl) : Ranked.rk (e.pt x) = e.value x / A.dim :=
  e.isState.model.value _

@[simp] theorem pt_zero : e.pt (0 : v.Lat A.bdl) = 0 := e.hom.map_zero A

theorem pt_mono : Monotone (e.pt (A := A)) :=
  fun _ _ h => e.hom.monotone A ((Lat.inRaw_le ..).mpr h)

variable (x x' : v.Lat A.bdl) (y : v.Lat B.bdl)

theorem pt_sup : e.pt (x ⊔ x') = e.pt x ⊔ e.pt x' :=
  e.hom.map_sup x.inRaw x'.inRaw

theorem pt_inf : e.pt (x ⊓ x') = e.pt x ⊓ e.pt x' :=
  e.hom.map_inf x.inRaw x'.inRaw

theorem pt_shift (t : ℝ) : e.pt (BT.shift x t) = BT.shift (e.pt x) t :=
  e.hom.map_shift x.inRaw t

theorem pt_scalarLat (t : ℝ) : e.pt (v.scalarLat A.bdl t) = BT.shift 0 t := by
  rw [Lat.scalarLat_eq, pt_shift, pt_zero]

theorem act_pt (i : A.Iso B) :
    e.system.act i (e.pt x) = e.pt (Lat.act (B := B.obj) i.toIsoA x) :=
  (e.hom.map_act i x.inRaw).symm

theorem sum_pt (h : A.Same B) :
    e.system.sum h (e.pt x) (e.pt y) = e.pt (x.bip y) :=
  (e.hom.map_sum h x.inRaw y.inRaw).symm

theorem mul_pt : e.system.mul (e.pt x) (e.pt y) = e.pt (x.tensor y) :=
  (e.hom.map_mul x.inRaw y.inRaw).symm

end Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

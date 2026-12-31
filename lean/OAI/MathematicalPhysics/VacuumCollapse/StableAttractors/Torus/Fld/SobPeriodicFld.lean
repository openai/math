module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Bundled continuous Sobolev fields on a torus

The bundled version of `Torus.Has` and some continuous linear operators.
A Banach space for `s > d/2` and complete target.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

/-- Continuous periodic fields, with the norm via Sobolev regularity
of scalar projections (`hnorm`). A separate type to avoid inheriting
the function-space topology. -/
structure Fld (d : ℕ) (s : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : X d → E
  has : Has s val

namespace Fld

variable {d : ℕ} {s : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : CoeFun (Fld d s E) (fun _ => X d → E) := ⟨val⟩

theorem val_injective : Function.Injective (val (d := d) (s := s) (E := E)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

@[ext] theorem ext {u v : Fld d s E} (h : ∀ x, u x = v x) : u = v :=
  val_injective (funext h)

variable (d s E) in
def carrier : Submodule ℝ (X d → E) where
  carrier := {f | Has s f}
  zero_mem' := has_zero _
  add_mem' := Has.add
  smul_mem' c _ h := Has.smul h c

instance : Zero (Fld d s E) := ⟨⟨0, (carrier d s E).zero_mem⟩⟩
instance : Add (Fld d s E) := ⟨fun u v => ⟨_, (carrier d s E).add_mem u.has v.has⟩⟩
instance : Neg (Fld d s E) := ⟨fun u => ⟨_, (carrier d s E).neg_mem u.has⟩⟩
instance : Sub (Fld d s E) := ⟨fun u v => ⟨_, (carrier d s E).sub_mem u.has v.has⟩⟩
instance : SMul ℕ (Fld d s E) := ⟨fun c u => ⟨_, (carrier d s E).nsmul_mem u.has c⟩⟩
instance : SMul ℤ (Fld d s E) :=
  ⟨fun c u => ⟨_, (carrier d s E).toAddSubgroup.zsmul_mem u.has c⟩⟩
instance : SMul ℝ (Fld d s E) := ⟨fun c u => ⟨_, (carrier d s E).smul_mem c u.has⟩⟩

instance : AddCommGroup (Fld d s E) :=
  val_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (Fld d s E) :=
  val_injective.module ℝ
    (⟨⟨val, rfl⟩, fun _ _ => rfl⟩ : Fld d s E →+ (X d → E)) (fun _ _ => rfl)

theorem val_zero : (0 : Fld d s E).val = 0 := rfl
theorem val_add (u v : Fld d s E) : (u + v).val = u.val + v.val := rfl
theorem val_neg (u : Fld d s E) : (-u).val = -u.val := rfl
theorem val_sub (u v : Fld d s E) : (u - v).val = u.val - v.val := rfl
theorem val_smul (c : ℝ) (u : Fld d s E) : (c • u).val = c • u.val := rfl

def valLinear : Fld d s E →ₗ[ℝ] (X d → E) where
  toFun := val
  map_add' := val_add
  map_smul' := val_smul

instance : NormedAddCommGroup (Fld d s E) := AddGroupNorm.toNormedAddCommGroup {
  toFun u := hnorm s u
  map_zero' := hnorm_zero _
  add_le' u v := u.has.hnorm_add_le v.has
  neg' u := u.has.hnorm_neg
  eq_zero_of_map_eq_zero' u h := val_injective (u.has.hnorm_eq_zero.mp h)
}

instance : NormedSpace ℝ (Fld d s E) where
  norm_smul_le c u := le_of_eq (u.has.hnorm_smul c)

theorem norm_def (u : Fld d s E) : ‖u‖ = hnorm s u := rfl

theorem bd (u : Fld d s E) : Bd s u ‖u‖ := ⟨u.has, le_rfl⟩

theorem bd_iff (u : Fld d s E) (r : ℝ) : Bd s u r ↔ ‖u‖ ≤ r :=
  ⟨fun h => h.2, fun h => ⟨u.has, h⟩⟩

@[simp] theorem zero_apply (x : X d) : (0 : Fld d s E) x = 0 := rfl

@[simp] theorem add_apply (u v : Fld d s E) (x : X d) : (u + v) x = u x + v x := rfl

@[simp] theorem neg_apply (u : Fld d s E) (x : X d) : (-u) x = -u x := rfl

@[simp] theorem sub_apply (u v : Fld d s E) (x : X d) : (u - v) x = u x - v x := rfl

@[simp] theorem smul_apply (c : ℝ) (u : Fld d s E) (x : X d) : (c • u) x = c • u x := rfl

theorem val_sum {α : Type*} (a : Finset α) (u : α → Fld d s E) :
    (∑ i ∈ a, u i).val = ∑ i ∈ a, (u i).val :=
  map_sum valLinear u a

@[simp] theorem sum_apply {α : Type*} (a : Finset α) (u : α → Fld d s E) (x : X d) :
    (∑ i ∈ a, u i) x = ∑ i ∈ a, u i x := by rw [val_sum, Finset.sum_apply]

open Classical in
/-- Bundle the given field if possible, with zero fallback. -/
def bundle (s : ℝ) (f : X d → E) : Fld d s E :=
  if h : Has s f then ⟨f, h⟩ else 0

theorem val_bundle {f : X d → E} (h : Has s f) : (bundle s f).val = f := by
  rw [bundle, dite_eq_left h]

theorem bundle_val (u : Fld d s E) : bundle s u = u :=
  val_injective (val_bundle u.has)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise superposition if possible. -/
def post (f : E → F) (u : Fld d s E) : Fld d s F := bundle s (f ∘ u)

theorem val_post {f : E → F} {u : Fld d s E} (h : Has s (f ∘ u)) :
    (post f u).val = f ∘ u :=
  val_bundle h

open Filter Topology

theorem complete (hs : d / 2 < s) [CompleteSpace E] : CompleteSpace (Fld d s E) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  rw [Metric.cauchySeq_iff] at hu
  simp_rw [dist_eq_norm_sub] at hu
  obtain ⟨f, hf, h⟩ := torus_complete hs (fun i => (u i).has) hu
  refine ⟨⟨f, hf⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_norm_sub]
  exact h

instance [Fact (d / 2 < s)] [CompleteSpace E] : CompleteSpace (Fld d s E) :=
  complete Fact.out

variable {t : ℝ}

/-- Same field in lower regularity. -/
def lower (h : t ≤ s) : Fld d s E →L[ℝ] Fld d t E :=
  LinearMap.mkContinuous {
    toFun u := ⟨u, u.has.lower h⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } 1 (fun u => by rw [one_mul]; exact (u.bd.lower h).le)

@[simp] theorem val_lower (h : t ≤ s) (u : Fld d s E) :
    (lower h u).val = u.val := rfl

theorem norm_lower_le (h : t ≤ s) (u : Fld d s E) : ‖lower h u‖ ≤ ‖u‖ :=
  (u.bd.lower h).le

/-- Evaluation functional. -/
def eval (hs : d / 2 < s) (x : X d) : Fld d s E →L[ℝ] E :=
  LinearMap.mkContinuous {
    toFun u := u x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } _ (fun u => u.bd.eval hs x)

@[simp] theorem eval_apply (hs : d / 2 < s) (x : X d) (u : Fld d s E) :
    eval hs x u = u x := rfl

theorem norm_apply_le (hs : d / 2 < s) (u : Fld d s E) (x : X d) :
    ‖u x‖ ≤ embedCost d 0 s * ‖u‖ :=
  u.bd.eval hs x

theorem norm_eval_le (hs : d / 2 < s) (x : X d) :
    ‖eval (E := E) hs x‖ ≤ embedCost d 0 s :=
  ContinuousLinearMap.opNorm_le_bound _ (embedCost_nonneg ..) fun u => u.norm_apply_le hs x

variable (d s) in
/-- Constant field. -/
def const : E →L[ℝ] Fld d s E :=
  LinearMap.mkContinuous {
    toFun a := ⟨_, (bd_const s a).has⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } 1 (fun a => by rw [one_mul]; exact (bd_const s a).le)

@[simp] theorem val_const (a : E) : (const d s a).val = fun _ => a := rfl

/-- Pointwise action of a continuous linear map. -/
def map (L : E →L[ℝ] F) : Fld d s E →L[ℝ] Fld d s F :=
  LinearMap.mkContinuous {
    toFun u := ⟨_, u.has.clm L⟩
    map_add' _ _ := ext fun _ => map_add L _ _
    map_smul' c _ := ext fun _ => map_smul L c _
  } ‖L‖ (fun u => (u.bd.clm L).le)

@[simp] theorem val_map (L : E →L[ℝ] F) (u : Fld d s E) :
    (map L u).val = fun x => L (u x) := rfl

theorem norm_map_le (L : E →L[ℝ] F) :
    ‖map (d := d) (s := s) L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => (u.bd.clm L).le

/-- Same operator with a definitionally specified value formula. -/
def recast (L : E →L[ℝ] Fld d s F) (f : E → X d → F)
    (h : ∀ a x, L a x = f a x) : E →L[ℝ] Fld d s F :=
  L.copy (fun a => ⟨f a, funext (h a) ▸ (L a).has⟩) (funext fun a => ext fun x => (h a x).symm)

/-- Pair two fields. -/
def pair : Fld d s E × Fld d s F →L[ℝ] Fld d s (E × F) :=
  recast ((map (.inl ℝ E F)).coprod (map (.inr ℝ E F)))
    (fun u x => (u.1 x, u.2 x))
    (fun _ _ => Prod.ext (add_zero _) (zero_add _))

@[simp] theorem val_pair (u : Fld d s E × Fld d s F) :
    (pair u).val = fun x => (u.1 x, u.2 x) := rfl

variable {ι : Type} [Fintype ι]

/-- Bundle a finite family of fields. -/
def pi : (ι → Fld d s E) →L[ℝ] Fld d s (ι → E) := by
  classical
  refine recast (∑ i : ι, (map (.single ℝ (fun _ => E) i)).comp (.proj i))
    (fun u x i => u i x) ?_
  intro u x
  rw [_root_.sum_apply, sum_apply]
  exact Finset.univ_sum_single (fun i => u i x)

@[simp] theorem val_pi (u : ι → Fld d s E) :
    (pi u).val = fun x i => u i x := rfl

variable [FiniteDimensional ℝ E]

theorem contDiff {k : ℕ} (u : Fld d s E) (hs : d / 2 + k < s) :
    ContDiff ℝ k u :=
  u.has.contDiff hs

/-- Coordinate derivative (target level may be lowered). -/
def partialOp (hs : d / 2 + 1 < s) (ht : t ≤ s - 1) (i : Fin d) :
    Fld d s E →L[ℝ] Fld d t E :=
  LinearMap.mkContinuous {
    toFun u := ⟨_, (u.has.pd hs i).lower ht⟩
    map_add' u v := by
      have diff (w : Fld d s E) :=
        (w.contDiff (k := 1) (by simpa using hs)).differentiable (by simp)
      exact ext fun x => pd_add i (diff u x) (diff v x)
    map_smul' c u := by
      refine ext fun x => ?_
      change pd i (c • u.val) x = _
      rw [pd, fderiv_const_smul_field]
      rfl
  } 1 (fun u => by rw [one_mul]; exact ((u.bd.pd hs i).lower ht).le)

@[simp] theorem val_partialOp (hs : d / 2 + 1 < s) (ht : t ≤ s - 1) (i : Fin d)
    (u : Fld d s E) : (partialOp hs ht i u).val = pd i u := rfl

end Fld

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

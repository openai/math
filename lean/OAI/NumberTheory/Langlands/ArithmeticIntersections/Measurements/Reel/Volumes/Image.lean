module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Cut
public import OAI.NumberTheory.Langlands.Digit.DA.Cyclic
public import OAI.ArithmeticGeometry.Langlands.RectangleRegularity
public import Mathlib.LinearAlgebra.Isomorphisms
import OAI.ArithmeticGeometry.Langlands.BoxSmallModules
import OAI.NumberTheory.Langlands.Digit.LocBasic

/-!
# The joint length as continuous extension from joint image lengths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Volumes

open ArithmeticGeometry.Langlands

open Digit Reading

variable {p : ℕ} [Fact p.Prime]
local notation "R" => AinfC p

variable (p)

def reduce (k : ℕ) (q : ℚ) :
    DA p (ZMod (p^k)) →ₗ[R] R ⧸ boxRect p k q :=
  ((DA.ofCoeff p k).ker.liftQ (boxRect p k q).mkQ fun a ha => by
    rw [LinearMap.mem_ker,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_of_dvd _ ((DA.ofCoeff_eq_zero ..).mp ha) (boxRect_pow p k q)).comp
    ((DA.ofCoeff p k).quotKerEquivOfSurjective (DA.ofCoeff_surjective p k)).symm.toLinearMap

lemma reduce_eq (k q a) :
    reduce p k q (DA.ofCoeff p k a) = (boxRect p k q).mkQ a := by
  rw [reduce,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

variable {p} {D I : Type} [AddCommGroup D]
variable (r : I → Row p D)

def map (q : I → ℚ) : DA p D →ₗ[R] (∀ i, R ⧸ boxRect p (r i).k (q i)) :=
  LinearMap.pi fun i => (reduce p (r i).k (q i)).comp (r i).f

variable [Finite D] [Finite I]

lemma small (q) : BoxSmall p (map r q).range :=
  (BoxSmall.pi fun _ => boxSmall_rect ..).range _

def volume (u : I → ℝ) :=
  boxOut p ⊤ (balls (fun i => (r i).reading) u)

lemma continuous : Continuous (volume r) :=
  let C : Capacity p (D → R) := ⟨boxOut p ⊤,{⊤},by simp [DirectedOn]⟩
  C.continuous_balls (fun i => (r i).valid_reading)

omit [Finite I] in
theorem volume_rat (q : I → ℚ) :
    volume r (fun i => q i * Real.log p) = boxLen p (map r q).range := by
  classical
  have sur : Function.Surjective (combine p (DA.ι p : D →+ DA p D)) := by
    intro x
    induction x using DA.induction_on with
    | smul a d => exact ⟨Pi.single d a,by simp⟩
    | add x y hx hy =>
      obtain ⟨z,rfl⟩ := hx
      obtain ⟨w,rfl⟩ := hy
      exact ⟨z+w,map_add _ _ _⟩
  rw [volume,boxLen_range,← boxOut_comap_surjective _ sur ⊤ (map r q).ker,Submodule.comap_top]
  refine congrArg _ (Submodule.ext fun z => ?_)
  rw [balls,Submodule.mem_iInf,Submodule.mem_comap,LinearMap.mem_ker,funext_iff]
  refine forall_congr' fun i => ?_
  rw [Row.mem_reading,locMap_inc,map,LinearMap.pi_apply,LinearMap.comp_apply,Pi.zero_apply]
  obtain ⟨a,e⟩ := DA.ofCoeff_surjective _ _ ((r i).f (combine p (DA.ι p) z))
  rw [← e,cyclic_ball,slice_digit,reduce_eq,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

omit [Finite I] in
lemma mono {J : Type} (s : J → Row p D) (u : I → ℝ) (v : J → ℝ)
    (h : ∀ i, ∃ j, r i = s j ∧ u i ≤ v j) :
    volume r u ≤ volume s v := by
  refine boxOut_mono le_rfl (le_iInf fun i => ?_)
  obtain ⟨j,eq,hj⟩ := h i
  dsimp only
  rw [eq]
  exact iInf_le_of_le j ((s j).valid_reading.anti hj)

lemma fin (u : I → ℝ) : volume r u ≠ ⊤ := by
  choose q h using fun i => exists_rat_gt (u i / Real.log p)
  refine ne_of_lt ((mono r r u (fun i => q i * Real.log p) fun i =>
    ⟨i,rfl,((div_lt_iff₀ (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt))).mp
      (h i)).le⟩).trans_lt ?_)
  rw [volume_rat]
  exact lt_top_iff_ne_top.mpr (small r q).len_ne_top

variable (C : Cut p D) (q : Plane)

lemma fee_eq (s : Finset C.I) :
    C.fee s q = volume (fun i : s => C.r i) (fun i => C.d i q) := rfl

lemma le_length (u : I → ℝ)
    (h : ∀ i, ∃ j, r i = C.r j ∧ u i ≤ C.d j q) :
    volume r u ≤ C.length q := by
  choose j hj using h
  let s := (Set.finite_range j).toFinset
  refine le_iSup_of_le s ?_
  rw [fee_eq]
  exact mono _ _ _ _ fun i => ⟨⟨j i,by simp [s]⟩,hj i⟩

theorem length_eq (u : I → ℝ)
    (h : ∀ i, ∃ j, r i = C.r j ∧ u i ≤ C.d j q)
    (k : ∀ j, ∃ i, C.r j = r i ∧ C.d j q ≤ u i) :
    C.length q = volume r u := by
  refine le_antisymm (iSup_le fun s => ?_) (le_length _ _ _ _ h)
  rw [fee_eq]
  exact mono _ _ _ _ fun i => k i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Volumes

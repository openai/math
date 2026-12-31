module

public import OAI.AlgebraicGeometry.Langlands.BerkovichSpectra
public import Mathlib.Analysis.Normed.Field.Ultra

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Completed residue fields

Construction by completion of the field of fractions of the residue domain.
The implementation is hidden; use the density lemma and universal property.
-/

public section
noncomputable section

open Set Topology

namespace OAI.AlgebraicGeometry.Langlands.Analyt

universe u

variable {K : Type*} [NontriviallyNormedField K] {A : Type u} [CommRing A] [Algebra K A]
variable (x : Analyt K A)

structure ResidueModel where
  carrier : Type u
  [field : NontriviallyNormedField carrier]
  [complete : CompleteSpace carrier]
  [alg : NormedAlgebra K carrier]
  val : A →ₐ[K] carrier
  norm_val (a : A) : ‖val a‖ = x a
  dense : Dense {z | ∃ a b, x b ≠ 0 ∧ val a / val b = z}

private theorem abs_exists {F : Type*} [Field F] (f : A →+* F)
    (hf : ∀ a, f a = 0 ↔ x a = 0)
    (hs : ∀ z : F, ∃ a b, x b ≠ 0 ∧ f a / f b = z) :
    ∃ v : AbsoluteValue F ℝ, ∀ a, v (f a) = x a := by
  choose n d hd hn using (fun z => hs z)
  let g (z : F) := x (n z) / x (d z)
  have he (a b) (h : f a = f b) : x a = x b := by
    apply sub_eq_zero.mp
    rw [← abs_nonpos_iff]
    refine (abs_sub_map_le_sub x a b).trans ?_
    rw [← (hf _).mp (show f (a - b) = 0 by rw [map_sub, h, sub_self])]
  have hg (a b : A) (hb : x b ≠ 0) : g (f a / f b) = x a / x b := by
    dsimp only [g]
    rw [ div_eq_div_iff (hd _) hb, ← map_mul, ← map_mul]
    apply he
    rw [map_mul, map_mul, ← div_eq_div_iff ((hf _).not.mpr (hd _)) ((hf _).not.mpr hb)]
    exact hn _
  refine ⟨{ toFun := g
            map_mul' := ?_
            nonneg' := ?_
            eq_zero' := ?_
            add_le' := ?_ }, ?_⟩
  · intro z w
    obtain ⟨a,b,hb,rfl⟩ := hs z
    obtain ⟨c,e,he,rfl⟩ := hs w
    rw [hg _ _ hb, hg _ _ he, div_mul_div_comm, div_mul_div_comm, ← map_mul, ← map_mul,
      hg _ _ (by rw [map_mul]; exact mul_ne_zero hb he), map_mul, map_mul]
  · exact fun z => div_nonneg (apply_nonneg x _) (apply_nonneg x _)
  · intro z
    obtain ⟨a,b,hb,rfl⟩ := hs z
    rw [hg _ _ hb, div_eq_zero_iff, div_eq_zero_iff, hf, hf]
  · intro z w
    obtain ⟨a,b,hb,rfl⟩ := hs z
    obtain ⟨c,e,he,rfl⟩ := hs w
    rw [hg _ _ hb, hg _ _ he, div_add_div _ _ ((hf _).not.mpr hb) ((hf _).not.mpr he),
      div_add_div _ _ hb he, ← map_mul, ← map_mul, ← map_mul, ← map_add,
      hg _ _ (by rw [map_mul]; exact mul_ne_zero hb he), ← map_mul, ← map_mul, ← map_mul]
    exact div_le_div_of_nonneg_right (map_add_le_add x _ _) (apply_nonneg x _)
  · intro a
    change g _ = _
    simpa using hg a 1 (by simp)


open UniformSpace Completion

private theorem model_of_field {F : Type u} [Field F] (f : A →+* F)
    (hf : ∀ a, f a = 0 ↔ x a = 0)
    (hs : ∀ z : F, ∃ a b, x b ≠ 0 ∧ f a / f b = z) :
    Nonempty x.ResidueModel := by
  obtain ⟨v, hv⟩ := x.abs_exists f hf hs
  let := v.toNormedField
  let g : A →+* Completion F := coeRingHom.comp f
  have hg (a) : ‖g a‖ = x a := (norm_coe (f a)).trans (hv a)
  let := (g.comp (algebraMap K A)).toAlgebra
  have eq (a : K) : ‖algebraMap K (Completion F) a‖ = ‖a‖ :=
    (hg (algebraMap K A a)).trans (x.apply_algebraMap a)
  let : NontriviallyNormedField (Completion F) :=
    ⟨by obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
        exact ⟨_, (eq a).symm ▸ ha⟩⟩
  let : NormedAlgebra K (Completion F) :=
    ⟨fun a z => by rw [Algebra.smul_def, norm_mul, eq]⟩
  refine ⟨{ carrier := Completion F
            val := { g with commutes' := fun _ => rfl }
            norm_val := hg
            dense := denseRange_coe.mono ?_ }⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨a,b,hb,rfl⟩ := hs z
  exact ⟨a,b,hb,(map_div₀ coeRingHom (f a) (f b)).symm⟩

private theorem existsModel : Nonempty x.ResidueModel := by
  let I : Ideal A :=
    { carrier := {a | x a = 0}
      add_mem' := fun {a b} ha hb =>
        le_antisymm ((map_add_le_add x _ _).trans (by rw [show x a = 0 from ha,
          show x b = 0 from hb, add_zero])) (apply_nonneg x _)
      zero_mem' := map_zero x
      smul_mem' := fun a b hb => show x (a * b) = 0 by rw [map_mul, show x b = 0 from hb, mul_zero] }
  have : I.IsPrime :=
    ⟨I.ne_top_iff_one.mpr (show x 1 ≠ 0 by simp), fun {a b} h =>
      mul_eq_zero.mp (show x a * x b = 0 by rw [← map_mul]; exact h)⟩
  let q := Ideal.Quotient.mk I
  have eq (a) : q a = 0 ↔ x a = 0 := Ideal.Quotient.eq_zero_iff_mem
  apply x.model_of_field ((algebraMap (A ⧸ I) (FractionRing (A ⧸ I))).comp q)
  · intro a
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), eq]
  · intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A ⧸ I) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, (eq _).not.mp (nonZeroDivisors.ne_zero hb), rfl⟩

def residueModel : x.ResidueModel := Classical.choice x.existsModel

@[expose] section

/-- The completed residue field. -/
def H : Type u := x.residueModel.carrier

instance : NontriviallyNormedField x.H := x.residueModel.field
instance : NormedAlgebra K x.H := x.residueModel.alg
instance : CompleteSpace x.H := x.residueModel.complete

instance [IsUltrametricDist K] : IsUltrametricDist x.H :=
  isUltrametricDist_iff_forall_norm_natCast_le_one.mpr fun n => by
    simpa [norm_algebraMap] using
      (show ‖algebraMap K x.H n‖ ≤ 1 by
        simpa only [norm_algebraMap, norm_one, mul_one] using
          IsUltrametricDist.norm_natCast_le_one K n)


def val : A →ₐ[K] x.H := x.residueModel.val

@[simp] lemma norm_val (a : A) : ‖x.val a‖ = x a := x.residueModel.norm_val a

lemma val_eq_zero (a : A) : x.val a = 0 ↔ x a = 0 := by rw [← x.norm_val, norm_eq_zero]

lemma dense_frac : Dense {z | ∃ a b, x b ≠ 0 ∧ x.val a / x.val b = z} := x.residueModel.dense

variable {L : Type*} [NormedField L] [Algebra K L]
  (f : A →ₐ[K] L) (hf : ∀ a, ‖f a‖ = x a)
include hf in
lemma exists_lift [CompleteSpace L] :
    ∃ g : x.H →ₐ[K] L, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ a, g (x.val a) = f a := by
  have hv {b} (hb : x b ≠ 0) : x.val b ≠ 0 := mt (x.val_eq_zero _).mp hb
  have he {b} (hb : x b ≠ 0) : f b ≠ 0 := by rwa [← hf, Ne, norm_eq_zero] at hb
  have hb {a b} (ha : x a ≠ 0) (hb : x b ≠ 0) : x (a*b) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero ha hb
  let S : Set (x.H × L) :=
    {z | ∃ a b, x b ≠ 0 ∧ (x.val a / x.val b, f a / f b) = z}
  have hS (a) : (x.val a, f a) ∈ S := ⟨a, 1, by simp⟩
  let R : Subalgebra K (x.H × L) :=
    { carrier := S
      algebraMap_mem' := fun a => by simpa using hS (algebraMap K A a)
      add_mem' := by
        rintro _ _ ⟨a,b,h,rfl⟩ ⟨c,d,k,rfl⟩
        refine ⟨a*d+b*c, b*d, hb h k, Prod.ext ?_ ?_⟩
        · simpa using (div_add_div (x.val a) (x.val c) (hv h) (hv k)).symm
        · simpa using (div_add_div (f a) (f c) (he h) (he k)).symm
      mul_mem' := by
        rintro _ _ ⟨a,b,h,rfl⟩ ⟨c,d,k,rfl⟩
        refine ⟨a*c, b*d, hb h k, ?_⟩
        simp [div_mul_div_comm] }
  let T := R.topologicalClosure
  let p := (AlgHom.fst ..).comp T.val
  let q := (AlgHom.snd ..).comp T.val
  have eq : closure S ⊆ {z | ‖z.2‖ = ‖z.1‖} := by
    refine closure_minimal ?_ (isClosed_eq (by fun_prop) (by fun_prop))
    rintro _ ⟨a,b,-,rfl⟩
    simp [hf, norm_div]
  have : IsClosed (T : Set (x.H × L)) := R.isClosed_topologicalClosure
  have : CompleteSpace T := this.completeSpace_coe
  have is : Isometry p := AddMonoidHomClass.isometry_of_norm p fun z => by
    have heq : ‖q z‖ = ‖p z‖ := eq z.prop
    change _ = max ‖p z‖ ‖q z‖
    rw [heq, max_self]
  have sur : Function.Surjective p := by
    have hd : DenseRange p := x.dense_frac.mono (by
      rintro _ ⟨a,b,h,rfl⟩
      exact ⟨⟨(_, f a / f b), subset_closure (s := S) ⟨a,b,h,rfl⟩⟩, rfl⟩)
    intro z
    have := hd z
    rwa [is.isClosedEmbedding.isClosed_range.closure_eq] at this
  let e := AlgEquiv.ofBijective p ⟨is.injective, sur⟩
  refine ⟨q.comp e.symm.toAlgHom, fun z => ?_, fun a => ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective z
    change ‖q (e.symm (e w))‖ = _
    rw [AlgEquiv.symm_apply_apply]
    exact eq w.prop
  · let w : T := ⟨_, subset_closure (hS a)⟩
    change q (e.symm (e w)) = q w
    rw [AlgEquiv.symm_apply_apply]

lemma H_ext (g g' : x.H →ₐ[K] L) (hg : Continuous g) (hg' : Continuous g')
    (h : ∀ a, g (x.val a) = g' (x.val a)) : g = g' := by
  apply DFunLike.coe_injective
  apply Continuous.ext_on x.dense_frac hg hg'
  rintro _ ⟨a,b,-,rfl⟩
  rw [map_div₀, map_div₀, h, h]

variable [CompleteSpace L]

/-- Lift to the completed residue field. -/
def lift : x.H →ₐ[K] L := (x.exists_lift f hf).choose

@[simp] lemma norm_lift (z : x.H) : ‖x.lift f hf z‖ = ‖z‖ :=
  (x.exists_lift f hf).choose_spec.1 z

@[simp] lemma lift_val (a : A) : x.lift f hf (x.val a) = f a :=
  (x.exists_lift f hf).choose_spec.2 a

lemma isometry_lift : Isometry (x.lift f hf) :=
  AddMonoidHomClass.isometry_of_norm _ (x.norm_lift f hf)

@[fun_prop] lemma continuous_lift : Continuous (x.lift f hf) :=
  (x.isometry_lift f hf).continuous

lemma isNonarchimedean [IsUltrametricDist K] : IsNonarchimedean x := by
  intro a b
  rw [← x.norm_val, ← x.norm_val, ← x.norm_val, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

end
end OAI.AlgebraicGeometry.Langlands.Analyt

@[expose] section

namespace OAI.AlgebraicGeometry.Langlands.Berk

variable (K : Type*) [NontriviallyNormedField K]
  {A : Type*} [SeminormedCommRing A] [NormedAlgebra K A] (x : Berk A)

/-- The completed residue field. -/
abbrev H := (x.analyt K).H

def val : A →ₐ[K] x.H K := (x.analyt K).val

@[simp] lemma norm_val (a : A) : ‖x.val K a‖ = x a := (x.analyt K).norm_val a

lemma val_eq_zero (a : A) : x.val K a = 0 ↔ x a = 0 := (x.analyt K).val_eq_zero a

lemma dense_frac : Dense {z | ∃ a b, x b ≠ 0 ∧ x.val K a / x.val K b = z} :=
  (x.analyt K).dense_frac

@[fun_prop] lemma continuous_val : Continuous (x.val K) := by
  suffices LipschitzWith 1 (x.val K) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simpa [dist_eq_norm_sub, ← map_sub] using x.le_norm (a - b)

include K in
lemma isNonarchimedean [IsUltrametricDist K] : IsNonarchimedean x :=
  (x.analyt K).isNonarchimedean

variable {K} {L : Type*} [NormedField L] [Algebra K L]

lemma H_ext (g g' : x.H K →ₐ[K] L) (hg : Continuous g) (hg' : Continuous g')
    (h : ∀ a, g (x.val K a) = g' (x.val K a)) : g = g' :=
  (x.analyt K).H_ext g g' hg hg' h

variable [CompleteSpace L] (f : A →ₐ[K] L) (hf : ∀ a, ‖f a‖ = x a)

/-- Lift to the completed residue field. -/
def lift : x.H K →ₐ[K] L := (x.analyt K).lift f hf

@[simp] lemma norm_lift (z : x.H K) : ‖x.lift f hf z‖ = ‖z‖ := (x.analyt K).norm_lift f hf z

@[simp] lemma lift_val (a : A) : x.lift f hf (x.val K a) = f a :=
  (x.analyt K).lift_val f hf a

lemma isometry_lift : Isometry (x.lift f hf) :=
  (x.analyt K).isometry_lift f hf

@[fun_prop] lemma continuous_lift : Continuous (x.lift f hf) :=
  (x.isometry_lift f hf).continuous

end OAI.AlgebraicGeometry.Langlands.Berk


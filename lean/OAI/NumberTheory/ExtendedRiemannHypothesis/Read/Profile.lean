module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Cvx

/-!
# Finite-read profiles

A profile is a nonnegative homogeneous PL function on the plane of momenta;
it specifies the directional depth requested in a read.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

/-- Profile for a finite read: nonnegative, positively homogeneous, piecewise linear. -/
structure Profile extends PL where
  homog : toPL.Homog
  nonneg : 0 ≤ toPL

namespace Profile

lemma toPL_injective : Function.Injective toPL := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

instance : FunLike Profile Plane ℝ where
  coe f := f.toPL
  coe_injective := DFunLike.coe_injective.comp toPL_injective

variable (f g : Profile) (p : Plane)

@[ext]
lemma ext {f g : Profile} (h : ∀ p, f p = g p) : f = g := DFunLike.ext _ _ h

lemma continuous : Continuous f := f.toPL.continuous

instance : ContinuousMapClass Profile Plane ℝ where
  map_continuous := continuous

@[simp] lemma toPL_apply : f.toPL p = f p := rfl
lemma apply_nonneg : 0 ≤ f p := f.nonneg p

@[simp]
lemma apply_zero : f 0 = 0 := f.homog.apply_zero

lemma apply_smul {a : ℝ} (ha : 0 ≤ a) (p : Plane) :
    f (a • p) = a * f p := f.homog _ ha _

instance : Zero Profile where
  zero := ⟨0, PL.homog_zero, le_rfl⟩

@[simp] lemma toPL_zero : (0 : Profile).toPL = 0 := rfl
@[simp] lemma zero_apply : (0 : Profile) p = 0 := rfl

instance : Max Profile where
  max f g := ⟨f.toPL ⊔ g.toPL, f.homog.sup g.homog, le_sup_of_le_left f.nonneg⟩

instance : Min Profile where
  min f g := ⟨f.toPL ⊓ g.toPL, f.homog.inf g.homog, le_inf f.nonneg g.nonneg⟩

instance : LE Profile := ⟨fun f g => ∀ p, f p ≤ g p⟩
instance : LT Profile := ⟨fun f g => f.toPL < g.toPL⟩

instance : DistribLattice Profile :=
  Function.Injective.distribLattice toPL toPL_injective
    Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

lemma le_def {f g : Profile} : f ≤ g ↔ ∀ p, f p ≤ g p := .rfl

lemma zero_le : 0 ≤ f := f.nonneg

instance : OrderBot Profile where
  bot := 0
  bot_le := zero_le

@[simp] lemma bot_eq_zero : (⊥ : Profile) = 0 := rfl
@[simp] lemma toPL_sup : (f ⊔ g).toPL = f.toPL ⊔ g.toPL := rfl
@[simp] lemma toPL_inf : (f ⊓ g).toPL = f.toPL ⊓ g.toPL := rfl
@[simp] lemma sup_apply : (f ⊔ g) p = max (f p) (g p) := rfl
@[simp] lemma inf_apply : (f ⊓ g) p = min (f p) (g p) := rfl

@[simp]
lemma finset_inf'_apply {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (F : ι → Profile) (p : Plane) :
    (s.inf' hs F) p = s.inf' hs (fun i => F i p) :=
  map_finset_inf' (⟨fun f => f p, fun _ _ => rfl⟩ : InfHom Profile ℝ) hs F

instance : Add Profile where
  add f g := ⟨f.toPL + g.toPL, f.homog.add g.homog, fun p =>
    add_nonneg (f.apply_nonneg p) (g.apply_nonneg p)⟩

@[simp] lemma toPL_add : (f + g).toPL = f.toPL + g.toPL := rfl
@[simp] lemma add_apply : (f + g) p = f p + g p := rfl

/-- Scale a profile; negative scales are treated as zero. -/
def scale (a : ℝ) (f : Profile) : Profile :=
  ⟨max a 0 • f.toPL, f.homog.smul _, fun p =>
    mul_nonneg (le_max_right a 0) (f.apply_nonneg p)⟩

lemma toPL_scale (a : ℝ) : (f.scale a).toPL = max a 0 • f.toPL := rfl

lemma scale_apply {a : ℝ} (ha : 0 ≤ a) (p : Plane) :
    f.scale a p = a * f p := by
  change max a 0 * f p = _
  rw [max_eq_left ha]

@[simp] lemma scale_one : f.scale 1 = f := by
  ext; rw [scale_apply _ zero_le_one, one_mul]

@[simp] lemma scale_zero : f.scale 0 = 0 := by
  ext; rw [scale_apply _ le_rfl, zero_mul, zero_apply]

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis

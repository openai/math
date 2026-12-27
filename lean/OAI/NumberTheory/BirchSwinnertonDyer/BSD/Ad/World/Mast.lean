module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Prod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Template
import Mathlib.Tactic.FieldSimp


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open H.Row CAT _root_.Filter Filter Topology

variable (S : World) (A : Slot) [Live A]

/-- Template for the mast line, endpoints −km and kt. -/
def foot (m : ℕ) (t : ℝ) : Core S.e A :=
  S.a.ghz A (S.k * -(m : ℝ)) (S.k * t)

/-- At large bottom stage any fixed temperature is above bottom. -/
theorem eventually_above (t : ℝ) :
    ∀ᶠ m : ℕ in deep, (S.k : ℝ) * -(m : ℝ) ≤ S.k * t :=
  ((tendsto_natCast_atTop_atTop.mono_left deep_le).eventually_ge_atTop (-t)).mono
    fun _ hm => mul_le_mul_of_nonneg_left (neg_le.mp hm) S.k_pos.le

theorem eventually_dist_foot (s t : ℝ) :
    ∀ᶠ m in deep, S.μ * dist (S.foot A m s) (S.foot A m t) =
      |s - t| * √(S.a.rate A) := by
  filter_upwards [S.eventually_above s, S.eventually_above t] with m hs ht
  apply (sq_eq_sq₀ (mul_nonneg S.μ_pos.le dist_nonneg) (by positivity)).mp
  rw [mul_pow, foot, foot, S.a.dist_ghz_sq A hs ht, μ, div_pow, Real.sq_sqrt (by norm_num),
    mul_pow, sq_abs, Real.sq_sqrt (S.a.rate_nonneg A)]
  have := S.k_pos
  field_simp
  ring

-- Seal the value, to make downstream conversion more predictable.
opaque mastKit :
    {f : (S : World) → (A : Slot) → [Live A] → ℝ → S.Space A //
      ∀ S A [Live A] t, f S A t = S.bare (fun m => S.foot A m t)} :=
  ⟨_,fun _ _ _ _ => rfl⟩

/-- The classical line as a one-parameter family in Space. -/
def mast (t : ℝ) : S.Space A := mastKit.val S A t

theorem mast_eq (t : ℝ) : S.mast A t = S.bare (fun m => S.foot A m t) :=
  mastKit.property S A t

theorem edist_mast (s t : ℝ) :
    edist (S.mast A s) (S.mast A t) = ENNReal.ofReal (|s - t| * √(S.a.rate A)) := by
  rw [mast_eq, mast_eq]
  apply tendsto_nhds_unique (edist_bare ..)
  exact tendsto_const_nhds.congr' ((S.eventually_dist_foot A s t).mono
    fun _ hm => congrArg ENNReal.ofReal hm.symm)

theorem same_mast (s t : ℝ) : (S.mast A s).Same (S.mast A t) := by
  rw [Space.Same, edist_mast]; exact ENNReal.ofReal_ne_top

abbrev Port := S.Neb (S.mast A 0)

/-- Axis of classical templates. -/
def pole : Axis (S.Port A) where
  atTime t := ⟨_,S.same_mast A t 0⟩
  speed := √(S.a.rate A)
  dist_eq s t := by
    simp only [Neb.dist_def, edist_mast]
    exact ENNReal.toReal_ofReal (by positivity)

@[simp] theorem val_pole (t : ℝ) : (S.pole A t).val = S.mast A t := rfl

theorem speed_pole : (S.pole A).speed = √(S.a.rate A) := rfl

theorem speed_pole_sq : (S.pole A).speed ^ 2 = S.a.rate A :=
  Real.sq_sqrt (S.a.rate_nonneg A)

variable {A} {B : Slot} [Live B]

@[simp] theorem perm_foot (r : Reindex A B) (m : ℕ) (t : ℝ) :
    r ◂ₛ S.foot A m t = S.foot B m t :=
  S.a.perm_ghz ..

@[simp] theorem perm_mast (r : Reindex A B) (t : ℝ) :
    r ◂ₛ S.mast A t = S.mast B t := by
  simp [mast_eq, perm_bare]

theorem ten_foot (ha : S.a.Rated A) (hb : S.a.Rated B) (m : ℕ) (t : ℝ) :
    S.foot A m t ⊗ₛ S.foot B m t = S.foot (A * B) m t :=
  S.a.ten_ghz ha hb ..

theorem ten_mast (ha : S.a.Rated A) (hb : S.a.Rated B) (t : ℝ) :
    S.mast A t ⊗ₛ S.mast B t = S.mast (A * B) t := by
  simp [mast_eq, ten_bare, S.ten_foot ha hb]

namespace Neb

variable {S}

opaque spinKit :
    {f : (S : World) → (A B : Slot) → [Live A] → [Live B] →
      Reindex A B → S.Port A → S.Port B //
      ∀ S A B [Live A] [Live B] r x, (f S A B r x).val = r ◂ₛ x.val} :=
  ⟨fun _ _ _ _ _ r x => (r ◂ₛ x).rebase (by simp), fun _ _ _ _ _ _ _ => rfl⟩

/-- Perm on Port. -/
def spin (r : Reindex A B) (x : S.Port A) : S.Port B :=
  spinKit.val S A B r x

section Spin
variable (r : Reindex A B) (x : S.Port A)

@[simp] theorem val_spin : (x.spin r).val = r ◂ₛ x.val :=
  spinKit.property ..

theorem spin_eq : x.spin r = (r ◂ₛ x).rebase (by simp) :=
  Neb.ext (val_spin ..)

theorem isometry_spin : Isometry (spin (S := S) r) := by
  intro x x'
  simp only [← edist_val, val_spin, Space.edist_perm]

@[simp] theorem dist_spin (x' : S.Port A) :
    dist (x.spin r) (x'.spin r) = dist x x' :=
  (isometry_spin r).dist_eq ..

@[simp] theorem spin_pole (t : ℝ) : (S.pole A t).spin r = S.pole B t := by
  apply Neb.ext; simp

theorem spin_par : x.spin r ∈ (S.pole B).par ↔ x ∈ (S.pole A).par :=
  Axis.isometry_par _ _ (isometry_spin r) (spin_pole r) x

@[simp] theorem spin_refl : x.spin (.refl A) = x := by apply Neb.ext; simp

theorem spin_trans {C : Slot} [Live C] (s : Reindex B C) :
    x.spin (r.trans s) = (x.spin r).spin s := by
  apply Neb.ext; simp only [val_spin, Space.perm_trans]

@[simp] theorem spin_symm_spin : (x.spin r).spin r.symm = x := by
  apply Neb.ext; simp

@[simp] theorem spin_spin_symm (y : S.Port B) : (y.spin r.symm).spin r = y := by
  apply Neb.ext; simp

end Spin

opaque mergeKit :
    {f : (S : World) → (A B : Slot) → [Live A] → [Live B] →
      S.a.Rated A → S.a.Rated B → S.Port A → S.Port B → S.Port (A * B) //
      ∀ S A B [Live A] [Live B] ha hb x y, (f S A B ha hb x y).val = x.val ⊗ₛ y.val} :=
  ⟨fun S _ _ _ _ ha hb x y => (x ⊗ₛ y).rebase (by simp [S.ten_mast ha hb]),
    fun _ _ _ _ _ _ _ _ _ => rfl⟩

variable (ha : S.a.Rated A) (hb : S.a.Rated B) (x : S.Port A) (y : S.Port B)

/-- Tensor on Port. -/
def merge : S.Port (A * B) := mergeKit.val S A B ha hb x y

@[simp] theorem val_merge : (x.merge ha hb y).val = x.val ⊗ₛ y.val :=
  mergeKit.property ..

theorem merge_eq : x.merge ha hb y = (x ⊗ₛ y).rebase (by simp [S.ten_mast ha hb]) :=
  Neb.ext (val_merge ..)

theorem isTensor_merge : IsTensor (merge ha hb) := by
  refine ⟨fun x y x' y' => ?_⟩
  rw [merge_eq, merge_eq, dist_rebase, dist_sq_ten]

theorem merge_pole (t : ℝ) :
    (S.pole A t).merge ha hb (S.pole B t) = S.pole (A * B) t := by
  apply Neb.ext; simp [S.ten_mast ha hb]

theorem merge_par :
    x.merge ha hb y ∈ (S.pole (A * B)).par ↔ x ∈ (S.pole A).par ∧ y ∈ (S.pole B).par :=
  (isTensor_merge ha hb).par_iff (merge_pole ha hb) x y

end Neb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

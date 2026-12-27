module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars P2 P4

/-- Both masses exceed their allowances by at least b. -/
def Powerful (b : ℝ) (p : Seam) : Prop :=
  ∃ x y, Allowance p x y ∧ b + x ≤ p.mu ∧ b + y ≤ p.nu

theorem Powerful.mono {b c : ℝ} {p : Seam} (h : Powerful c p) (le : b ≤ c) :
    Powerful b p :=
  let ⟨x,y,a,u,v⟩ := h
  ⟨x,y,a,(add_le_add_left le _).trans u,(add_le_add_left le _).trans v⟩

/-- Monochrome seam in window coordinates. -/
def ink {F : Level} (γ : F.G) (p : Window) : Seam :=
  (Spoke.single F γ p).seam

open Filter Set
open scoped Topology

variable {F : Level}

/-- One sweep through an interval of translates. -/
structure Spine (γ : F.G) (b B : ℝ) where
  l : ℝ
  r : ℝ
  le : l ≤ r
  p : ℝ → Window
  m : ℝ → Window
  short : ∀ u ∈ Icc l r, ShortWind B (Spoke.single F γ (p u))
  power : ∀ u ∈ Icc l r, Powerful b (ink γ (p u) - ink γ (m u))
  link : ∀ u ∈ Icc l r, ∀ᶠ v in 𝓝 u, ∃ a c : Window, (a ≤ p u ∧ a ≤ p v) ∧
    (m u ≤ c ∧ m v ≤ c) ∧ b ≤ (ink γ a - ink γ c).mu
  ends : ∀ t, m l t = 0 ∨ m r t = 0

variable {γ : F.G} {b B : ℝ}

def Spine.Holds (a : Spine γ b B) (w : Window) : Prop :=
  ∃ u ∈ Icc a.l a.r, w ≤ a.p u ∧ ∀ t, w t = 0 ∨ a.m u t = 0

/-- A cofinal family. -/
def Sweeps (γ : F.G) (b B δ : ℝ) : Prop :=
  ∃ f : Filter (Spine γ b B), f.NeBot ∧ ∀ w : Window,
    ShortWind δ (Spoke.single F γ w) → ∀ᶠ a in f, a.Holds w

def HasSpines (F : Level) (B : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ B ∧ ∀ (γ : F.G) (b : ℝ), Sweeps γ b B δ

variable {p q : Window}

/-! ## Monochrome seams -/

theorem ink_nonneg : 0 ≤ ink γ p := Spoke.profile_nonneg _

theorem ink_atLevel : (ink γ p).AtLevel F := Spoke.atLevel_single.profile

theorem ink_compact : (ink γ p).Compact := Spoke.compact _

theorem ink_apply (z : TimeAxis) : ink γ p z = Spoke.single F γ p z.g z.t :=
  Spoke.valid_single.apply _

theorem ink_mono (h : p ≤ q) : ink γ p ≤ ink γ q :=
  (Spoke.valid_single.profile_le Spoke.valid_single).mpr (Spoke.single_mono h)

@[simp] theorem ink_zero : ink γ 0 = 0 := by
  ext; simp [ink_apply,Spoke.single]

@[simp] theorem ink_add : ink γ (p + q) = ink γ p + ink γ q := by
  ext; simp [ink_apply,Spoke.single_add]

open scoped NNReal in
@[simp] theorem ink_smul (a : ℝ≥0) : ink γ (a • p) = (a:ℝ) • ink γ p := by
  ext; simp [ink_apply,Spoke.single_smul]

theorem ink_shift (x : ℝ) : ink γ (p.shift x) = (ink γ p).right ⟨x,1⟩ := by
  apply Seam.toProfile_injective
  rw [Seam.toProfile_right]
  simpa [ink] using Spoke.profile_shift (p := Spoke.single F γ p) Spoke.valid_single x

theorem transpose_ink : (ink γ p).transpose = ink γ⁻¹ p.transpose := by
  apply Seam.toProfile_injective
  simpa [ink] using (Spoke.profile_transpose (p := Spoke.single F γ p) Spoke.valid_single).symm

theorem ink_apart (h : ∀ t, p t = 0 ∨ q t = 0) : apart (ink γ p) (ink γ q) := by
  intro z
  rw [ink_apply,ink_apply]
  by_cases e : F.res z.g = γ
  · rw [Spoke.single_eq e,Spoke.single_eq e]
    exact h _
  · rw [Spoke.single_ne e]; exact .inl rfl

theorem mu_ink : (ink γ p).mu = p.mass / Nat.card F.G := Spoke.mass_single

theorem nu_ink : (ink γ p).nu = p.transpose.mass / Nat.card F.G := by
  rw [← Profile.mu_transpose, ← Seam.toProfile_transpose,transpose_ink,mu_ink]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

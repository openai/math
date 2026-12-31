module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySlab

/-!
# Extension across temporal/cylinder faces

Seeley extension in `z` and time. Includes quantitative estimates on slabs
for smooth fields. These do not cost any derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace S3

def foot (q : S3) : S2 := sph.toSph (xyz q)

def latitude (u : S2) (t : ℝ) := polar (Real.arccos t) u

lemma latitude_foot (q : S3) : latitude (foot q) (z q) = q := by
  apply Subtype.ext
  apply Qext
  · change xyz (polar (chi q) _) = _
    rw [xyz_polar, sin_chi]
    exact sph.rad_smul_incl_toSph _
  · exact cos_chi q

lemma z_latitude (u : S2) {t : ℝ} (ht : t ∈ Icc (-1) 1) : z (latitude u t) = t :=
  Real.cos_arccos ht.1 ht.2

end S3

section

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

def halfExt (f : ESU → F) (p : ESU) : F :=
  Seeley.line (fun t => f (p.1, S3.latitude (S3.foot p.2) t)) (ESU.z p)

/-- Extend data on times `≤ b` through `b` to higher times. -/
def timeExt (b : ℝ) (f : ESU → F) (p : ESU) : F :=
  Seeley.line (fun t => f (b-t,p.2)) (b-p.1)

def earlyExt (a : ℝ) (f : ESU → F) (p : ESU) : F :=
  Seeley.line (fun t => f (a+t,p.2)) (p.1-a)

def slabExt (a b : ℝ) (f : ESU → F) : ESU → F :=
  earlyExt a (timeExt b f)

def iSlabExt (a b : ℝ) (f : ESU → F) : ESU → F :=
  slabExt a b (halfExt f)

variable {a b : ℝ} {f : ESU → F} {p : ESU}

lemma halfExt_half (hp : p ∈ ESU.half) : halfExt f p = f p := by
  rw [halfExt, Seeley.line, ite_eq_left (show 0 ≤ ESU.z p from hp), ESU.z, S3.latitude_foot]

lemma timeExt_le (hp : p.1 ≤ b) : timeExt b f p = f p := by
  rw [timeExt, Seeley.line, ite_eq_left (sub_nonneg.mpr hp), sub_sub_cancel]

lemma earlyExt_ge (hp : a ≤ p.1) : earlyExt a f p = f p := by
  rw [earlyExt, Seeley.line, ite_eq_left (sub_nonneg.mpr hp), add_sub_cancel]

lemma slabExt_mem (hp : p ∈ Slab (Icc a b)) : slabExt a b f p = f p := by
  rw [slabExt, earlyExt_ge hp.1, timeExt_le hp.2]

lemma iSlabExt_mem (hp : p ∈ iSlab (Icc a b)) : iSlabExt a b f p = f p := by
  rw [iSlabExt, slabExt_mem hp.1, halfExt_half hp.2]

private lemma line_far {z : ℝ} (hz : z < -(1/8)) (g : ℝ → F) : Seeley.line g z = 0 :=
  Seeley.extend_far (f := fun p : ℝ × ℝ => g p.2) (p := (0,z)) hz

lemma halfExt_far (hp : ESU.z p < -(1/8)) : halfExt f p = 0 := by
  rw [halfExt, line_far hp]

lemma timeExt_far (hp : b + 1/8 < p.1) : timeExt b f p = 0 := by
  rw [timeExt]; apply line_far; linarith

lemma earlyExt_far (hp : p.1 < a - 1/8) : earlyExt a f p = 0 := by
  rw [earlyExt]; apply line_far; linarith

lemma slabExt_far (hab : a ≤ b) (hp : p.1 ∉ Icc (a-1/8) (b+1/8)) :
    slabExt a b f p = 0 := by
  rcases lt_or_ge p.1 (a-1/8) with h|h
  · exact earlyExt_far h
  · have h' : b+1/8 < p.1 := lt_of_not_ge fun h' => hp ⟨h,h'⟩
    rw [slabExt, earlyExt_ge (by linarith), timeExt_far h']

lemma iSlabExt_far (hab : a ≤ b) (hp : p.1 ∉ Icc (a-1/8) (b+1/8)) :
    iSlabExt a b f p = 0 :=
  slabExt_far hab hp

end

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pure temporal analogue of dNorm. -/
def dTimeNorm (k : ℕ) (μ : Measure ESU) (f : ESU → F) : ℝ :=
  ∑ j ∈ Finset.range (k+1), lpNorm (Ederivs (List.replicate j 0) f) 2 μ

def DSup (k : ℕ) (f : ESU → F) (s : Set ESU) (B : ℝ) : Prop :=
  ∀ w : List (Fin 4), w.length ≤ k → ∀ x ∈ s, ‖Ederivs w f x‖ ≤ B

/-- Uniform extension estimates for a pair of slabs, with volume measures μ and ν. -/
structure SlabExtension (C : ℕ → ℝ) (ext : (ESU → F) → ESU → F)
    (s t : Set ESU) (μ ν : Measure ESU) : Prop where
  congr {f g} : EqOn f g s → EqOn (ext f) (ext g) t
  cmOn {f} {k : ℕ∞ω} : k ≤ ∞ → CmOn ESU k f s → CmOn ESU k (ext f) t
  cmAt {f} {k : ℕ∞ω} : k ≤ ∞ → (∀ x ∈ s, CmAt ESU k f x) → ∀ x ∈ t, CmAt ESU k (ext f) x
  fits {f} {k : ℕ} : CmOn ESU k f s → dFits k ν (ext f)
  norm_le {f} {k : ℕ} : CmOn ESU k f s → dNorm k ν (ext f) ≤ C k * dNorm k μ f
  time_le {f} {k : ℕ} : CmOn ESU k f s → dTimeNorm k ν (ext f) ≤ C k * dTimeNorm k μ f
  sup_le {f B} : 0 ≤ B → (∀ x ∈ s, ‖f x‖ ≤ B) → ∀ x ∈ t, ‖ext f x‖ ≤ C 0 * B
  dSup_le {f} {k : ℕ} : (∀ x ∈ s, CmAt ESU k f x) →
    ∀ {B}, 0 ≤ B → DSup k f s B → DSup k (ext f) t (C k * B)

end

class HalfTheory where
  extCost : ℕ → ℝ
  extCost_one_le (k : ℕ) : 1 ≤ extCost k
  halfExtension {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} (h : a < b) :
    SlabExtension extCost (halfExt (F := F)) (iSlab (Icc a b)) (Slab (Icc a b))
      (iSlabVol (Icc a b)) (slabVol (Icc a b))
  timeExtension {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {a b : ℝ} (h : a + 1/4 ≤ b) :
    SlabExtension extCost (timeExt (F := F) b) (Slab (Icc a b)) (Slab (Ici a))
      (slabVol (Icc a b)) (slabVol (Ici a))
  timeExtension_i {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {a b : ℝ} (h : a + 1/4 ≤ b) :
    SlabExtension extCost (timeExt (F := F) b) (iSlab (Icc a b)) (iSlab (Ici a))
      (iSlabVol (Icc a b)) (iSlabVol (Ici a))
  slabExtension {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {a b : ℝ} (h : a + 1/4 ≤ b) :
    SlabExtension extCost (slabExt (F := F) a b) (Slab (Icc a b)) univ
      (slabVol (Icc a b)) volESU
  slabExtension_i {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {a b : ℝ} (h : a + 1/4 ≤ b) :
    SlabExtension extCost (slabExt (F := F) a b) (iSlab (Icc a b)) ESU.half
      (iSlabVol (Icc a b)) (volESU.restrict ESU.half)
  iSlabExtension {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {a b : ℝ} (h : a + 1/4 ≤ b) :
    SlabExtension extCost (iSlabExt (F := F) a b) (iSlab (Icc a b)) univ
      (iSlabVol (Icc a b)) volESU

export HalfTheory (extCost extCost_one_le halfExtension timeExtension timeExtension_i
  slabExtension slabExtension_i iSlabExtension)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Slots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.SkyRank

/-!
# Explicit slot tests for nib kernels.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit Mist Filter BLine Study TensorProduct
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable [IsAlgClosed (Tilt p (Cp p))]
variable {V : Set (BLine (Tilt p (Cp p)))}
variable {D : Type} [AddCommGroup D]

variable {S T : Type} [CommRing S] [CommRing T] [Algebra (AinfC p) S] [Algebra (AinfC p) T]

section

variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]

omit [IsAlgClosed (Tilt p (Cp p))] in
lemma ream_ext {f g : S ⊗[A] DA p D →ₗ[S] S ⊗[A] M}
    (h : ∀ b x, f (b ⊗ₜ[A] DA.ι p x) = g (b ⊗ₜ[A] DA.ι p x)) : f = g := by
  refine LinearMap.ext fun u ↦ ?_
  induction u with
  | add _ _ i j => rw [map_add, map_add, i, j]
  | tmul b m =>
    induction m using DA.induction_on with
    | smul => rw [← smul_tmul]; exact h ..
    | add _ _ i j => rw [tmul_add, map_add, map_add, i, j]

lemma spout_comp (σ : Paint V →ₐ[A] S) (τ : S →ₐ[A] T) (c : D →+ Paint V ⊗[A] M) :
    (spout (τ.comp σ)).toAddMonoidHom.comp c =
      (spout τ).toAddMonoidHom.comp ((spout σ).toAddMonoidHom.comp c) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  change spout (τ.comp σ) (c x) = spout τ (spout σ (c x))
  induction c x with
  | add _ _ i j => rw [map_add, i, j, map_add, map_add]
  | tmul => rw [spout_tmul, spout_tmul, spout_tmul]; rfl

end

def atDisk (d : Disk K) (h : d.g ∈ V) : Paint V →ₐ[A] Haze d :=
  (mistify d).comp (spray d h)

def atPoint (d : Disk K) (z : K) : Paint V →ₐ[A] Haze d :=
  (Algebra.ofId A (Haze d)).comp (stain _ z)

namespace Nib

open ArithmeticGeometry.Langlands

variable {R : Rack p} (a : Nib V D R)
variable (d : Disk (Tilt p (Cp p)))

lemma spout_atDisk (h : d.g ∈ V) :
    (spout (atDisk d h)).toAddMonoidHom.comp a.etch = a.veilCol d h :=
  spout_comp (spray d h) (mistify d) a.etch

lemma spout_atPoint (z : K) :
    (spout (atPoint d z)).toAddMonoidHom.comp a.etch = a.centerCol d z := by
  refine AddMonoidHom.ext fun x ↦ ?_
  change spout (atPoint d z) (a.etch x) = drip A (Haze d) (soak (stain _ z) (a.etch x))
  induction a.etch x with
  | add _ _ i j => rw [map_add, i, j, map_add, map_add]
  | tmul =>
    rw [spout_tmul, soak_tmul, (drip A _).map_smulₛₗ]
    change _ = _ • 1 ⊗ₜ[A] _
    rw [smul_tmul', smul_eq_mul, mul_one]
    rfl

/-- Kernel of tests after specialization of analytic coefficients to S. -/
def sheet (σ : Paint V →ₐ[A] S) : Submodule S (S ⊗[A] DA p D) :=
  (relay σ a.etch).ker

theorem slot_tests (σ : Paint V →ₐ[A] S) (q : R.index → ℚ) (hq : ∀ i, 0 ≤ q i)
    (hd : ∀ i, a.depth i = q i * logP p) (x : S ⊗[A] DA p D) :
    x ∈ a.sheet σ ↔
      ∀ i, ∃ y, boxBracket p (q i) • y =
        (R.slotProj i).baseChange S (relay σ a.col x) := by
  have e : relay σ a.etch = (a.modBox.baseChange S).comp (relay σ a.col) := by
    refine ream_ext (fun b u ↦ ?_)
    rw [LinearMap.comp_apply, relay, ream_ι, relay, ream_ι, map_smul]
    exact congrArg (b • ·) (spout_natural σ a.modBox (a.col u))
  rw [sheet, LinearMap.mem_ker, e]
  exact R.mk_iff a.depth q hq hd _

theorem gauze_eq (hd : d.g ∈ V) : a.gauze d hd = a.sheet (atDisk d hd) := by
  rw [sheet, relay, spout_atDisk]
  rfl

theorem middle_eq (z : K) : a.middle d z = a.sheet (atPoint d z) := by
  rw [sheet, relay, spout_atPoint]
  rfl

variable (b : Basin (Fog d))

theorem veilSky_eq (hd : d.g ∈ V) :
    a.veilSky b hd = a.sheet (b.high.comp (atDisk d hd)) := by
  rw [sheet, relay, spout_comp, spout_atDisk]
  rfl

theorem centerSky_eq (z : K) :
    a.centerSky b z = a.sheet (b.high.comp (atPoint d z)) := by
  rw [sheet, relay, spout_comp, spout_atPoint]
  rfl

theorem base_slot_tests (z : K) (q : R.index → ℚ) (hq : ∀ i, 0 ≤ q i)
    (hd : ∀ i, a.depth i = q i * logP p) (x : DA p D) :
    inc p _ x ∈ a.cut z ↔
      ∀ i, ∃ y, boxBracket p (q i) • y = R.slotProj i (a.evalM z x) := by
  have hx : inc p _ x ∈ std p (DA p D) := ⟨_,rfl⟩
  rw [cut, Submodule.mem_inf, and_iff_right hx, Submodule.mem_comap, locMap_inc]
  exact R.mem_stool a.depth q hq hd _

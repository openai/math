module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Canon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Chamber solvability conditions

Here we isolate the coordinate form of the vacuum linear solve and
density conditions used in Ha5 (including the gauge
stage in the access argument). This module contains definitions
in chamber variables; no ambient stress gauge is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open SmoothBranching

open Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg Set
open scoped SmoothBranching.FastInstances

local notation "G" => Ten ℝ
local notation "U" => Ground G

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev TwRun (P : ℝ) (z : ℂ) (f : Cx (Ground E)) : Prop :=
  ∀ w t, f w (t + P) = f (w * z) t

structure TwField (P : ℝ) (z : ℂ) (k : ℕ) (f : Cx (Ground E)) : Prop where
  shift : TwRun P z f
  per (w) : (f w).Per univ
  iso (w) : (Iso k univ).mem (f w)

variable [FiniteDimensional ℝ E]

abbrev CanonI (f : Ground E) : Prop := ∀ t, canonI (f t) = f t

abbrev CanonE (r : ℝ) (f : Ground E) : Prop := ∀ t, canonE r (f t) = f t

end

/-- Chamber vacuum equation. -/
structure VacPair (r : ℝ) (u v : U) : Prop where
  i (x) : sp x ∈ ki → weft .i u x = 0
  e (x) : sp x ∈ ke r → weft .e v x = 0

structure VacVariation (r : ℝ) (u v du dv : U) : Prop where
  i (x) : sp x ∈ ki → dWeft .i u du x = 0
  e (x) : sp x ∈ ke r → dWeft .e v dv x = 0

/-- Chamber stress input to the linearized equation. -/
structure Charge (r : ℝ) (u v : U) (P : ℝ) (z : ℂ) (k : ℕ)
    (f g : Cx U) : Prop where
  west : TwField P z k f
  east : TwField P z⁻¹ k g
  seamless (w) : Seamless (f w) (g w)
  i (w x) : sp x ∈ ki → rip .i u (f w) x = 0
  e (w x) : sp x ∈ ke r → rip .e v (g w) x = 0

structure Discharge (r : ℝ) (u v : U) (P : ℝ) (z : ℂ) (m : ℕ)
    (du dv f g : Cx U) : Prop where
  west : TwField P z m du
  east : TwField P z⁻¹ m dv
  cuff (w) : DCuff u v (du w) (dv w)
  i (w x) : sp x ∈ ki → dWeft .i u (du w) x = (f w).uncurry x
  e (w x) : sp x ∈ ke r → dWeft .e v (dv w) x = (g w).uncurry x

def Cured (r : ℝ) (u v : U) (P : ℝ) (k m : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ f g, Charge r u v P z k f g →
    ∃ du dv, Discharge r u v P z m du dv f g

def FaintCured (r : ℝ) (u v : U) (P : ℝ) (k m : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ f g, Charge r u v P z k f g → ∀ ε > (0 : ℝ),
    ∃ du dv h h', Discharge r u v P z m du dv (f + h) (g + h') ∧
      TwField P z m h ∧ TwField P z⁻¹ m h' ∧
      (Iso m univ).cx h ε ∧ (Iso m univ).cx h' ε

variable {P r : ℝ} {z : ℂ} {k m : ℕ}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Cx (Ground E)}

namespace TwRun

theorem zero : TwRun P z (0 : Cx (Ground E)) :=
  fun _ _ => rfl

theorem add (hf : TwRun P z f) (hg : TwRun P z g) : TwRun P z (f + g) :=
  fun w t => congrArg₂ (· + ·) (hf w t) (hg w t)

theorem sub (hf : TwRun P z f) (hg : TwRun P z g) : TwRun P z (f - g) :=
  fun w t => congrArg₂ (· - ·) (hf w t) (hg w t)

theorem smul (hf : TwRun P z f) (a : ℂ) : TwRun P z (a • f) := by
  intro w t
  rw [Cx.smul_apply, hf, Cx.smul_apply, mul_right_comm]

theorem neg (hf : TwRun P z f) : TwRun P z (-f) :=
  fun _ _ => congrArg Neg.neg (hf _ _)

theorem smul_real (hf : TwRun P z f) (a : ℝ) : TwRun P z (a • f) :=
  fun _ _ => congrArg (a • ·) (hf _ _)

theorem uncurry (hf : TwRun P z f) (w x) :
    (f w).uncurry (x + tx P 0) = (f (w*z)).uncurry x :=
  Mantle.uncurry_shift (hf w) _

theorem neg_time (hf : TwRun P z f) (hz : z ≠ 0) : TwRun (-P) z⁻¹ f := by
  intro w t
  have h := hf (w*z⁻¹) (t + -P)
  rwa [neg_add_cancel_right, inv_mul_cancel_right₀ hz, eq_comm] at h

theorem nat_time (hf : TwRun P z f) (n : ℕ) : TwRun (n*P) (z^n) f := by
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro w t
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hf, ih, pow_succ', mul_assoc]

theorem int_time (hf : TwRun P z f) (hz : z ≠ 0) (n : ℤ) : TwRun (n*P) (z^n) f := by
  cases n with
  | ofNat n => simpa using hf.nat_time n
  | negSucc n => simpa [add_mul] using (hf.neg_time hz).nat_time (n+1)

end TwRun

namespace TwField

theorem zero : TwField P z k (0 : Cx (Ground E)) :=
  ⟨.zero, fun _ _ _ => Micro.TPer.zero, fun _ => Iso_valid.zero_mem⟩

theorem add (hf : TwField P z k f) (hg : TwField P z k g) :
    TwField P z k (f + g) :=
  ⟨hf.shift.add hg.shift, fun _ _ h => (hf.per _ _ h).add (hg.per _ _ h),
    fun _ => Iso_valid.add_mem (hf.iso _) (hg.iso _)⟩

theorem sub (hf : TwField P z k f) (hg : TwField P z k g) :
    TwField P z k (f - g) :=
  ⟨hf.shift.sub hg.shift, fun _ _ h => (hf.per _ _ h).sub (hg.per _ _ h),
    fun _ => Iso_valid.sub_mem (hf.iso _) (hg.iso _)⟩

theorem neg (hf : TwField P z k f) : TwField P z k (-f) := by
  simpa using zero.sub hf

theorem smul (hf : TwField P z k f) (a : ℂ) : TwField P z k (a • f) :=
  ⟨hf.shift.smul a, fun _ => hf.per _, fun _ => hf.iso _⟩

theorem smul_real (hf : TwField P z k f) (a : ℝ) : TwField P z k (a • f) :=
  ⟨hf.shift.smul_real a, fun _ _ h => (hf.per _ _ h).const_smul a,
    fun _ => Iso_valid.smul_mem _ (hf.iso _)⟩

theorem of_le (hf : TwField P z k f) (h : m ≤ k) : TwField P z m f :=
  ⟨hf.shift, hf.per, fun w =>
    let ⟨s, hs⟩ := hf.iso w
    ⟨s, Iso_of_le hs h⟩⟩

theorem cx_mem (hf : TwField P z k f) : (Iso k univ).cx.mem f :=
  Iso_valid.cx_mem.mpr ⟨hf.iso _, hf.iso _⟩

theorem cd [CompleteSpace E] (hf : TwField P z k f) (h : m < k) (w) :
    ContDiff ℝ m (f w).uncurry := by
  obtain ⟨_, hs⟩ := (hf.of_le (show m+1 ≤ k from h)).iso w
  have hc := Iso_class hs isOpen_univ
  exact contDiff_iff_contDiffAt.mpr fun _ => hc.at (mem_univ _)

end TwField

end

/-! ## Twisted regularity and extension -/

class TwRunAPI : Prop where
  /-- Uniform bound from periodic compactness. -/
  field {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : ℝ} {z : ℂ} {k : ℕ} {f : Cx (Ground E)}
    (hP : 0 < P) (hz : ‖z‖ = 1)
    (hf : TwRun P z f)
    (h : ∀ w, (f w).Per univ) (hc : ∀ w, ContDiff ℝ k (f w).uncurry) :
    TwField P z k f

  /-- Apply chamber canonical projection. -/
  canonical_i {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : ℝ} {z : ℂ} {k m : ℕ} {f : Cx (Ground E)}
    (hf : TwField P z k f) (hm : m + 20 ≤ k) :
    ∃ f' : Cx (Ground E), TwField P z m f' ∧ (∀ w, CanonI (f' w)) ∧
      ∀ w t x, x ∈ ki → f' w t x = f w t x

  canonical_e {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r P : ℝ} {z : ℂ} {k m : ℕ} {f : Cx (Ground E)}
    (hr : r ∈ Icc 0.193 0.202)
    (hf : TwField P z k f) (hm : m + 20 ≤ k) :
    ∃ f' : Cx (Ground E), TwField P z m f' ∧ (∀ w, CanonE r (f' w)) ∧
      ∀ w t x, x ∈ ke r → f' w t x = f w t x

open Matrix in
class SmoothAccelAPI : Prop where
  /-- Approximate a stress by one whose associated acceleration on
  the west chamber is smooth in all variables, keeping compatible overlap
  extensions in both charts. `h` is the stress increment. -/
  approximate {u : U} {f : Cx U} {P : ℝ} {z : ℂ} {k m : ℕ} {ε : ℝ}
    (hP : 0 < P) (hz : ‖z‖ = 1)
    (hf : TwField P z k f)
    (hu : Function.Periodic u P)
    (hc : (Iso k univ).mem u)
    (hg : ∀ t x, x ∈ ki → Reduced.Good (u t x))
    (hm : m < k) (hε : 0 < ε) :
    ∃ (a h h' : Cx U), (∀ l, TwField P z l a) ∧
      (∀ w t x, x ∈ ki → Reduced.normE (u t x) *ᵥ a w t x = f w t x + h w t x) ∧
      TwField P z m h ∧ TwField P z⁻¹ m h' ∧
      (∀ w, Seamless (h w) (h' w)) ∧
      (Iso m univ).cx h ε ∧ (Iso m univ).cx h' ε

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

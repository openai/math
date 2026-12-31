module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.KernelVolume
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColAdjoint
public import OAI.Analysis.AsymptoticField.LaunchDerivative
import OAI.Analysis.AsymptoticField.ChartIntegration

/-!
# Velocity and testing in a shot

Paper III Part N. Nondegeneracy, Leray output identities, a shared
physical-pairing argument, and testing against oscillatory masks.
-/

open OAI.Analysis.AsymptoticField SmoothRepresentative
open SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback
open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise PressureLaw.Quick

variable [Scale]

variable {Ω : Set AsymptoticVector3}

namespace PressureLaw

/-!
## Nondegeneracy of the volume pairing against interior tests
-/

namespace Shot.OK

variable {s : Shot}
variable (hs : s.OK Ω) (ho : OpenRep Ω)
include hs ho

theorem vol_pos {f : AsymptoticVector3 → 𝓡} (hf : Source Ω f) (h : ∀ x ∈ Ω, 0 ≤ f x)
    {x} (hx : x ∈ Ω) (p : 0 < f x) : 0 < s.vol Ω f := by
  refine spaceIntegral_pos (hs.weighted ho hf) (indicator_nonneg fun y hy =>
    mul_nonneg (hs.spot y hy).det.le (h y hy)) ⟨x, ?_⟩
  rw [indicator_of_mem hx]
  exact mul_pos (hs.spot x hx).det p

/-- Nondegeneracy for vector fields, by localizing the field
itself with a nonnegative bump (the square integral detects nonzero values). -/
theorem detect {f : AsymptoticVector3 → AsymptoticVector3} (hr : RegularOn f Ω)
    (h : ∀ v, Source Ω v → s.vol Ω (fun x => f x ⬝ᵥ v x) = 0) :
    ∀ x ∈ Ω, f x = 0 := by
  intro x hx
  by_contra hz
  obtain ⟨R, p, b⟩ := Metric.isOpen_iff.mp ho.isOpen x hx
  obtain ⟨r, p, lt⟩ := exists_between p
  obtain ⟨K, hk, i, j⟩ := exists_kSet_between_balls x lt
  obtain ⟨χ, m⟩ := exists_ballMask x p
  have q : Source Ω χ :=
    ⟨m.reg.mono (subset_univ Ω), K, hk, j.trans b,
      fun _ _ e => i (mem_closedBall_iff_norm.mpr (m.small e))⟩
  have v := q.smul_right hr
  refine (hs.vol_pos ho (v.dot_left hr) ?_ hx ?_).ne' (h _ v)
  · intro y _
    rw [dotProduct_smul]
    exact mul_nonneg (m.nonneg y) (asymptoticVector_dot_self_nonneg _)
  · rw [m.near (y := x) (by simpa), one_smul]
    exact asymptoticVector_dot_self_pos hz

theorem detect_eq {f g : AsymptoticVector3 → AsymptoticVector3}
    (hf : RegularOn f Ω) (hg : RegularOn g Ω)
    (test : ∀ v, Source Ω v →
      s.vol Ω (fun x => f x ⬝ᵥ v x) = s.vol Ω (fun x => g x ⬝ᵥ v x)) :
    EqOn f g Ω := by
  refine fun _ hx => sub_eq_zero.mp (hs.detect ho (hf.sub hg) ?_ _ hx)
  intro v hv
  simp only [sub_dotProduct, hs.vol_sub ho (hv.dot_left hf) (hv.dot_left hg),
    test v hv, sub_self]

end Shot.OK

/-!
## Push and physical Leray projection
-/

namespace Shot.OK

variable {s : Shot} (hs : s.OK Ω) (ho : OpenRep Ω)

include hs ho

section
variable {E : Type} [NormedAddCommGroup E]

/-- Push at image point. -/
theorem push_apply (f : AsymptoticVector3 → E) {y} (hy : y ∈ Ω) : s.push Ω f (s.Y y) = f y :=
  (hs.toIsChange ho).chartPush_apply hy

omit hs ho in
theorem push_off (f : AsymptoticVector3 → E) {x} (hx : x ∉ s.Y '' Ω) : s.push Ω f x = 0 :=
  MovingDomain.put_off hx

theorem push_congr {f g : AsymptoticVector3 → E} (h : EqOn f g Ω) : s.push Ω f = s.push Ω g :=
  (hs.toIsChange ho).put_congr (fun _ _ => rfl) h

variable {E₀ : ℕ → Type} [Model E E₀] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

theorem bounded_push {f : AsymptoticVector3 → E} (hf : Source Ω f) : BoundedSupport (s.push Ω f) :=
  (hs.space_push ho hf).supp

end

variable {m : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

theorem jacobianWithin_push (hm : RegularOn m Ω) (hx : x ∈ Ω) :
    jacobianWithin univ (s.push Ω m) (s.Y x) = s.jac m x :=
  ((hs.toIsChange ho).jacobianWithin_put_image hm hx).trans (hs.jacAt hx m)

variable [NearlyInternal.ColKernelTheory]

theorem out_norm (hm : Source Ω m)
    {M} (h : ∀ x ∈ Ω, ‖m x‖ ≤ M) (hM : 0 ≤ M) (y) : ‖NearlyInternal.cLeray (s.push Ω m) y‖ ≤ M :=
  NearlyInternal.cLeray_op.contraction (hs.regular_push ho hm)
    (hs.bounded_push ho hm) (MovingDomain.put_norm_le hM h) y

/-- Leray velocity in a shot is divergence free, with the
vorticity read off from momentum. -/
theorem leray_jac (hm : Source Ω m) (hx : x ∈ Ω) :
    (s.jac (s.leray Ω m) x).trace = 0 ∧
    skew (s.jac (s.leray Ω m) x) = skew (s.jac m x) := by
  have r := hs.regular_push ho hm
  have b := hs.bounded_push ho hm
  have j : s.jac (s.leray Ω m) x = jacobianWithin univ (NearlyInternal.cLeray (s.push Ω m)) (s.Y x) :=
    (hs.jacAt hx _).symm.trans ((hs.toIsChange ho).jacAt_comp hx
      (RegularOn.regAt (NearlyInternal.cLeray_op.reg r b) Filter.univ_mem))
  rw [j, trace_jacobianWithin, ← hs.jacobianWithin_push ho hm.reg hx]
  refine ⟨congrFun (NearlyInternal.cdiv_cLeray r b) _, ?_⟩
  unfold skew
  refine congrArg _ (Matrix.ext_of_mulVec_single fun _ => ?_)
  rw [← cross_ccurl, ← cross_ccurl, NearlyInternal.ccurl_cLeray r b]

end Shot.OK

end PressureLaw

/-!
## Pairing in physical space

Characterize scalar volume by transporting compact tests out of
labels. This permits pushing a dot product even with just **one**
factor compact. Use it for adjointness of the Leray operator in
the chart.

Shared between two uses:

* the pressure kernel with determinant weight (`Shot`);
* impulse reciprocity (RI), which assumes
  determinant one (`Place`) and works directly with label integrals.
-/

section
open MovingDomain PressureLaw

variable {Y f g m : AsymptoticVector3 → AsymptoticVector3}

namespace MovingDomain

/-- Leray of a compact field pushed forward and read back. -/
def chartLeray (Ω : Set AsymptoticVector3) (Y v : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  NearlyInternal.cLeray (MovingDomain.put Ω Y v) (Y x)

end MovingDomain

namespace PressureLaw

/-- Physical integration in a chart. -/
structure Pairing (Ω : Set AsymptoticVector3)
    (Y : AsymptoticVector3 → AsymptoticVector3) (I : (AsymptoticVector3 → 𝓡) → 𝓡) : Prop
    extends IsChange Ω Y where
  integrate : ∀ {f}, Source Ω f → spaceIntegral (MovingDomain.put Ω Y f) = I f
  add : ∀ {f g}, Source Ω f → Source Ω g → I (fun x => f x + g x) = I f + I g

lemma Shot.OK.pairing {s : Shot} (hs : s.OK Ω) (ho : OpenRep Ω) :
    Pairing Ω s.Y (s.vol Ω) :=
  ⟨hs.toIsChange ho, hs.spaceIntegral_push ho, hs.vol_add ho⟩

end PressureLaw

lemma MovingDomain.Place.pairing (h : MovingDomain.Place Ω Y) : Pairing Ω Y (labelIntegral Ω) := by
  refine ⟨h.toIsChange, fun hf => ?_, labelIntegral_add h.op⟩
  obtain ⟨_, hk, hs, hi⟩ := hf.tucked
  exact h.spaceIntegral_put ⟨_, hk, subset_rfl, hs⟩ hf.reg.ni hi

lemma Asymptotic.IsChange.reg_chartLeray [NearlyInternal.ColKernelTheory]
    (h : IsChange Ω Y) (hf : Source Ω f) :
    RegularOn (MovingDomain.chartLeray Ω Y f) Ω :=
  let ⟨r, s⟩ := hf.put h
  (NearlyInternal.cLeray_op.reg r s.supp).comp h.reg (mapsTo_univ _ _)

namespace PressureLaw.Pairing

variable {I} (h : Pairing Ω Y I)
include h

lemma dot (hm : Source Ω m) (hf : RegularOn (f ∘ Y) Ω) :
    I (fun x => f (Y x) ⬝ᵥ m x) = spaceIntegral (fun y => f y ⬝ᵥ MovingDomain.put Ω Y m y) := by
  refine (h.integrate (hm.dot_left hf)).symm.trans (congrArg _ (h.put_unique ?_ ?_))
  · intro x hx; rw [h.put_apply hx]; rfl
  · intro y hy; rw [MovingDomain.put_off hy, dotProduct_zero]

lemma dot_two (hm : Source Ω m) (hf : RegularOn (f ∘ Y) Ω) (hg : RegularOn (g ∘ Y) Ω) :
    I (fun x => (f (Y x) + g (Y x)) ⬝ᵥ m x) =
      spaceIntegral (fun y => f y ⬝ᵥ MovingDomain.put Ω Y m y) +
      spaceIntegral (fun y => g y ⬝ᵥ MovingDomain.put Ω Y m y) := by
  rw [← h.dot hm hf, ← h.dot hm hg]
  simp only [add_dotProduct]
  exact h.add (hm.dot_left hf) (hm.dot_left hg)

lemma adjoint [NearlyInternal.ColKernelTheory] (hf : Source Ω f) (hg : Source Ω g) :
    I (fun x => MovingDomain.chartLeray Ω Y f x ⬝ᵥ g x) =
      I (fun x => f x ⬝ᵥ MovingDomain.chartLeray Ω Y g x) := by
  obtain ⟨r, s⟩ := hf.put h.toIsChange
  obtain ⟨r', s'⟩ := hg.put h.toIsChange
  simp_rw [dotProduct_comm (f _)]
  unfold MovingDomain.chartLeray
  rw [h.dot hg (Asymptotic.IsChange.reg_chartLeray h.toIsChange hf),
    h.dot hf (Asymptotic.IsChange.reg_chartLeray h.toIsChange hg),
    NearlyInternal.cLeray_adjoint r r' s.supp s'.supp]
  exact congrArg spaceIntegral (funext fun _ => dotProduct_comm ..)

end PressureLaw.Pairing

end

/-!
## Oscillatory masks
-/

namespace PressureLaw

section

variable {E : Type} {E₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
  {f : AsymptoticVector3 → E}

theorem Source.parts (hf : Source Ω f) (ho : OpenRep Ω)
    {u : AsymptoticVector3 → 𝓡} (hu : RegularOn u Ω) (a : AsymptoticVector3) :
    labelIntegral Ω (fun x => dirDerivWithin univ a u x • f x) =
      -labelIntegral Ω (fun x => u x • dirDerivWithin univ a f x) := by
  have hd : RegularOn (dirDerivWithin univ a u) Ω := hu.cds_univ ho.isOpen [a]
  rw [eq_neg_iff_add_eq_zero,
    ← labelIntegral_add ho (hf.smul_left hd)
      ((hf.deriv ho a).smul_left hu)]
  refine Eq.trans (labelIntegral_congr ?_) ((hf.smul_left hu).integral_dirDerivWithin ho a)
  intro x hx
  have hn := ho.isOpen.mem_nhds hx
  rw [(hu.regAt hn).cdr.dirDerivWithin_smul (hf.reg.regAt hn).cdr]

namespace Wisp

variable {m : AsymptoticVector3 → 𝓡} {r P B : ℝ} (hm : Wisp Ω m r)

include hm

theorem dirDerivWithin_horizontal (ho : OpenRep Ω) {x}
    (hx : x ∈ Ω) {a : AsymptoticVector3} (ha : Horizontal a) :
    dirDerivWithin univ a m x = 0 := by
  obtain ⟨u, h, -, e⟩ := hm.primitive
  have hn := ho.isOpen.mem_nhds hx
  have hz : dirDerivWithin univ (asymptoticUnitVec 2) u =ᶠ[𝓝 x] m :=
    eventually_of_mem hn fun y hy => by simp [e y hy, asymptoticUnitVec]
  have hz' : dirDerivWithin univ a u =ᶠ[𝓝 x] (fun _ => 0) :=
    eventually_of_mem hn fun y hy => by rw [e y hy, ha, mul_zero]
  rw [← dirDerivWithin_congr_near hz, (h.regAt hn).dirDerivWithin_comm,
    dirDerivWithin_congr_near hz', dirDerivWithin_const]

/-- Oscillatory integral: workspace volume × vertical derivative bound
× primitive amplitude. -/
theorem norm_labelIntegral_le (ho : OpenRep Ω) (hf : Source Ω f)
    (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hs : ∀ x ∈ Ω, ‖x‖ ≤ P)
    (h : ∀ x ∈ Ω, ‖dirDerivWithin univ (asymptoticUnitVec 2) f x‖ ≤ B) :
    ‖labelIntegral Ω (fun x => m x • f x)‖ ≤ P ^ 3 * B * r := by
  obtain ⟨u, hu, hb, he⟩ := hm.primitive
  have e : EqOn (fun x => m x • f x)
    (fun x => dirDerivWithin univ (asymptoticUnitVec 2) u x • f x) Ω :=
    fun x hx => by simp [he x hx, asymptoticUnitVec]
  rw [labelIntegral_congr e, hf.parts ho hu, norm_neg, mul_assoc, mul_comm B]
  refine PressureLaw.norm_labelIntegral_le ho ((hf.deriv ho _).smul_left hu) hP
    (mul_nonneg hm.nonneg hB) (fun x hx _ => hs x hx) ?_
  intro x hx
  exact (norm_smul_le ..).trans (mul_le_mul (hb _ hx) (h _ hx) (norm_nonneg _) hm.nonneg)

end Wisp
end

variable {s : Shot}

namespace Shot.OK
variable (hs : s.OK Ω) (ho : OpenRep Ω)
  {m : AsymptoticVector3 → 𝓡} {W : AsymptoticVector3 → AsymptoticMatrix3} {x : AsymptoticVector3}
include hs ho

/-- Tangential divergence commutes with vertical masks. -/
lemma divT_mask (hm : RegularOn m Ω) (hw : RegularOn W Ω) (hx : x ∈ Ω)
    (hz : ∀ a, Horizontal a → dirDerivWithin univ a m x = 0) :
    s.divT (fun y => m y • W y) x = m x • s.divT W x := by
  let f (W : AsymptoticVector3 → AsymptoticMatrix3) i y :=
    s.density y • (W y * (s y).L.G).col i
  have h i (hi : Horizontal (asymptoticUnitVec i)) :
      dirDerivWithin univ (asymptoticUnitVec i) (f (fun y => m y • W y) i) x =
        m x • dirDerivWithin univ (asymptoticUnitVec i) (f W i) x := by
    have e : f (fun y => m y • W y) i = fun y => m y • f W i y := by
      funext y
      rw [smul_comm (m y) (s.density y) _]
      unfold f
      rw [Matrix.smul_mul]
      rfl
    have hf : RegularOn (f W i) Ω :=
      (hs.regDensity ho).smul ((hw.matMul hs.regG).col i)
    have hn := ho.isOpen.mem_nhds hx
    rw [e, (hm.regAt hn).cdr.dirDerivWithin_smul (hf.regAt hn).cdr, hz _ hi, zero_smul, zero_add]
  dsimp only [Shot.divT]
  rw [h 0 (by simp [Horizontal, asymptoticUnitVec]), h 1
    (by simp [Horizontal, asymptoticUnitVec]), ← smul_add, smul_comm]

lemma divT_wisp {r} (hm : Wisp Ω m r) (hw : RegularOn W Ω) (hx : x ∈ Ω) :
    s.divT (fun y => m y • W y) x = m x • s.divT W x :=
  hs.divT_mask ho hm.reg hw hx fun _ => hm.dirDerivWithin_horizontal ho hx

end Shot.OK
end PressureLaw
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes

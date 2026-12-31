module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory

/-!
# Glass: augmented operator through the conformal factor

G compiler work. On the sea (Ω ≠ 0) one can apply the Deck physical operators knowing
compact inputs. In particular:

* `rAug_phys`, `Aug_phys` for the real and complex augmented operator (see also Waves.Twin).
* `Glass.pan`, compact infinitesimal coordinate action on compact tensors.
  `dB_pan`, `pan_dB` are naturality for this action downstairs.
  `axle_slice` converts a physical Axle solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves

set_option autoImplicit false

@[expose] public section

noncomputable section

open EE.Spot Cal WAction ZoomCalc Filter
open scoped Matrix

variable [Zoom] {z : X → K} {x : X}

private lemma sym_smul {ι R : Type} [CommRing R] [Algebra K R]
    (u v : ι → R) (r : K) :
    EE.sym (r • u) v = r • EE.sym u v := by
  ext i j
  simp only [EE.sym, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
    smul_mul_assoc, mul_smul_comm, smul_add]

variable [Cal.ZoomTheory]

/-- Real augmented system in compact variables. -/
theorem rAug_phys [WAction.Theory]
    {g h : X → RM} (hz : nice z x) (hn : z x ≠ 0)
    (hg : IsMetricAt g x) (hh : IsSymmAt h x) (T v : X → X) :
    rAug (phys z g) T (fun y => (phys z h y, v y)) x =
      ((z x)^2)⁻¹ • (dB z g h x + rjump g T v x, rslice (T x) (h x)) := by
  have hw := SymAt.phys (h := h) ⟨hh.nice, hh.eventually_isSymm⟩ hz hn
  rw [rAug_of_sym ⟨hw.nice, hw.symm⟩, (Theory.interior (Fintype.card_fin _) hz hg hn).phys_dB hh.nice]
  simp only [Prod.smul_mk, smul_add, inv_smul_smul₀ (pow_ne_zero 2 hn)]
  simp only [rjump, rslice, phys, Matrix.smul_mulVec, Matrix.vecMul_smul, sym_smul]
  rfl

private theorem cAug_of_sym {h : X → M} (hw : IsSymmAt h x) (g : X → M) (T v : X → V) :
    Aug g T (fun y => (h y,v y)) x =
      (linEinstein (-3) g h x + jump g T v x, slice (T x) (h x)) := by
  have a {u : M} (hu : u.IsSymm) : sym u = u := by
    rw [sym, hu.eq, ← two_smul KC, smul_smul, EE.half_mul_two, one_smul]
  have e : h =ᶠ[hood x] fun y => sym (h y) :=
    hw.eventually_isSymm.mono fun _ hy => (a hy).symm
  simp only [Aug, a hw.isSymm, sub_self, add_zero]
  rw [(linEinstein_linear _ _).congr hw.nice e]

/-- Augmented system in compact variables. -/
theorem Aug_phys [WAction.Theory]
    {g h : X → M} (hz : nice z x) (hn : z x ≠ 0)
    (hg : IsMetricAt g x) (hh : IsSymmAt h x) (T v : X → V) :
    Aug (phys z g) T (fun y => (phys z h y, v y)) x =
      ((z x)^2)⁻¹ • (dB z g h x + jump g T v x, slice (T x) (h x)) := by
  have hw := SymAt.phys (h := h) ⟨hh.nice, hh.eventually_isSymm⟩ hz hn
  rw [cAug_of_sym ⟨hw.nice, hw.symm⟩, (Theory.interior (Fintype.card_fin _) hz hg hn).phys_dB hh.nice]
  simp only [Prod.smul_mk, smul_add, inv_smul_smul₀ (pow_ne_zero 2 hn)]
  simp only [jump, slice, phys, Matrix.smul_mulVec, Matrix.vecMul_smul, sym_smul]

/-! ## Lie derivative operator for passage to compact gauge -/

namespace Glass

def weight (z : X → K) (P : X → V) (x : X) : KC :=
  (z x)⁻¹ • (P x ⬝ᵥ dz KC z x)

def pan (z : X → K) (P : X → V) (h : X → M) : X → M :=
  wLie .ric P (weight z P) h

variable {g h : X → M} {P : X → V}

theorem nice_weight (hz : nice z x) (hn : z x ≠ 0) (hP : niceV P x) :
    nice (weight z P) x :=
  (hz.inv hn).smul (hP.dot (nice_dz hz))

theorem nice_pan (hz : nice z x) (hn : z x ≠ 0) (hP : niceV P x) (hh : niceM h x) :
    niceM (pan z P h) x :=
  nice_wLie _ hP (nice_weight hz hn hP) hh

theorem sym_pan (hz : nice z x) (hn : z x ≠ 0) (hP : niceV P x) (hh : SymAt h x) :
    SymAt (pan z P h) x :=
  hh.wLie _ hP (nice_weight hz hn hP)

section Action
variable [WAction.Theory]

private theorem motor (hz : nice z x) (hn : z x ≠ 0)
    (hg : IsMetricAt g x) (hP : niceV P x) :
    MotionLaws z 0 g x P (weight z P) := by
  refine (Theory.interior (Fintype.card_fin _) hz hg hn).motion ?_ hP (nice_weight hz hn hP) ?_
  · refine ⟨nice_const _, Eventually.of_forall fun y i => ?_⟩
    simp [EE.linVol]
    exact D_const i _
  · exact (hz.eventually_ne hn).mono fun _ h => (smul_inv_smul₀ h _).symm

theorem dB_pan (hz : nice z x) (hn : z x ≠ 0)
    (hg : IsMetricAt g x) (hP : niceV P x) :
    dB z g (pan z P g) x = pan z P (B z g) x :=
  ((motor hz hn hg hP).lie_T .ein).symm

/-- Hessian cross term with a pure gauge, as linear action on a compensator
plus Lie derivative of first-order residual. -/
theorem pan_dB (hz : nice z x) (hn : z x ≠ 0)
    (hg : IsMetricAt g x) (hP : niceV P x) (hh : SymAt h x) :
    pan z P (dB z g h) x = d2B z g (pan z P g) h x + dB z g (pan z P h) x :=
  (motor hz hn hg hP).lie_dT .ein hh

end Action

/-! ## Raising Axle fields -/

private theorem lieCov_smul {a : X → KC} (ha : nice a x) (hh : niceM h x) :
    lieCov P (fun y => a y • h y) x =
      (P x ⬝ᵥ (fun i => D i a x)) • h x + a x • lieCov P h x := by
  refine Matrix.ext fun i j => ?_
  simp only [lieCov, EE.lieCov, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    dm_smul ha hh, dotProduct, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem phys_pan (hz : nice z x) (hn : z x ≠ 0) (hh : niceM h x) :
    phys z (pan z P h) x = lieCov P (phys z h) x := by
  let u y := algebraMap K KC (z y)
  let a y := ((u y)^2)⁻¹
  have hu : nice u x := nice_map hz
  have h₀ : u x ≠ 0 := (map_ne_zero _).mpr hn
  have ha : nice a x := (hu.pow 2).inv (pow_ne_zero _ h₀)
  have ed : (fun i => D i a x) = (-(a x * 2 * (u x)⁻¹)) • dz KC z x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    change D i (fun y => ((u y)^2)⁻¹) x = -((((u x)^2)⁻¹) * 2 * (u x)⁻¹) * D i u x
    rw [D_inv (hu.pow 2) (pow_ne_zero _ h₀), D_pow hu]
    field_simp
    ring
  have ep (k : X → M) : phys z k = fun y => a y • k y := by
    funext y
    simp only [phys, a, u, ← map_pow, ← map_inv₀, algebraMap_smul]
  have ew : weight z P x = (u x)⁻¹ * (P x ⬝ᵥ dz KC z x) := by
    rw [weight, Algebra.smul_def, map_inv₀]
  rw [ep, ep, lieCov_smul ha hh, ed, dotProduct_smul]
  dsimp only [pan, wLie]
  rw [ew, smul_sub, smul_smul, smul_eq_mul, neg_mul, neg_smul, add_comm, sub_eq_add_neg]
  simp_rw [mul_assoc]

/-- Raise a physical covector field. -/
def raise (z : X → K) (g : X → M) (v : X → V) (x : X) : V :=
  (phys z g x)⁻¹ *ᵥ v x

theorem nice_raise (hz : nice z x) (hn : z x ≠ 0) (hg : IsMetricAt g x)
    {v : X → V} (hv : niceV v x) : niceV (raise z g v) x :=
  let hp := metric_phys hz hn hg
  (hp.nice.inv hp.det_ne).mulVec hv

/-- Axle slice equation as compact Lie gauge action. -/
theorem axle_slice [EE.Theory] (hz : nice z x) (hn : z x ≠ 0) (hg : IsMetricAt g x)
    {v : X → V} (hv : niceV v x) (T : X → V) :
    slice (T x) (pan z (raise z g v) g x) = z x ^ 2 • Axle (phys z g) T v x := by
  have hp := metric_phys hz hn hg
  have e (y : X) (hy : IsMetricAt (phys z g) y) :
      v y = phys z g y *ᵥ raise z g v y := by
    rw [raise, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hy.det_ne.isUnit,
      Matrix.one_mulVec]
  have ed := dv_congr hv (g := fun y => phys z g y *ᵥ raise z g v y) (hp.eventually.mono e)
  have eg : deform (phys z g) v x = phys z (pan z (raise z g v) g) x := by
    rw [phys_pan hz hn hg.nice, hp.lieCov_eq (nice_raise hz hn hg hv)]
    simp only [deform, nablaCov, ed]
    rw [e x hp]
  rw [Axle, eg]
  simp only [slice, phys, Matrix.vecMul_smul, smul_inv_smul₀ (pow_ne_zero _ hn)]

end Glass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves

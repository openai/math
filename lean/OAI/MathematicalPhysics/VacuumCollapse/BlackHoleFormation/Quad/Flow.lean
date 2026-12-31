module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VIODE

/-!
# Paired secants for ODE flow

Smoothness (zero-defect) along a flow trajectory passes to
the flow map (`smoothAt_flowMap`), losing one derivative.
For each pair interpolate its two equations by adding an
external parameter. Both such families converge near the
trajectory to the same standard family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad

set_option autoImplicit false

noncomputable section

open SmoothBranching

open Filter
open SmoothBranching.Ultra Set SmoothBranching.PRS
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Field" => ℝ × E → E
local notation "Data" => ℝ × E × ℝ

def family (f d : Field) (r : ℝ) (y) := f y + r • d y

lemma family_zero (f d : Field) : family f d 0 = f := by
  funext y; simp [family]

lemma family_step {e : ℝ} (he : e ≠ 0) (f g : Field) :
    family f (fun y => e⁻¹ • (g y - f y)) e = g := by
  funext y; rw [family, smul_smul, mul_inv_cancel₀ he, one_smul, add_sub_cancel]

def paramMap (v : ℝ → Field) (p : ℝ × Data) :=
  (odeC (v p.1)).flowMap p.2

/-- Response of the base flow to a variation of the field. -/
def response (f d : Field) (p : Data) :=
  fderiv ℝ (paramMap (family f d)) (0, p) (1, 0)

variable {s t : ℝ} {x : E} {k : ℕ} {ι : Type*} {l : Filter ι}

variable [CompleteSpace E]

lemma flow_secant {f g : ι → Field} {v d : Field} {e : ι → ℝ}
    (hl : (odeC v).Lives s x t)
    (h : ∀ u ∈ uIcc s t, SecantAt (k + 1 : ℕ) l e f g v d
      (u, (odeC v).flow s x u)) :
    SecantAt k l e
      (fun i => (odeC (f i)).flowMap)
      (fun i => (odeC (g i)).flowMap)
      (odeC v).flowMap (response v d) (s, x, t) := by
  let w i := family (f i) (fun y => (e i)⁻¹ • (g i y - f i y))
  have he := (h s left_mem_uIcc).step
  have ht : TendsCAt (k + 1 : ℕ) l (fun i => paramMap (w i)) (paramMap (family v d))
      (0, s, x, t) := by
    have hk : (1 : ℕ∞ω) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    refine tendsCAt_odeC_param (w := w) ?_ hk (by simp) ?_
    · rwa [family_zero]
    · intro u hu; rw [family_zero]; exact (h u hu).tendsCAt_line _
  have hs := SecantAt.path (k := k) he ht (by simp) (by simp)
  apply hs.congr
  · exact .of_forall fun z => by simp [paramMap, w, family_zero]
  · filter_upwards [tendsto_fst.eventually he.ne] with z hz
    simp [paramMap, w, family_step hz]
  · exact .of_forall fun z => by simp [paramMap, family_zero]
  · exact .rfl

public theorem smoothAt_flowMap
    {θ : Quad} {f : Hy (Four → Field)} {v : Field}
    (hl : (odeC v).Lives s x t)
    (h : ∀ u ∈ uIcc s t, θ.SmoothAt (k + 1) f v (u, (odeC v).flow s x u)) :
    θ.SmoothAt k (fun a => (odeC (f a)).flowMap) (odeC v).flowMap (s, x, t) := by
  apply HasDefectAt.of_secant (fun _ => response v (θ.secFn f false))
  · have hg := odeC_good v
    filter_upwards [hg.isOpen_flowSet.mem_nhds (show (s, x, t) ∈ (odeC v).flowSet from hl),
      hg.eventually_segment (A := {y | θ.SmoothAt (k + 1) f v y}) hl
        (fun u hu => (h u hu).eventually)] with p hp hs
    intro i
    apply flow_secant hp
    intro u hu
    have hs' : θ.SmoothAt (k + 1) f v (u, (odeC v).flow p.1 p.2.1 u) := hs u hu
    apply (hs'.secant i).congr_lim .rfl
    cases i
    · exact .rfl
    · exact hs'.defect.mono (fun _ hd => sub_eq_zero.mp hd)
  · exact .of_forall (fun _ => sub_self _)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad

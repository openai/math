module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileRays

/-!
# Sending between field coordinates

In the stability argument for tube continuation we solve an aligned
principal symbol equation using Fourier series in ray coordinates.
The pull and push here package the needed localization and periodicity
for that construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll

open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

def stampScale : V 4 := ![1, 2 * Real.pi, 4, 4]

lemma stampScale_pos (i : Fin 4) : 0 < stampScale i := by
  fin_cases i <;> simp [stampScale]
  positivity

def stamp : V 4 ≃L[ℝ] V 4 := LinearEquiv.toContinuousLinearEquiv {
  toFun := fun x i => stampScale i * x i
  map_add' := fun _ _ => funext fun _ => mul_add ..
  map_smul' := fun _ _ => funext fun _ => mul_left_comm ..
  invFun := fun x i => x i / stampScale i
  left_inv := fun _ => funext fun i => mul_div_cancel_left₀ _ (stampScale_pos i).ne'
  right_inv := fun _ => funext fun i => mul_div_cancel₀ _ (stampScale_pos i).ne' }

lemma stamp_apply (x : V 4) (i : Fin 4) : stamp x i = stampScale i * x i := rfl

lemma stamp_symm_apply (x : V 4) (i : Fin 4) : stamp.symm x i = x i / stampScale i := rfl

namespace RayPull

/-- Centered representatives modulo one. -/
def center (x : V 4) : V 4 := tx (x 0) (fun i => sp x i - ⌊sp x i + 1/2⌋)

variable [Setup] [Load]

def curtain := rayCut (0.8*r) (0.85*r)

def tag (s : Bool) (x : V 4) : V 4 :=
  tx (x 0) (sp (stamp.symm (back s x)))

def alpha (s : Bool) : Fld ℝ := viaCollar s (fun _ => 1)

end RayPull

open RayPull

section
variable [Setup] [Load] {E : Type} [SMul ℝ E]

/-- Pull a physical field to the stamped torus. -/
def toRay (s : Bool) (f : Fld E) (x : V 4) : E :=
  curtain (stamp (center x)) • f (chart s (stamp (center x)))

/-- Return from the stamped torus. -/
def fromRay (s : Bool) (f : Fld E) (x : V 4) : E :=
  alpha s x • f (tag s x)

end

section
variable [Setup]

structure RayPull.Regular [Load] (s : Bool) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  to_fine {f : Fld E} : Fine f → Fine (toRay s f)
  from_fine {f : Fld E} : Fine f → Fine (fromRay s f)
  to_eq (f : Fld E) {z} : stamp z ∈ disc (0.8*r) →
    toRay s f z = f (chart s (stamp z))
  from_eq {f : Fld E} : Fine f → ∀ {z}, stamp z ∈ disc (0.8*r) →
    fromRay s f (chart s (stamp z)) = f z
  time {f : Fld E} (hf : Fine f) (b : Fld (V 4))
      (hb : ∀ z ∈ disc (0.9*r), b (chart s z) = pd 0 (chart s) z) :
    pd 0 (toRay s f) = toRay s (advect b f)

structure RayPull.Control [UIdx] [Load] (s : Bool) (C : ℝ) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  to_le {f : Fld E} (hf : Fine f) (Λ : ℝ) :
    mass Λ (toRay s f) ≤ C * mass Λ f
  from_le {f : Fld E} (hf : Fine f) (Λ : ℝ) :
    mass Λ (fromRay s f) ≤ C * mass Λ f
  pd_le {f : Fld E} (hf : Fine f) (Λ : ℝ) (i : Fin 4) :
    mass Λ (pd i (toRay s f)) ≤ C * (mass Λ f + mass Λ (parts f))

end

class RayPullAPI : Prop where
  regular [Setup] [UIdx] [Load] (h : Loaded) (s : Bool) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] : Regular s E
  control [Setup] [Ready] [Pick] (s : Bool) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ Ev (Control s C E)

variable [RayPullAPI] [Setup]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (s : Bool)

section
variable [UIdx] [Load] {f : Fld E}

protected lemma Fine.toRay (h : Loaded) (hf : Fine f) : Fine (toRay s f) :=
  (RayPullAPI.regular h s E).to_fine hf

protected lemma Fine.fromRay (h : Loaded) (hf : Fine f) : Fine (fromRay s f) :=
  (RayPullAPI.regular h s E).from_fine hf

protected lemma Quiet.toRay (h : Loaded) (hf : Quiet f) : Quiet (toRay s f) :=
  ⟨hf.toFine.toRay s h,fun x hx => by
    have e : chart s (stamp (center x)) 0 = x 0 := by
      rw [(h.ray s).time,stamp_apply]; exact one_mul _
    rw [toRay,hf.still _ (show _ ∈ Set.Icc _ _ from e.symm ▸ hx),smul_zero]⟩

protected lemma Quiet.fromRay (h : Loaded) (hf : Quiet f) : Quiet (fromRay s f) :=
  ⟨hf.toFine.fromRay s h,fun x hx => by rw [fromRay,hf.still (tag s x) hx,smul_zero]⟩

end

variable [Ready] [Pick] {f : HF E} {Λ : Hy ℝ}

lemma bound_toRay (hf : Ev (Fine f)) : mass Λ (toRay s f) ≲ mass Λ f := by
  obtain ⟨_,_,hc⟩ := RayPullAPI.control s E
  exact le_bound (.of_forall mass_nonneg) (filter_all _ => (¡hc).to_le ¡hf Λ)

lemma bound_fromRay (hf : Ev (Fine f)) : mass Λ (fromRay s f) ≲ mass Λ f := by
  obtain ⟨_,_,hc⟩ := RayPullAPI.control s E
  exact le_bound (.of_forall mass_nonneg) (filter_all _ => (¡hc).from_le ¡hf Λ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

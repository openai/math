module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysFlag
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysLeg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing

-- internal

/-!
# Exact flag transport: theorems

Two parts:

* Rescaling and complexification of the flag comparison relations.
* Transport on a ray segment (`flag`, `drops`, etc.).
  Implementation: Leg.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action

set_option autoImplicit false

open Fourth ER ER.Raw
open scoped Matrix

/-! ## Changing normalization and complexification -/

lemma Drops.scale {n₁ n₂ : Norms} {C X : M4} {r : ℝ}
    (h : Drops n₁ n₂ r C X) (a : ℝ) :
    Drops n₁ n₂ (a * r) (a • C) (a • X) := /-impl-/ by
  constructor <;> intro w <;> rw [Matrix.smul_mulVec, quad_scale, mul_pow, mul_assoc] <;>
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  · exact h.le_c _
  · exact h.le_x _

namespace Flag
open scoped ER.PolyRel.Tactic

variable {g₁ g₂ : Ten ℝ} {ξ₁ ξ₂ : X 4} {P : Mat 4} {r : ℝ} {E : Matrix IdS IdS ℝ}
  {C X : M4} (F : Flag g₁ g₂ ξ₁ ξ₂ P r E C X)

include F in
lemma scale (a : ℝ) :
    Flag g₁ g₂ ξ₁ ξ₂ P (a * r) (a • E) (a • C) (a • X) := /-impl-/ by
  refine ⟨F.cone₁, F.cone₂, fun h => ?_, fun v => ?_, F.screen, fun he hh => ?_, fun hh hk => ?_⟩
  · rw [Matrix.smul_mulVec, (symC_linear ..).map_smul, F.intertwine_C, Matrix.smul_mulVec]
  · rw [Matrix.smul_mulVec, F.intertwine_J, Matrix.smul_mulVec, (symJ_linear ..).map_smul]
  · rw [Matrix.smul_mulVec, (readTT_linear ..).map_smul, F.read he hh, smul_smul]
  · rw [Matrix.smul_mulVec, Matrix.smul_mulVec, deWitt_scale, F.conserved hh hk, mul_pow, mul_assoc]

local notation "cc" => (Complex.ofReal ∘ ·)

-- begin internal

variable {α β : Type}

private def join (u v : α → ℝ) : α → ℂ := cc u + Complex.I • cc v

private lemma separate (w : α → ℂ) : ∃ u v, w = join u v := by
  refine ⟨Complex.re ∘ w, Complex.im ∘ w, ?_⟩
  funext i; apply Complex.ext <;> simp [join]

private lemma join_zero {u v : α → ℝ} (h : join u v = 0) : u = 0 ∧ v = 0 := by
  constructor
  · funext i; simpa [join] using congrArg Complex.re (congrFun h i)
  · funext i; simpa [join] using congrArg Complex.im (congrFun h i)

private lemma join_apply {f : (α → ℝ) → β → ℝ} {g : (α → ℂ) → β → ℂ}
    (hg : IsLinearMap ℂ g) (hc : ∀ u, cc (f u) = g (cc u)) (u v) :
    g (join u v) = join (f u) (f v) := by
  simp only [join, hc, hg.map_add, hg.map_smul]

private lemma join_mat [Fintype α] (M : Matrix β α ℝ) (u v) :
    M.map Complex.ofReal *ᵥ join u v = join (M *ᵥ u) (M *ᵥ v) :=
  join_apply (g := (M.map Complex.ofReal).mulVec) ((M.map Complex.ofReal).mulVecLin.isLinear)
    (fun _ => funext (Complex.ofRealHom.map_mulVec M _)) u v

private lemma join_c (g ξ u v) :
    symC (cc g) (cc ξ) (join u v) = join (symC g ξ u) (symC g ξ v) :=
  join_apply (symC_linear ..) (fun _ => funext fun _ =>
    PolyRel.graph_root Complex.ofRealHom (by polyrel0 <;> rfl)) u v

private lemma join_j (g ξ u v) :
    symJ (cc g) (cc ξ) (join u v) = join (symJ g ξ u) (symJ g ξ v) :=
  join_apply (symJ_linear ..) (fun _ => funext fun _ =>
    PolyRel.graph_root Complex.ofRealHom (by polyrel0 <;> rfl)) u v

private lemma join_read (e : Basis2 ℝ) (u v) :
    readTT (fun i => cc (e i)) (join u v) = join (readTT e u) (readTT e v) :=
  join_apply (readTT_linear ..) (fun _ => funext fun _ =>
    PolyRel.graph_root Complex.ofRealHom (by polyrel0 <;> rfl)) u v

-- end internal

include F

lemma intertwine_C_complex (h : Ten ℂ) :
    symC (cc (invTen g₂)) (cc ξ₂) (E.map Complex.ofReal *ᵥ h) =
      C.map Complex.ofReal *ᵥ symC (cc (invTen g₁)) (cc ξ₁) h := /-impl-/ by
  obtain ⟨_, _, rfl⟩ := separate h
  simp only [join_mat, join_c, F.intertwine_C]

lemma intertwine_J_complex (v : Four ℂ) :
    E.map Complex.ofReal *ᵥ symJ (cc g₁) (cc ξ₁) v =
      symJ (cc g₂) (cc ξ₂) (X.map Complex.ofReal *ᵥ v) := /-impl-/ by
  obtain ⟨_, _, rfl⟩ := separate v
  simp only [join_mat, join_j, F.intertwine_J]

lemma read_complex {e : Basis2 ℝ} {h : Ten ℂ} (he : Screen g₁ ξ₁ e)
    (hh : symC (cc (invTen g₁)) (cc ξ₁) h = 0) :
    readTT (fun i => cc (P.mv (e i))) (E.map Complex.ofReal *ᵥ h) =
      (r : ℂ) • readTT (fun i => cc (e i)) h := /-impl-/ by
  obtain ⟨_, _, rfl⟩ := separate h
  rw [join_c] at hh
  obtain ⟨ha, hb⟩ := join_zero hh
  rw [join_mat, join_read, join_read, F.read he ha, F.read he hb]
  funext i
  simp only [join, Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  ring

end Flag

/-! ## Transport -/

variable {f : Frozen} {g : TenF} {L : ℝ → ℝ} {s t : ℝ} {z : Ray.Phase 3} {D : Set (X 4)}

theorem flux_pos {g : Ten ℝ} {ξ : X 4} (h : Cone g ξ) : 0 < flux g ξ := /-impl-/
  h.flux_pos

/-- Obtain scale law from a log-physical-scale function on spacetime. -/
theorem scaleLaw_comp {φ : X 4 → ℝ}
    (h : Ray.Segment (tensor g) s t z D)
    (hφ : COn 1 φ D) (hf : ∀ x ∈ D, Raw.z (f.a x) = grad4 φ x) :
    ScaleLaw f g (fun u => φ (Ray.event u (Ray.flow (tensor g) 0 s u z))) s t z := /-impl-/ by
  let l : Leg := ⟨g, f, s, z⟩
  intro r hr
  have hv : l.Valid r := ⟨(h.mono hr).flows⟩
  have hm : l.x r ∈ D := (h.mono hr).mem
  have d := ((hφ _ hm).diff le_rfl).hasFDerivAt.comp_hasDerivAt r hv.dx
  refine d.hasDerivWithinAt.congr_deriv ?_
  rw [fderiv_eq_sum, scaleRate, hf (l.x r) hm, neg_neg, dotProduct_comm]
  rfl

/-- Even without such data some scale exists along the ray. -/
theorem exists_scaleLaw (h : Ray.Segment (tensor g) s t z D)
    (hf : COn 0 f.a D) :
    ∃ L, ScaleLaw f g L s t z := /-impl-/ by
  let l : Leg := ⟨g, f, s, z⟩
  obtain ⟨_, h⟩ := (l.calm h hf).ready
  exact ⟨_, h.law⟩

/-- Main flag transport for the three displacement systems.
Constraint and gauge intertwining; on the quotient, exact screen rotation by
parallel transport, times the explicit scalar gain. -/
theorem flag (h : Ray.Segment (tensor g) s t z D)
    (hf : COn 0 f.a D) (hl : ScaleLaw f g L s t z) :
    let w := Ray.flow (tensor g) 0 s t z
    Flag (g (Ray.event s z)) (g (Ray.event t w)) (momentum g s z) (momentum g t w)
      (Ray.transport (tensor g) 0 s t z) (gain g L s t z)
      (R .red f g s t z) (R .c f g s t z) (R .x f g s t z) := /-impl-/ by
  let l : Leg := ⟨g, f, s, z⟩
  have a : l.Ready L t := ⟨l.calm h hf, hl⟩
  have b := a.pureFlag.scale (l.amp L t)
  rw [a.amp_P, a.amp_P, a.amp_P, mul_one] at b
  simp only [Leg.metric, Leg.ξ, Leg.x, l.start_pose] at b
  exact b

/-- Auxiliary systems incur additionally an exponential with rate `σ` from
`Decay` (forward upper bound; `σ` typically negative). -/
theorem drops (h : Ray.Segment (tensor g) s t z D)
    (hf : COn 0 f.a D) (hl : ScaleLaw f g L s t z) (hst : s ≤ t)
    {n : NormsF} {σ : ℝ} (hn : COn 1 n D) (hd : ∀ x ∈ D, Decay f g n x σ) :
    let w := Ray.flow (tensor g) 0 s t z
    Drops (n (Ray.event s z)) (n (Ray.event t w)) (gain g L s t z * Real.exp (σ * (t - s)))
      (R .c f g s t z) (R .x f g s t z) := /-impl-/ by
  let l : Leg := ⟨g, f, s, z⟩
  have a : l.Ready L t := ⟨l.calm h hf, hl⟩
  have b := (a.pureDrops hst (fun _ hr => hn _ ((h.mono hr).mem))
    (fun _ hr => hd _ ((h.mono hr).mem))).scale (l.amp L t)
  rw [a.amp_P, a.amp_P] at b
  simp only [Leg.x, l.start_pose] at b
  exact b

/-- Pure generator for gauge transport after stripping scalar gain. -/
theorem gain_R_x (h : Ray.Segment (tensor g) s t z D)
    (hf : COn 0 f.a D) (hl : ScaleLaw f g L s t z)
    (w : X 4) {u : ℝ} (hu : u ∈ Set.uIcc s t) :
    let y := Ray.flow (tensor g) 0 s u z
    let x := Ray.event u y
    let ξ := momentum g u y
    let G := invTen (g x)
    let W := fun v => (gain g L s v z)⁻¹ • (R .x f g s v z *ᵥ w)
    HasDerivWithinAt W ((mv G ξ 0)⁻¹ •
      xDrift G (f.a x) (f.C g x) ξ (W u)) (Set.uIcc s t) u := /-impl-/ by
  let l : Leg := ⟨g, f, s, z⟩
  have a : l.Ready L t := ⟨l.calm h hf, hl⟩
  have d := a.d_P .x w hu
  simp only [Leg.P, Matrix.smul_mulVec] at d
  exact d

/-- Pure generator for constraint transport after stripping scalar gain. -/
theorem gain_R_c (h : Ray.Segment (tensor g) s t z D)
    (hf : COn 0 f.a D) (hl : ScaleLaw f g L s t z)
    (w : X 4) {u : ℝ} (hu : u ∈ Set.uIcc s t) :
    let y := Ray.flow (tensor g) 0 s u z
    let x := Ray.event u y
    let ξ := momentum g u y
    let G := invTen (g x)
    let W := fun v => (gain g L s v z)⁻¹ • (R .c f g s v z *ᵥ w)
    HasDerivWithinAt W ((mv G ξ 0)⁻¹ •
      cDrift (g x) G (f.a x) (f.C g x) ξ (W u)) (Set.uIcc s t) u := /-impl-/ by
  let l : Leg := ⟨g, f, s, z⟩
  have a : l.Ready L t := ⟨l.calm h hf, hl⟩
  have d := a.d_P .c w hu
  simp only [Leg.P, Matrix.smul_mulVec] at d
  exact d

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action

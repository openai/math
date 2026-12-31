module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal.Polar
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal.Axial

/-!
# Splitting a scalar mode into the two real parities

The reality relation makes the real part polar and the imaginary part axial.
The observable reads off the mass or spin on the appropriate real component
(low modes only). We recombine primitives by the same splitting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal

set_option autoImplicit false

noncomputable section

open Dir Bi Slot
variable [Strip]

section Projection

variable (f : ℂ →L[ℝ] ℝ)

def projScalar : CScalar →ₗ[ℝ] Scalar := f.toLinearMap.compLeft Base

def projZ (z : Z CScalar) : Z Scalar := fun k => projScalar f (z k)

def projA (a : A CScalar) : A Scalar := fun i => projZ f (a i)

lemma mirror_projZ (z : Z CScalar) :
    (projZ f z).mirror = projZ f z.mirror := by
  funext k
  cases k with
  | vec _ => rfl
  | rot b =>
    cases b <;> first | rfl | exact (map_neg (projScalar f) _).symm

lemma mirror_projA (a : A CScalar) :
    (projA f a).mirror = projA f a.mirror := funext fun _ => mirror_projZ f _

variable (ℓ : ℕ)

lemma proj_x (h : CScalar) :
    projScalar f ((scalarOps (K:=ℂ) ℓ).x h) =
      (scalarOps (K:=ℝ) ℓ).x (projScalar f h) :=
  funext fun y => map_smul f (x y) _

lemma proj_diff (i : Dir) (s : ℤ) (h : CScalar) :
    projScalar f ((scalarOps (K:=ℂ) ℓ).diff i s h) =
      (scalarOps (K:=ℝ) ℓ).diff i s (projScalar f h) := by
  cases i
  · exact (D_comp f.toLinearMap h).symm
  · exact (N_comp f.toLinearMap h).symm
  all_goals exact map_smul (projScalar f) _ h

lemma gauge_proj (z : Z CScalar) :
    (scalarOps ℓ).gauge (projZ f z) = projA f ((scalarOps ℓ).gauge z) :=
  Ops.gauge_spinMap _ _ (fun _ => projScalar f) _
    (fun _ => proj_x f ℓ _) (fun _ _ => proj_diff f ℓ _ _ _)

lemma curl_proj (a : A CScalar) :
    (scalarOps ℓ).curl (projA f a) =
      W.spinMap (fun _ => projScalar f) ((scalarOps ℓ).curl a) :=
  Ops.curl_spinMap _ _ (fun _ => projScalar f) _
    (fun _ _ => proj_x f ℓ _) (fun _ _ _ => proj_diff f ℓ _ _ _)

variable {ℓ} {a : A CScalar}

lemma Solution.proj (ha : Solution ℓ a) : Solution ℓ (projA f a) where
  mode i k hk := by
    change projScalar f (a i k) = 0
    rw [ha.mode i k hk, map_zero]
  reg i k := (ha.reg i k).postcomp f.contDiff
  eqn := by
    rw [curl_proj]
    exact ha.eqn.spinMap _

lemma Estimates.proj (ha : Estimates ℓ a) (hf : ∀ z, ‖f z‖ ≤ ‖z‖) :
    Estimates ℓ (projA f a) where
  pb k := (ha.pb k).of_le fun _ => hf _
  qb k := (ha.qb k).of_le fun _ => hf _
  far := by
    obtain ⟨δ,hδ,h⟩ := ha.far
    rw [curl_proj]
    exact ⟨δ,hδ,h.of_le fun _ => hf _⟩

end Projection

open Complex (reCLM imCLM)

lemma parity {a : A CScalar} (h : a.mirror = star a) :
    (projA reCLM a).mirror = projA reCLM a ∧
    (projA imCLM a).mirror = -(projA imCLM a) := by
  rw [mirror_projA, mirror_projA, h]
  exact ⟨rfl,rfl⟩

lemma projZ_ext {z z' : Z CScalar}
    (hr : projZ reCLM z = projZ reCLM z')
    (hi : projZ imCLM z = projZ imCLM z') : z = z' :=
  funext fun k => funext fun y =>
    Complex.ext (congrFun (congrFun hr k) y) (congrFun (congrFun hi k) y)

lemma projA_ext {a a' : A CScalar}
    (hr : projA reCLM a = projA reCLM a')
    (hi : projA imCLM a = projA imCLM a') : a = a' :=
  funext fun i => projZ_ext (congrFun hr i) (congrFun hi i)

lemma merge {ℓ} {a : A CScalar} {ze zo : Z Scalar}
    (he : ze.mirror = ze) (pe : Primitive ℓ (projA reCLM a) ze)
    (ho : zo.mirror = -zo) (po : Primitive ℓ (projA imCLM a) zo) :
    ∃ z : Z CScalar, z.mirror = star z ∧ Primitive ℓ a z := by
  let z : Z CScalar := fun k y => ⟨ze k y, zo k y⟩
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · apply projZ_ext <;> rw [← mirror_projZ]
    · exact he
    · exact ho
  · intro k hk
    simp only [z, pe.mode k hk, po.mode k hk]
    rfl
  · intro k
    exact ((pe.reg k).prodMk (po.reg k)).postcomp Complex.equivRealProdCLM.symm.contDiff
  · apply projA_ext <;> rw [← gauge_proj]
    · exact pe.eqn
    · exact po.eqn

def slotProj (f : ℂ →L[ℝ] ℝ) (k : Slot) : A ℂ →L[ℝ] ℝ :=
  (f.comp (ContinuousLinearMap.proj k)).comp (ContinuousLinearMap.proj p)

/-- Pointwise charge probe: real-part mass functional, imaginary-part
spin functional, or zero depending on angular order. -/
def probe (ℓ : ℕ) (ρ : ℝ) : A ℂ →L[ℝ] ℝ :=
  match ℓ with
  | 0 => ρ⁻¹ •
      (slotProj reCLM dq + ρ • slotProj reCLM q + (1/2-ρ) • slotProj reCLM nq)
  | 1 => (ρ⁻¹)^2 •
      (slotProj imCLM dn - slotProj imCLM d + (1/2-ρ) • slotProj imCLM n)
  | _+2 => 0

def observe (ℓ : ℕ) : A CScalar →ₗ[ℝ] Scalar where
  toFun a y := probe ℓ (x y) (fun i k => a i k y)
  map_add' _ _ := funext fun y => map_add (probe ℓ (x y)) _ _
  map_smul' c _ := funext fun y => map_smul (probe ℓ (x y)) c _

lemma observe_mass (a : A CScalar) : observe 0 a = mass (projA reCLM a) := rfl
lemma observe_spin (a : A CScalar) : observe 1 a = spin (projA imCLM a) := rfl

lemma observe_high (ℓ : ℕ) (h : 2 ≤ ℓ) : observe ℓ = 0 := by
  obtain (_ | _ | j) := ℓ
  · omega
  · omega
  rfl

lemma observe_bound (ℓ : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, ∀ (a : A CScalar) (y : Base), x y = ρ → ∀ M : ℝ,
      (∀ i k, ‖a i k y‖ ≤ M) → ‖observe ℓ a y‖ ≤ C * M := by
  refine ⟨‖probe ℓ ρ‖, ?_⟩
  rintro a y rfl M h
  have hM := (norm_nonneg _).trans (h p q)
  exact ((probe ℓ (x y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hM).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hM).mpr (h i)) (norm_nonneg _))

lemma observe_const (ℓ : ℕ) (a : A CScalar) (hr : a.mirror = star a)
    (ha : Solution ℓ a) : ∀ y y', observe ℓ a y = observe ℓ a y' := by
  match ℓ with
  | 0 =>
    rw [observe_mass]
    exact (Monopole.solve (parity hr).1 (ha.proj _)).1
  | 1 =>
    rw [observe_spin]
    exact (Axial.solve (parity hr).2 (ha.proj _)).1 rfl
  | j+2 => exact fun _ _ => rfl

lemma observed_zero (ℓ : ℕ) (a : A CScalar)
    (hr : a.mirror = star a) (ha : Solution ℓ a) (hb : Estimates ℓ a)
    (hz : observe ℓ a = 0) :
    ∃ z : Z CScalar, z.mirror = star z ∧ Primitive ℓ a z := by
  obtain ⟨even,odd⟩ := parity hr
  obtain ⟨ze,he,pe⟩ : ∃ z : Z Scalar, z.mirror = z ∧ Primitive ℓ (projA reCLM a) z := by
    have h := ha.proj reCLM
    have k := hb.proj reCLM Complex.abs_re_le_norm
    cases ℓ with
    | zero => exact (Monopole.solve even h).2 hz
    | succ _ => exact Polar.high _ (Nat.succ_pos _) _ even h k
  have hs : ℓ = 1 → spin (projA imCLM a) = 0 := by
    rintro rfl; exact hz
  obtain ⟨zo,ho,po⟩ := (Axial.solve odd (ha.proj _)).2
    (hb.proj _ Complex.abs_im_le_norm) hs
  exact merge he pe ho po

/-- Single-order conclusion
(space of charges reduced to one real number here). -/
public theorem rigidity (ℓ : ℕ) : ∃ obs : (A CScalar) →ₗ[ℝ] Scalar,
    (2 ≤ ℓ → obs = 0) ∧
    (∀ ρ : ℝ, ∃ C : ℝ, ∀ (a : A CScalar) (y : Base), x y = ρ → ∀ M : ℝ,
      (∀ i k, ‖a i k y‖ ≤ M) → ‖obs a y‖ ≤ C * M) ∧
    ∀ a : A CScalar, a.mirror = star a → Solution ℓ a →
      (∀ y y', obs a y = obs a y') ∧
      (Estimates ℓ a → obs a = 0 →
        ∃ z : Z CScalar, z.mirror = star z ∧ Primitive ℓ a z) :=
  ⟨observe ℓ, observe_high ℓ, observe_bound ℓ, fun a hr ha =>
    ⟨observe_const ℓ a hr ha, observed_zero ℓ a hr ha⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal

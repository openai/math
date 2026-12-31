module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Aperture


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Dwell

/-- We need one focus dwell per case. -/
structure Case where
  node : Fin 31
  side : Fin 3
  curved : Bool
  group : Fin 7
deriving DecidableEq

instance : Finite Case :=
  Finite.of_surjective (fun p : Fin 31 × Fin 3 × Bool × Fin 7 =>
    Case.mk p.1 p.2.1 p.2.2.1 p.2.2.2) (by
      rintro ⟨i, s, h, g⟩
      exact ⟨(i, s, h, g), rfl⟩)

instance : Nonempty Case := ⟨⟨0, 0, false, 0⟩⟩

variable [Scale]

def slope (j : Fin 3) : 𝓡 := if j = 2 then -1 else j.val

def freq (i : Fin 31) : AsymptoticVector3 := ![i.val, (i.val : 𝓡) ^ 6, 1]

def direction (i : Fin 31) (j : Fin 3) : AsymptoticVector3 :=
  ![slope j, 1, -(freq i 0 * slope j + freq i 1)]

def Case.X (c : Case) := direction c.node c.side
def Case.ξ (c : Case) := freq c.node
def Case.h (c : Case) : 𝓡 := if c.curved then 1 else 0

/-- Geometry parameters. The scale of the squeeze is `ε := η^3`;
`η` also sets the error bound. Each focus dwell has its own axis,
a slight perturbation of the nominal direction. `g` gives the planned
cumulative heat matrices: affinely spanning in upper triangle.
`B` is only used to bound the cost of suppressing the background
terms and can be arbitrarily large. -/
structure Setup where
  η : 𝓡
  positive : 0 < η
  small : ‖η‖ < 1
  axis : Case → AsymptoticVector3
  axis_close (c) : ‖axis c - c.X‖ ≤ ‖η‖
  axis_normal (c) : axis c 1 = 1
  g : Fin 7 → AsymptoticMatrix3
  norm_g (i) : ‖g i‖ ≤ 1
  span (r : 𝓡) (T : AsymptoticMatrix3) (ht : ∀ i j, j < i → T i j = 0) :
    ∃ k, ‖(r, T)‖ ≤ ‖r + ∑ i, ∑ j, g k i j * T i j‖
  B : ℝ
  B_one : 1 ≤ B

variable (S : Setup)

def Setup.ε := S.η ^ 3

/-- Logarithmic derivative: second jet pulled back by first jet. -/
def pulled (m : Motion) (t : 𝓡) (x v : AsymptoticVector3) : AsymptoticMatrix3 :=
  (m.A t x)⁻¹ * dirDerivWithin Set.univ v (m.A t) x

variable (c : Case) (m : Motion)

/-- Instantaneous conditions during the focus dwell.

* Squeeze by `ε` on the axis and expand by `ε⁻¹` in the transverse
  frequency. No condition on the image of the other transverse
  direction apart from these approximate leading terms (and that
  the Jacobian is unimodular).
* Prescribe one part of the quadratic jet.
* The history leading up to the dwell gives the planned heat. -/
structure Focus (t : 𝓡) (x : AsymptoticVector3) : Prop where
  short : ‖S.ε⁻¹ • (m.A t x *ᵥ S.axis c) - asymptoticUnitVec 0‖ ≤ ‖S.η‖
  long : ‖S.ε • m.A t x - Matrix.vecMulVec (asymptoticUnitVec 1) c.ξ‖ ≤ ‖S.η‖
  inv : ‖S.ε • (m.A t x)⁻¹ - Matrix.vecMulVec c.X (asymptoticUnitVec 0)‖ ≤ ‖S.η‖
  bound : ∀ v, ‖v‖ ≤ 1 → ‖pulled m t x v‖ ≤ 1
  curve : ∀ v, ‖v‖ ≤ 1 →
    ‖c.ξ ⬝ᵥ (pulled m t x v *ᵥ c.X) - c.h * (c.ξ ⬝ᵥ v)‖ ≤ ‖S.η‖
  heat : ‖m.cum t x - S.g c.group‖ ≤ ‖S.η‖

structure BoundedBy (B : ℝ) (t : 𝓡) (x : AsymptoticVector3) : Prop where
  mat : ‖m.A t x‖ ≤ B
  inv : ‖(m.A t x)⁻¹‖ ≤ B
  bend : ∀ v, ‖v‖ ≤ 1 → ‖pulled m t x v‖ ≤ B
  cum : ‖m.cum t x‖ ≤ B

/-- One interval of the rest of the experiment.
Either it does not focus along our axis, or it's extremely short
(depending on its own distortion, not the global maximum). -/
def Background (x : AsymptoticVector3) (l r : 𝓡) : Prop :=
  l ∈ m.I ∧ r ∈ m.I ∧ l ≤ r ∧
  ((∀ t ∈ Set.Icc l r, BoundedBy m S.B t x ∧
      ‖S.ε‖ * ‖m.A t x‖ ≤ ‖m.A t x *ᵥ S.axis c‖)
    ∨
   ∃ B : ℝ, 1 ≤ B ∧ ‖r - l‖ * B ^ 100 ≤ 1 ∧
     ∀ t ∈ Set.Icc l r, BoundedBy m B t x)

/-- There is a focus dwell of duration `ε^3` and the rest of the
motion can be partitioned into finitely many background intervals. -/
def Schedule (x : AsymptoticVector3) : Prop :=
  ∃ l ∈ m.I, ∃ r ∈ m.I, r - l = S.ε ^ 3 ∧
    (∀ t ∈ Set.Icc l r, Focus S c m t x) ∧
    Relation.ReflTransGen (Background S c m x) m.t₀ l ∧
    Relation.ReflTransGen (Background S c m x) r m.t₁

/-! ## Case geometry -/

variable (P : Case)

theorem norm_freq (i) : ‖freq i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  fin_cases k
  · exact IsUltrametricDist.norm_natCast_le_one 𝓡 _
  · change ‖(i.val : 𝓡) ^ 6‖ ≤ 1
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one 𝓡 _)
  · exact norm_one.le

theorem norm_slope (s) : ‖slope s‖ ≤ 1 := by
  rw [slope]
  split
  · simp
  · exact IsUltrametricDist.norm_natCast_le_one 𝓡 _

theorem norm_direction (i s) : ‖direction i s‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  fin_cases k
  · exact norm_slope _
  · exact norm_one.le
  · change ‖-(freq i 0 * slope s + freq i 1)‖ ≤ 1
    rw [norm_neg]
    have hf (j) := (norm_le_pi_norm _ j).trans (norm_freq i)
    exact um_add (um_mul_left (hf _) (norm_slope _)) (hf _)

theorem Case.norm_X : ‖P.X‖ = 1 := by
  refine le_antisymm (norm_direction ..) ?_
  simpa only [show P.X 1 = 1 from rfl, norm_one] using norm_le_pi_norm P.X 1

theorem Case.norm_ξ : ‖P.ξ‖ ≤ 1 := norm_freq _

theorem Case.norm_h : ‖P.h‖ ≤ 1 := by
  rw [h]; split <;> simp

end Dwell

/-- Focusing hypothesis on the nominal aperture motion. -/
def Illuminates [Scale] (a : Aperture) (m : Motion) : Prop :=
  ∃ S, ∀ c, ∀ x ∈ a.domain, Dwell.Schedule S c m x

end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes

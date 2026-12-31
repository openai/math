module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Steep
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Scalar

/-!
# Local Wing blocks and crossings

We pad ρ by the identity, to express the peek-to-decoder matrix and
étale coordinates for the local extension used in period tests. Unlike
the subrepresentation the local extension needn't extend to the global
group: its crossing matrices acquire an off-diagonal block.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Local BKF Matrix

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {ρ : AbsGal ℚ → Matrix I I ℤ_[p]}

/-- Crossing matrix for absolute representatives x, y. -/
def Shader.crossing (S : Shader p I) (ρ : AbsGal ℚ → Matrix I I ℤ_[p])
    (x y : AbsGal ℚ) (g : Gp p) : Matrix I I ℤ_[p] :=
  ρ x * S.ρ g * ρ y⁻¹

theorem Shader.crossing_eq (S : Shader p I)
    (mul : ∀ g h, ρ (g * h) = ρ g * ρ h)
    (res : ∀ v, ρ ((base p).galMap v) = S.ρ v)
    (x y g) : S.crossing ρ x y g = ρ (x * (base p).galMap g * y⁻¹) := by
  rw [mul, mul, res]
  rfl

open Shader

variable (K : Kit p I)

/-- Padded coefficient matrix. -/
def pad (ρ : AbsGal ℚ → Matrix I I ℤ_[p]) (g : AbsGal ℚ) :
    Matrix K.Wide K.Wide ℤ_[p] := fromBlocks (ρ g) 0 0 1

theorem continuous_pad (h : Continuous ρ) : Continuous (pad K ρ) := by
  apply continuous_matrix
  rintro (i|i) (j|j)
  · exact h.matrix_elem _ _
  all_goals exact continuous_const

theorem pad_inv (h : ∀ g, ρ g * ρ g⁻¹ = 1) (g) :
    pad K ρ g * pad K ρ g⁻¹ = 1 := by
  simp [pad, fromBlocks_multiply, h]

omit [Fintype I] [DecidableEq I] in
private theorem shows_block {m : ℕ} {A : Matrix I I (Light p)}
    {f} (h : Shows m A f) (J : Type) [DecidableEq J] :
    Shows m (fromBlocks A 0 0 (1 : Matrix J J (Light p)))
      (fun x ↦ fromBlocks (f x) 0 0 1) := by
  intro x
  rw [onRay, fromBlocks_map, fromBlocks_map]
  simp only [mmap_zero, mmap_one]
  rw [CongMat.iff_red, fromBlocks_map, fromBlocks_map,
    ← CongMat.iff_red.mp (h x)]

theorem sheen_pad (hc : Continuous ρ) (m) :
    CongMat ((p : Light p) ^ m) (sheen (pad K ρ) m) (fromBlocks (sheen ρ m) 0 0 1) :=
  (shows_sheen (continuous_pad K hc) m).agree (shows_block (shows_sheen hc m) K.Pos)

variable {K} {W : K.Wing} (w : W.Sound.{0})
include w

theorem wing_Q (c) : (ofKit W.over).Q c = (ofKit K).Q c := by
  rw [Q_leg, Q_leg]
  exact congrArg (leg p 0 c ^ ·) w.n

theorem wing_P (a) : ∃ b, (ofKit W.over).P a =
    fromBlocks ((ofKit K).P a) b 0 ((ofKit K).Q a • 1) := by
  have he (x : Ray p) : ∃ b,
      ((ofKit W.over).P a).map (Steps.eval x) =
      fromBlocks (((ofKit K).P a).map (Steps.eval x)) b 0
        (((ofKit K).Q a • 1 : Matrix K.Pos K.Pos (Light p)).map (Steps.eval x)) := by
    rw [map_P, map_P, mmap_smul, mmap_one]
    have h := w.up (j := ix p a x) bot_le
    rw [jump_bot] at h
    exact h
  refine ⟨((ofKit W.over).P a).toBlocks₁₂, eq_light_matrix fun x ↦ ?_⟩
  obtain ⟨b,hb⟩ := he x
  rw [fromBlocks_map, mmap_zero, hb, fromBlocks_inj]
  refine ⟨rfl, ?_, rfl,rfl⟩
  exact congrArg Matrix.toBlocks₁₂ hb.symm

theorem wing_steep (hc : Continuous ρ) (a m) :
    ∃ b, CongMat ((p : Light p) ^ m) ((ofKit W.over).steep (pad K ρ) a m)
      (fromBlocks ((ofKit K).steep ρ a m) b 0 ((ofKit K).Q a • 1)) := by
  obtain ⟨b,hb⟩ := wing_P w a
  refine ⟨b, ?_⟩
  rw [steep, hb]
  apply (CongMat.refl.mul
    (sheen_pad (ρ := fun g ↦ ρ g⁻¹) K (hc.comp continuous_inv) m)).trans
  simp [fromBlocks_multiply, steep]
  exact .refl

theorem wing_crossing (ρ : AbsGal ℚ → Matrix I I ℤ_[p]) (x y g) :
    (ofKit W.over).crossing (pad K ρ) x y g =
      fromBlocks ((ofKit K).crossing ρ x y g) (ρ x * W.cocycle g) 0 1 := by
  simp [crossing, pad, ofKit, w.ρ, fromBlocks_multiply]

omit w in
def side (p : ℕ) [Fact p.Prime] (a : AbsGal ℚ) : AbsGal ℚ :=
  (Face.orbit p a).side

omit w in
theorem side_speaker (p : ℕ) [Fact p.Prime] (a b : AbsGal ℚ) :
    side p a * (base p).galMap (speaker p a * (speaker p b)⁻¹) *
      (side p b)⁻¹ = a * b⁻¹ := by
  simp [side, galMap_speaker, mul_assoc]

omit w in
def curl (W : K.Wing) (ρ : AbsGal ℚ → Matrix I I ℤ_[p]) (a b : AbsGal ℚ) :=
  ρ (side p a) * W.cocycle (speaker p a * (speaker p b)⁻¹)

theorem wing_curl
    (mul : ∀ g h, ρ (g * h) = ρ g * ρ h)
    (res : ∀ v, ρ ((base p).galMap v) = K.ρ v) (a b : AbsGal ℚ) :
    (ofKit W.over).crossing (pad K ρ) (side p a) (side p b)
      (speaker p a * (speaker p b)⁻¹) =
        fromBlocks (ρ (a * b⁻¹)) (curl W ρ a b) 0 1 := by
  rw [wing_crossing w, crossing_eq _ mul res, side_speaker]
  rfl

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP

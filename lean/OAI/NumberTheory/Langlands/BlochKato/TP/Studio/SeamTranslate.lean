module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
import Mathlib.MeasureTheory.Group.Integral

/-!
# Time shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Multiplicative

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {K : OpenNormalSubgroup G}

/-- Advance time, leaving color unchanged. -/
def advance {A : Type*} (t : ℝ) (z : TimeGroup A) : TimeGroup A := (ofAdd (z.1.toAdd+t), z.2)

@[simp] theorem advance_time {A : Type*} (t : ℝ) (z : TimeGroup A) :
    (advance t z).1.toAdd = z.1.toAdd + t := rfl

@[simp] theorem advance_advance {A : Type*} (s t : ℝ) (z : TimeGroup A) :
    advance s (advance t z) = advance (t+s) z := by simp [advance, add_assoc]

@[simp] theorem advance_zero {A : Type*} (z : TimeGroup A) : advance 0 z = z := by
  simp [advance]

theorem Factors.advance {A : Type*} {f : TimeGroup G → A} (h : Factors f K) (t : ℝ) :
    Factors (fun z => f (advance t z)) K :=
  fun _ g k hk => h _ g k hk

omit [Group G] [TopologicalSpace G] in
theorem Across.translate {a : ℝ} {j : ℕ} {f : TimeGroup G → ℝ} {C : ℝ}
    (h : Across (cone a) j f C) (ha : 0 ≤ a) (t : ℝ) :
    Across (cone a) j (fun z => f (advance (-t) z)) (exp (cone a t) * C) :=
  fun g => (h g).translate ha t

namespace Seam

private def tr (t : ℝ) (p : Seam G) : Seam G :=
  ofBal (fun z => p.bal (advance (-t) z))
    (by obtain ⟨K, hK⟩ := p.exists_level; exact ⟨K, hK.bal.advance _⟩)
    (fun j => ⟨_, (p.bound j).translate (by norm_num) t⟩)

private theorem bal_tr (t : ℝ) (p : Seam G) :
    (tr t p).bal = fun z => p.bal (advance (-t) z) := bal_ofBal ..

/-- Translation of the balanced profile. -/
@[no_expose] def translate (t : ℝ) : Seam G →ₗ[ℝ] Seam G where
  toFun := tr t
  map_add' p q := bal_injective (by rw [bal_tr, map_add, map_add, bal_tr, bal_tr]; rfl)
  map_smul' r p := bal_injective (by rw [bal_tr, map_smul, map_smul, bal_tr]; rfl)

variable (p : Seam G)

theorem bal_translate (t : ℝ) :
    (p.translate t).bal = fun z => p.bal (advance (-t) z) := bal_tr t p

theorem translate_apply (t : ℝ) (z : TimeGroup G) :
    p.translate t z = exp (-(t/2)) * p (advance (-t) z) := by
  rw [(p.translate t).via_bal, bal_translate]
  beta_reduce
  rw [bal_apply, ← mul_assoc, ← Real.exp_add, advance_time]
  ring_nf

@[simp] theorem translate_zero : p.translate 0 = p := by
  ext z
  simp [translate_apply]

@[simp] theorem translate_translate (s t : ℝ) : (p.translate s).translate t = p.translate (s+t) :=
  bal_injective (by simp [bal_translate])

theorem translate_mono (t : ℝ) : Monotone (translate (G := G) t) := by
  intro p q h z
  rw [translate_apply, translate_apply]
  exact mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le

theorem Level.translate {p : Seam G} (h : p.Level K) (t : ℝ) : (p.translate t).Level K := by
  rw [← factors_bal, bal_translate]
  exact h.bal.advance _

theorem size_translate {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 4) (t : ℝ) (j : ℕ) :
    (p.translate t).size a j ≤ exp (cone a t) * p.size a j := by
  apply size_le
  rw [bal_translate]
  exact (p.size_bound ha' j).translate ha t

theorem weight_translate (t : ℝ) (j : ℕ) :
    (p.translate t).weight j ≤ exp (cone 4 t) * p.weight j :=
  p.size_translate (by norm_num) le_rfl t j

theorem flip_translate (t : ℝ) :
    (p.translate t).flip = p.flip.translate (-t) := by
  apply bal_injective
  simp only [bal_flip, bal_translate, neg_neg]
  funext z
  simp [advance, mul_comm]

open _root_.MeasureTheory

variable [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem mass_translate (t : ℝ) :
    (p.translate t).mass = exp (-(t/2)) * p.mass := by
  rw [mass_def, mass_def]
  simp_rw [translate_apply]
  rw [integral_const_mul]
  congr 1
  have he (z : TimeGroup G) : advance (-t) z = z * (ofAdd (-t), 1) :=
    Prod.ext rfl (mul_one _).symm
  simp_rw [he]
  exact integral_mul_right_eq_self p _

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

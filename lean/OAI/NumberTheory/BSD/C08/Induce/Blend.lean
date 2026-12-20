module

public import OAI.NumberTheory.BSD.C08.Induce.Leak

/-!
# Blending upper bounds over a mesh

We have a charge on intervals (grade price above the "slot price" contribution).
Each single grade has charge bounded in terms of a model signal, up to leak.
On a fine mesh, model values times grade lengths are approximated by changes of a
signal primitive; leaks small relative to step lengths.

Deduce: charge on **any** interval (admissible endpoints) is bounded by the
increment of the signal primitive. This uses permanence under interpolation:
even if this interval lies on none of the meshes, we can clamp the mesh
to the interval. The leak bound persists in terms of the original step lengths.
We need the model approximation to hold also on these clamped mesh steps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR Relation

namespace OAI.NumberTheory.BSD
namespace Induce

/-- Clamp to `[a,b]`. -/
def pin {L : Type*} [Lattice L] (a b x : L) := a ⊔ b ⊓ x

section
variable {L : Type*} [Lattice L] {a b : L}

lemma le_pin (a b x : L) : a ≤ pin a b x := le_sup_left

lemma pin_mono (a b : L) : Monotone (pin a b) :=
  fun _ _ h => sup_le_sup le_rfl (inf_le_inf le_rfl h)

lemma pin_bot [OrderBot L] (a b : L) : pin a b ⊥ = a := by simp [pin]
lemma pin_top [OrderTop L] (h : a ≤ b) : pin a b ⊤ = b := by simp [pin, h]

end
end Induce

namespace Rect

open Induce

variable {L M P : Type*} [ValLat L] [BoundedOrder L]
  [ValLat M] [BoundedOrder M] [ValLat P] [BoundedOrder P]
  (R : Rect L M P) (X : P)

def blendSlice (X : P) (a b : L) : P := R.left a ⊔ (X ⊓ R.left b)

theorem blendSlice_self (a : L) : R.blendSlice X a a = R.left a := sup_eq_left.mpr inf_le_right
theorem blendSlice_bot (b : L) : R.blendSlice X ⊥ b = X ⊓ R.left b := by simp [blendSlice]
theorem blendSlice_top (a : L) : R.blendSlice X a ⊤ = R.left a ⊔ X := by simp [blendSlice]

theorem blendSlice_sup {a b c : L} (h : a ≤ b) :
    R.blendSlice X a c ⊔ R.left b = R.blendSlice X b c := by
  rw [blendSlice, sup_right_comm, sup_eq_right.mpr (R.left_mono h)]
  rfl

theorem blendSlice_inf [Strict P] {a b c : L} (h : a ≤ b) (g : b ≤ c) :
    R.blendSlice X a c ⊓ R.left b = R.blendSlice X a b := by
  rw [blendSlice, sup_inf_assoc_of_le _ (R.left_mono h), inf_assoc,
    inf_eq_right.mpr (R.left_mono g)]
  rfl

/-- Blending upper bound on a filtered rectangle.

Think `val` = coefficient degree as function of label,
`D` = degree on left multiplied by coefficient rank, and
`S` = signal (`val`) integrated on labels.
-/
theorem blend [Strict P] (h : ℝ)
    (adm : L → Prop) (ok : P → Prop)
    (D S : L → ℝ) (F : P → ℝ)
    {Z : Type*} (eligible : Z → Prop) (model : Z → M) (val : Z → ℝ)
    (hx : ∀ a, len (X ⊓ R.left a) ≤ len a * h)
    (hpin : ∀ a b u, adm a → adm b → adm u → adm (pin a b u))
    (hadm : ∀ a, adm a → ok (R.left a) ∧ R.Balanced X h a)
    (hsuper : ∀ x y, ok x → ok y →
      ok (x ⊓ y) ∧ ok (x ⊔ y) ∧ F x + F y ≤ F (x ⊔ y) + F (x ⊓ y))
    (hgrade : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ z, eligible z → ∀ a b, adm a → adm b → a ≤ b → ok (R.blendSlice X a b) →
        F (R.blendSlice X a b) ≤ F (R.left a) + (D b - D a) +
          (val z + ε) * (len b - len a) + C * R.leak X a b (model z))
    (hmesh : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ReflTransGen
      (fun u v => adm u ∧ adm v ∧ u ≤ v ∧ ∃ z, eligible z ∧
        R.leak X u v (model z) ≤ δ * (len v - len u) ∧
        ∀ a b, adm a → adm b → a ≤ b →
          (val z - ε) * (len (pin a b v) - len (pin a b u)) ≤
            S (pin a b v) - S (pin a b u)) ⊥ ⊤)
    {a b : L} (ha : adm a) (hb : adm b) (hab : a ≤ b) :
    ok (R.blendSlice X a b) →
    F (R.blendSlice X a b) ≤ F (R.left a) + (D b - D a) + (S b - S a) := by
  intro ho
  refine le_eps (2 * (len b - len a) + (len (⊤ : L) - len (⊥ : L))) fun ε he => ?_
  obtain ⟨C, hC, g⟩ := hgrade ε he
  let δ := ε / (C + 1)
  have hδ : C * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < C + 1)).mpr (by linarith only [he])
  have hr := hmesh ε δ he (by unfold δ; positivity)
  revert ho
  rw [← pin_top hab]
  generalize (⊤ : L) = v at hr ⊢
  induction hr with
  | refl => simp [pin_bot, blendSlice_self]
  | @tail u v _ step ih =>
    obtain ⟨hu, hv, huv, z, hz, leak, sig⟩ := step
    have hu' := hpin _ _ _ ha hb hu
    have hv' := hpin _ _ _ ha hb hv
    have au := le_pin a b u
    have uv := pin_mono a b huv
    intro ho
    have split := hsuper _ _ ho (hadm _ hu').1
    rw [R.blendSlice_inf X au uv, R.blendSlice_sup X au] at split
    have hi := ih split.1
    have hg := g z hz _ _ hu' hv' uv split.2.1
    have cost : C * R.leak X (pin a b u) (pin a b v) (model z)
        ≤ ε * (len v - len u) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hδ (sub_nonneg.mpr (len_mono huv)))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((R.leak_clamp X hx (hadm _ ha).2 (hadm _ hb).2 u (hadm _ hv).2 _).trans leak) hC
    linarith only [hi, hg, cost, sig a b ha hb hab, split.2.2]

end Rect
end OAI.NumberTheory.BSD

module

public import OAI.NumberTheory.Langlands.HilbRep.ASmooth
public import OAI.NumberTheory.Langlands.HilbRep.Semi
public import OAI.NumberTheory.Langlands.HeightDefs
public import OAI.NumberTheory.Langlands.MGL.Split

/-!
# Automorphic realizations of adelic Hilbert representations

See also `RealizationBasic` (continuity).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

namespace HilbRep

variable (π : HilbRep (MGL n (Adele F)))

/-- Archimedean smooth vector seminorms. -/
def aSemi (d : ℕ) : Seminorm ℂ π.ASmooth :=
  (π.arch.semi d).comp π.aSub.subtype

lemma aSemi_apply (d : ℕ) (v : π.ASmooth) :
    π.aSemi d v = π.arch.semi d v.val := rfl

/-- Bound for a linear functional on smooth vectors, polynomial in level.
`aLevel m` is used for each positive integer m (not m=0). -/
def IsSobolev (d : ℕ) (C : ℝ) (ℓ : π.ASmooth →ₗ[ℂ] ℂ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ v ∈ π.aLevel m, ‖ℓ v‖ ≤ C * m ^ d * π.aSemi d v

end HilbRep

/-- The split positive reals act trivially. -/
def HilbRep.Split (π : HilbRep G) : Prop :=
  ∀ t, π.ρ (MGL.split n F t) = 1

/-- A map to automorphic forms, via an evaluation functional at 1.
Assumes neither injectivity, nor unitarity, nor central character. -/
structure AutoRealization (π : HilbRep G) where
  eval : π.ASmooth →ₗ[ℂ] ℂ
  rational_eval (γ) (v) : eval (π.aρ (rat γ) v) = eval v
  bound : ∃ d C, 0 < C ∧ π.IsSobolev d C eval

namespace AutoRealization

variable {π : HilbRep (MGL n (Adele F))} (r : AutoRealization π)

/-- Automorphic form corresponding to a smooth vector. -/
def form : π.ASmooth →ₗ[ℂ] (G → ℂ) where
  toFun v g := r.eval (π.aρ g v)
  map_add' _ _ := funext fun _ => by simp only [map_add, Pi.add_apply]
  map_smul' _ _ := funext fun _ => by simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

lemma form_apply (v : π.ASmooth) (g : G) :
    r.form v g = r.eval (π.aρ g v) := rfl

@[simp]
lemma form_one (v : π.ASmooth) :
    r.form v 1 = r.eval v := by rw [form_apply, map_one]; rfl

lemma form_mul (v : π.ASmooth) (g h : G) :
    r.form v (g * h) = r.form (π.aρ h v) g := by
  rw [form_apply, map_mul]
  rfl

lemma rational (v : π.ASmooth) (γ : MGL n F) (g : G) :
    r.form v (rat γ * g) = r.form v g := by
  rw [form_mul, form_apply, rational_eval, form_apply]

lemma split_inv (hs : π.Split) (v : π.ASmooth) (t) (g : G) :
    r.form v (split n F t * g) = r.form v g := by
  have he : π.aρ (split n F t) v = v := by
    apply π.aVal_injective
    rw [π.aVal_aρ, hs t]
    rfl
  rw [(split_commute ..).eq, form_mul, he]

lemma level {m : ℕ} {v : π.ASmooth} (hv : v ∈ π.aLevel m) (g : G)
    (k : G) (hk : k ∈ levelK n F m) :
    r.form v (g * k) = r.form v g := by
  rw [form_mul, (π.mem_aLevel_iff.mp hv) k hk]

end AutoRealization

/-- Polynomial cost to translate a functional by a group element `g`. -/
class HaveAutoGrowth : Prop where
  translate_bound (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n]
    (d : ℕ) :
    ∃ (D : ℕ) (B : ℝ), 0 < B ∧
      ∀ {π : HilbRep (MGL n (Adele F))}, π.Unitary →
      ∀ {C : ℝ}, 0 ≤ C → ∀ {ℓ}, π.IsSobolev d C ℓ →
      ∀ g (m : ℕ), 0 < m → ∀ v ∈ π.aLevel m,
        ‖ℓ (π.aρ g v)‖ ≤ C * B * height g ^ D * m ^ d * π.aSemi d v

/-- Uniform moderate growth. The constants work on the whole realization,
including after applying any right differential operator (represented by
changing the smooth vector). -/
lemma AutoRealization.growth [HaveAutoGrowth] [NeZero n] {π : HilbRep G}
    (r : AutoRealization π) (hu : π.Unitary) :
    ∃ (d D : ℕ) (C : ℝ), 0 < C ∧ ∀ (m : ℕ), 0 < m → ∀ v ∈ π.aLevel m, ∀ g,
      ‖r.form v g‖ ≤ C * height g ^ D * m ^ d * π.aSemi d v := by
  obtain ⟨d, C, hC, h⟩ := r.bound
  obtain ⟨D, B, hB, hh⟩ := HaveAutoGrowth.translate_bound n F d
  exact ⟨d, D, C * B, mul_pos hC hB, fun m hm v hv g => hh hu hC.le h g m hm v hv⟩

end OAI.NumberTheory.Langlands

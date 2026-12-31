module

public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.MGL.ClassDet
public import OAI.NumberTheory.Langlands.MGL
public import OAI.NumberTheory.Langlands.HeckeChar.GlobalExponent
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Duality and unitary twisting for cusp representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands

open _root_.MeasureTheory
open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

namespace MGL

variable {f : MGL n (Adele F) → ℂ} {τ : HilbDual (MGL n (Adele F))}

lemma IsCuspidal.conjugate (hf : IsCuspidal f) : IsCuspidal (fun g => conj (f g)) := by
  intro a b h ha hb g
  rw [integral_conj, hf _ _ _ ha hb, map_zero]

lemma l2Corr_conj (f : G → ℂ) (g : G) :
    l2Corr (fun x => conj (f x)) g = conj (l2Corr f g) := by
  rw [l2Corr, l2Corr, ← integral_conj]
  simp only [map_mul]

lemma Witness.dual (hf : Witness τ f) :
    Witness τ.dual (fun g => conj (f g)) where
  continuous := hf.continuous.star
  rational γ g := congrArg _ (hf.rational γ g)
  phase t := by
    obtain ⟨z, hz, hz'⟩ := hf.phase t
    exact ⟨conj z, by rw [Complex.norm_conj, hz], fun g => by rw [hz', map_mul]⟩
  memLp := hf.memLp.star
  cusp := hf.cusp.conjugate
  coeff := by
    rw [HilbDual.diagonal_dual]
    exact ⟨_, hf.coeff, funext fun g => (l2Corr_conj f g).symm⟩
  nonzero := by rw [l2Corr_conj]; exact (map_ne_zero _).2 hf.nonzero

lemma classDet_unipotent {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
    (u : s.unipotent (Adele F)) : classDet n F u = 1 := by
  rw [classDet_apply, s.det_of_mem_unipotent u.2, map_one]

lemma IsCuspidal.twist (hf : IsCuspidal f) (χ : HeckeChar F) :
    IsCuspidal (fun g => (χ (classDet n F g) : ℂ) * f g) := by
  intro a b h ha hb g
  simp only [map_mul (classDet n F), classDet_unipotent, one_mul]
  rw [integral_const_mul, hf a b h ha hb, mul_zero]

lemma l2Corr_twist (f : G → ℂ) (ω : G →ₜ* ℂˣ) (hω : ω.IsUnitary) (g : G) :
    l2Corr (fun x => (ω x : ℂ) * f x) g = (ω g : ℂ) * l2Corr f g := by
  rw [l2Corr, l2Corr, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [map_mul, map_mul, Units.val_mul]
  calc
    _ = (conj (ω x : ℂ) * (ω x : ℂ)) * ((ω g : ℂ) * (conj (f x) * f (x * g)) : ℂ) := by ring
    _ = _ := by rw [Complex.conj_mul', hω, Complex.ofReal_one, one_pow, one_mul]

lemma Witness.twist (hf : Witness τ f) (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    Witness (τ.twist (χ.comp (classDet n F)) (fun _ => hχ _))
      (fun g => (χ (classDet n F g) : ℂ) * f g) := by
  let ω := χ.comp (classDet n F)
  have hω : ω.IsUnitary := fun _ => hχ _
  let k (g) := (ω g : ℂ) * f g
  have hc : Continuous k :=
    (Units.continuous_val.comp ω.continuous).mul hf.continuous
  refine ⟨hc, ?_, ?_, ?_, hf.cusp.twist χ, ?_, ?_⟩
  · intro γ g
    rw [hf.rational, map_mul, classDet_rat, one_mul]
  · intro t
    obtain ⟨z, hz, hz'⟩ := hf.phase t
    refine ⟨(ω (split n F t) : ℂ) * z, by rw [norm_mul, hω, hz, one_mul], fun g => ?_⟩
    change (ω _ : ℂ) * f _ = _ * ((ω _ : ℂ) * f _)
    rw [map_mul, Units.val_mul, hz', mul_mul_mul_comm]
  · change MemLp k _ _
    refine hf.memLp.mono hc.aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
    dsimp only [k]
    rw [norm_mul, hω, one_mul]
  · erw [HilbDual.diagonal_twist]
    exact ⟨_, hf.coeff, funext fun g => (l2Corr_twist f ω hω g).symm⟩
  · change l2Corr k 1 ≠ 0
    unfold k
    rw [l2Corr_twist f ω hω]
    exact mul_ne_zero (ω 1).ne_zero hf.nonzero

end MGL

open Langlands.MGL

namespace UCusp

/-- Contragredient. -/
def dual (π : UCusp F n) : UCusp F n where
  base := π.base.dual
  occurs := by obtain ⟨_, h⟩ := π.occurs; exact ⟨_, h.dual⟩

/-- Twist by a unitary Hecke character via determinant. -/
def twist (π : UCusp F n) (χ : HeckeChar F) (hχ : χ.IsUnitary) : UCusp F n where
  base := π.base.twist (χ.comp (classDet n F)) (fun _ => hχ _)
  occurs := by obtain ⟨_, h⟩ := π.occurs; exact ⟨_, h.twist χ hχ⟩

lemma base_dual (π : UCusp F n) : π.dual.base = π.base.dual := rfl

lemma base_twist (π : UCusp F n) (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    (π.twist χ hχ).base = π.base.twist (χ.comp (classDet n F)) (fun _ => hχ _) := rfl

/-- Twist by `|det|^{it}`. -/
def shift (π : UCusp F n) (t : ℝ) : UCusp F n :=
  π.twist (HeckeChar.normPow F (Complex.I * t)) (fun x => by rw [HeckeChar.norm_normPow]; simp)

lemma base_twist' (π : UCusp F n) (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    (π.twist χ hχ).base = π.base.detTwist χ.onIdele (fun _ => hχ _) := rfl

/-- Central character as a Hecke character. -/
def central (π : UCusp F n) : HeckeChar F :=
  Classical.epsilon fun χ => χ.onIdele = π.base.central

end UCusp

end OAI.NumberTheory.Langlands

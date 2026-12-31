module

public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
public import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Periodic

/-!
# Chebyshev exchange

Collect Loans by internal summation and space integration.
The exchange lemmas only require NI (and uniform support if applicable)
over one closed interval in the slit, useful also with varying costs
or when passing to limits.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol

variable [Scale]

variable {a r : ℝ}

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

namespace Ellipse
variable {P : Type} {P₀ : ℕ → Type} [Model P P₀] {S : Set P}
variable [ModelVectorSpace Y Y₀]

private theorem ni_mix (h : Ellipse a r) {f : P → 𝓡 → Y}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (S ×ˢ ellPane a)) (k : 𝓡) :
    NearlyInternalOn (fun p => ((2 * cpi)⁻¹ * ccos (k * p.2)) • f p.1 (fixed a * ccos p.2))
      (S ×ˢ uIcc 0 (2 * cpi)) :=
  NearlyInternalOn.smul ((NearlyInternalOn.const _).mul
    ((NearlyInternalOn.const _).mul NearlyInternalOn.id.snd).ccos)
    (hf.compRight ((NearlyInternalOn.const _).mul NearlyInternalOn.id.ccos) (fun t _ => h.mem_pane t))

theorem ni_cheb (h : Ellipse a r) {f : P → 𝓡 → Y}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (S ×ˢ ellPane a)) (k : 𝓡) :
    NearlyInternalOn (fun p => cheb (f p) a k) S :=
  NearlyInternalOn.intervalIntegral_const (h.ni_mix hf k)

theorem cheb_zero (h : Ellipse a r) {f : 𝓡 → Y} (hf : ∀ t ∈ ellPane a, f t = 0) (k : 𝓡) :
    cheb f a k = 0 := by
  simp [cheb, cosCoef, fun t => hf _ (h.mem_pane t)]

theorem cheb_isum (h : Ellipse a r) {u v : 𝓡} {f : 𝓡 → 𝓡 → Y}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (irange u v ×ˢ ellPane a)) (k : 𝓡) :
    cheb (fun x => isum u v (fun t => f t x)) a k = isum u v (fun t => cheb (f t) a k) := by
  simp only [cheb, cosCoef]
  rw [← intervalIntegral_isum]
  · exact intervalIntegral_congr fun x _ => (isum_smul (hf.holdRight (h.mem_pane x)) _).symm
  · exact (h.ni_mix hf k).swapPair

theorem cheb_spaceIntegral {d : ℕ} (h : Ellipse a r) {f : AsymptoticVector d → 𝓡 → Y}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (univ ×ˢ ellPane a))
    (hb : UniformSupportOn (fun p => f p.2 p.1) (ellPane a)) (k : 𝓡) :
    cheb (fun t => spaceIntegral (fun x => f x t)) a k =
      spaceIntegral (fun x => cheb (f x) a k) := by
  obtain ⟨R, hb⟩ := hb
  simp only [cheb, cosCoef]
  rw [spaceIntegral_intervalIntegral _]
  · exact intervalIntegral_congr fun t _ => (spaceIntegral_smul ⟨hf.holdRight (h.mem_pane t), R,
      hb _ (h.mem_pane t)⟩ _).symm
  · refine ⟨R, fun t _ x hx => ?_⟩
    exact smul_eq_zero_of_right _ (hb _ (h.mem_pane t) _ hx)
  · exact h.ni_mix hf k

end Ellipse

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
variable {S : Sheet X} {A : ℝ}

theorem LineExtensionBound.of_cheb {f : X → Y} (ha : 0 ≤ A) (hf : NearlyInternalOn f S.dom)
    (hb : ∀ ⦃x v⦄, Ray S x v → Cheb (fun t => f (x + t • v)) A) :
    LineExtensionBound S f A :=
  LineExtensionBound.mk' ha hf fun _ _ hr => fare_iff.mpr
    ⟨ha, hf.comp ((NearlyInternalOn.const _).add (NearlyInternalOn.id.smul (.const _)))
      (fun _ ht => hr.stays _ ht), hb hr⟩

theorem LineExtensionBound.isum {u v : 𝓡} {f : X → 𝓡 → Y}
    (hn : NearlyInternalOn (fun p => f p.1 p.2) (S.dom ×ˢ irange u v))
    (ha : 0 ≤ A) (hf : ∀ t ∈ irange u v, LineExtensionBound S (fun x => f x t) A) :
    LineExtensionBound S (fun x => isum u v (f x)) (‖isize u v‖ * A) := by
  refine LineExtensionBound.of_cheb (mul_nonneg (norm_nonneg _) ha) (NearlyInternalOn.isum hn)
    (fun x w hr a r h k hk => ?_)
  let g := fun t (s : 𝓡) => f (x + s • w) t
  have hg : NearlyInternalOn (fun p => g p.1 p.2) (irange u v ×ˢ ellPane a) :=
    (hn.compLeft ((NearlyInternalOn.const x).add (NearlyInternalOn.id.smul (.const w)))
      (fun _ hp => hr.stays _ (h.sub hp))).swapPair
  change ‖MovingDomain.cheb (fun s => AsymptoticField.isum u v (fun t => g t s)) a k‖ ≤ _
  rw [h.cheb_isum (f := g) hg, mul_assoc]
  exact norm_isum_bound (h.ni_cheb (f := g) hg k) (fun t ht => ((hf t ht).fare hr).cheb h hk)

theorem LineExtensionBound.spaceIntegral {d : ℕ} {f : X → AsymptoticVector d → Y}
    (hn : NearlyInternalOn (fun p => f p.1 p.2) (S.dom ×ˢ univ)) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ x ∈ S.dom, ∀ z, R < ‖z‖ → f x z = 0)
    (hf : ∀ z, LineExtensionBound S (fun x => f x z) A) :
    LineExtensionBound S (fun x => spaceIntegral (f x)) (R ^ d * A) := by
  refine LineExtensionBound.of_cheb (mul_nonneg (pow_nonneg hR _) (hf 0).nonneg)
    (NearlyInternalOn.spaceIntegral hn ⟨R, hs⟩) (fun x w hr a r h k hk => ?_)
  let g := fun z (s : 𝓡) => f (x + s • w) z
  have hg : NearlyInternalOn (fun p => g p.1 p.2) (univ ×ˢ ellPane a) :=
    (hn.compLeft ((NearlyInternalOn.const x).add (NearlyInternalOn.id.smul (.const w)))
      (fun _ hp => hr.stays _ (h.sub hp))).swapPair
  have hb (s) (hs' : s ∈ ellPane a) (z) (hz : R < ‖z‖) : g z s = 0 :=
    hs _ (hr.stays _ (h.sub hs')) z hz
  change ‖MovingDomain.cheb (fun s => SpatialIntegral.spaceIntegral (fun z => g z s)) a k‖ ≤ _
  rw [h.cheb_spaceIntegral (f := g) hg ⟨R, hb⟩, mul_assoc]
  exact norm_spaceIntegral_le (h.ni_cheb (f := g) hg k) hR
    (fun z hz => h.cheb_zero (fun s hs' => hb s hs' z hz) k)
    (fun z => ((hf z).fare hr).cheb h hk)

end AsymptoticField.MovingDomain

end

end OAI.Analysis

module

import OAI.NumberTheory.Langlands.BLine.PSHBasic

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Warm
public import OAI.NumberTheory.Langlands.Cyc.Sample

/-! Sustain: mixed length lower bounds from high samples. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open Cyc

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime] {X : N}

namespace Film

open BLine Filter Topology

variable (f : Film p S F) (x : S.pred X) (y : Sb (gen C (F X)))

lemma sustain_ink [PotentialLaw p]
    (wpsh : ∀ {U : Set (BLine (K p))}, IsOpen U → U ⊆ punct p →
      ∀ {d : K p → ℝ}, HarmOn U d → (∀ z, pt z ∈ U → 0 ≤ d z) →
      WPSHOn U (fun z => -f.ink x y z (d z)))
    (j : f.Jump x)
    (b : ℝ) (ha : ∀ A : ℝ, ∃ z, A < v z ∧ ∀ d, 0 < d → b*d ≤ f.ink x y z d)
    {z} (hz : Good z) (d : ℝ) (hd : 0 < d) :
    b*d ≤ f.ink x y z d := by
  apply le_of_forall_pos_le_add
  intro η hη
  set ε := η / d
  obtain ⟨c, hc, hj⟩ := j ε (div_pos hη hd)
  obtain ⟨a, ha₀, ha₁⟩ := exists_between hz.vpos
  obtain ⟨J, hJ⟩ := exists_jumps (fun z => ∀ t, 0 < t → b*t ≤ f.ink x y z t)
    (fun A => (ha A).imp fun _ => And.symm) ha₀ ha₁ (inv_pos.mpr hc) hd
  let g (z : K p) (t : ℝ) := -f.ink x y z t + (b-ε)*t
  have hg : WidthTest (band p a) (c⁻¹*J.cap) g := by
    constructor
    · refine ⟨|b-ε| * (c⁻¹*J.cap), fun z _ t ht => ?_⟩
      exact (add_le_of_nonpos_left (neg_nonpos.mpr (rk_nonneg _))).trans
        (mul_le_mul (le_abs_self _) ht.2.le ht.1.le (abs_nonneg _))
    · intro x' hx w hw hw'
      obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp
        ((((isOpen_punct p).eventually_mem (band_subset ha₀.le hx)).and hw.eventually).and
          (hw.continuousAt.eventually (lt_mem_nhds hw'.1)))
      have h₁ : HarmOn U w := fun _ h => (hU h).1.2
      have h₂ : ∀ z, pt z ∈ U → 0 ≤ w z := fun z h =>
        (hU h).2.le.trans_eq (h₁ _ h).extend_pt
      exact ((wpsh ho (fun _ h => (hU h).1.1) h₁ h₂) x' hxU).add
        (hw.const_mul (b-ε)).wpshAt
  have hs : J.Hits g := by
    intro i u hu _ q _ hq t ht
    have hct := hq.mono ((lt_inv_mul_iff₀ hc).mp ht.2).le
    have he : f.ink x y (J.x i) t - f.ink x y u t ≤ ε*t := by
      refine ((le_abs_self _).trans (abs_rk_sub_le_rdist ..)).trans ?_
      have h := dist_sup_add_dist_inf (f.cut u t x) (genRed t y)
        (f.cut (J.x i) t x) (genRed t y)
      rw [dist_self,add_zero] at h
      rw [← dist_eq_rdist, dist_comm]
      exact ((le_add_of_nonneg_left dist_nonneg).trans h).trans
        (hj hu (J.good i) ht.1 hct)
    unfold g
    linarith [hJ i t ht.1]
  have h := J.sample hg hs le_rfl ⟨hd,le_rfl⟩
  unfold g at h
  rw [sub_mul, show ε*d=η from div_mul_cancel₀ _ hd.ne'] at h
  linarith

end Film
end OAI.NumberTheory.Langlands.ArithmeticShtukas

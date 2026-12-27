module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Dedekind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Clear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedOrder

/-!
# From the cleared function to the finite L-function; boundary of the trivial case
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
open Common ArtinRep NumberField Complex Filter Topology

variable {f : MFunc} {L : ℂ → ℂ} {n p q : ℕ} {c : ℝ}

theorem finite_matches
    (h : ∀ s, 1 < s.re → f s = (s*(s-1))^n * arch p q c s * L s) :
    Matches L (invArch p q c * ((poleFactor n)⁻¹ * f)) := by
  intro s hs
  have h₀ : 0 < s.re := by linarith
  have hp := poleFactor_right n hs
  rw [mul_apply_left (ord_invArch _ _ _ h₀), invArch_apply,
    mul_apply_left (by simp [hp]), inv_apply,
    h s hs, ← poleFactor_apply, mul_assoc ((poleFactor n) _),
    inv_mul_cancel_left₀ (ord_zero.mp hp), inv_mul_cancel_left₀ (arch_ne _ _ _ h₀)]

theorem finite_ord
    (h : ∀ s, 1 < s.re → f s = (s*(s-1))^n * arch p q c s * L s)
    {s : ℂ} (hs : 0 < s.re) :
    (continuation L).ord s = f.ord s - if s = 1 then n else 0 := by
  have hne : s ≠ 0 := by rintro rfl; simp at hs
  rw [continuation_eq (finite_matches h), ord_mul, ord_invArch _ _ _ hs, zero_add, ord_mul,
    ord_inv, poleFactor_ord, _root_.ite_eq_right hne, zero_add, neg_add_eq_sub]

variable (K : Type) [Field K] [NumberField K] [Places K]

theorem trivial_at_one (hf : 0 ≤ f.ord 1)
    (h : ∀ s, 1 < s.re → f s = (s*(s-1))^1 * arch p q c s * (triv K).euler.L s) :
    f 1 = arch p q c 1 * dedekindZeta_residue K := by
  have hs : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.tendsto 1).mono_left
      (show 𝓝[>] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have hf' := (ord_nonneg.mp hf).continuousAt.tendsto.comp hs
  have ha := (arch_analytic p q c (by simp : 0 < (1:ℂ).re)).continuousAt.tendsto.comp hs
  have hg := (hs.mul ha).mul (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  rw [one_mul] at hg
  apply tendsto_nhds_unique_of_eventuallyEq hf' hg
  refine eventually_mem_nhdsWithin.mono fun x hx => ?_
  have hx : 1 < (x : ℂ).re := hx
  simp only [Function.comp_apply, h _ hx, triv_L _ hx]
  ring

theorem trivial_boundary (hf : ∀ z, 0 ≤ f.ord z)
    (h : ∀ s, 1 < s.re → f s = (s*(s-1))^1 * arch p q c s * (triv K).euler.L s)
    {s : ℂ} (hs : s.re = 1) : f.ord s = 0 := by
  have h₁ : f.ord 1 = 0 := by
    rw [ord_zero, trivial_at_one K (hf _) h]
    exact mul_ne_zero (arch_ne _ _ _ (by simp))
      (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
  by_cases he : s = 1
  · exact he.symm ▸ h₁
  let g := continuation (triv K).euler.L
  have hm : Matches (triv K).euler.L g := by
    rw [show g = _ from continuation_eq (finite_matches h)]
    exact finite_matches h
  have hg₁ : g.ord 1 = -1 := by rw [finite_ord h (by simp), h₁]; simp
  have hg (z : ℂ) (hz : z.re = 1) (hne : z ≠ 1) : g.ord z = f.ord z := by
    rw [finite_ord h (by linarith)]
    simp [hne]
  rw [← hg s hs he]
  exact mertens_boundary K g hm hg₁.ge (fun z hz hn => by rw [hg z hz hn]; exact hf z) hs he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Optic.RatesLimit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Family.NoArb

/-! Analytic conclusion: the zoom family. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

namespace Optic

open Filter Topology _root_.MeasureTheory Bose NNReal

variable {ι : Type}

open ArithmeticIntersections.Measurements

variable [Fintype ι] {a : ℝ}

theorem free_zero (B : Bundle ι) (c : ℝ≥0) (h : ℝ)
    (le : ∀ x ∈ B.plot.region a, h - c * rad x ≤ B.h - B.c * rad x) :
    (∫ x, gain a B c h x ∂(Λ _)) = 0 := by
  have zero (x) : gain a B c h x = 0 := by
    by_cases hx : x ∈ B.plot.region a
    · have low : h - c * rad x ≤ top B x := (le x hx).trans (le_max_right ..)
      rw [gain,Set.indicator_of_mem hx,max_eq_left (sub_nonpos.mpr low)]
    · exact Set.indicator_of_notMem hx _
  simp [zero]

variable (ha : 0 < a)
include ha

theorem fee_bound (B : Bundle ι) (hc : B.c = 2) (cap : B.plot.capped a)
    (h : ℝ) (le : B.h ≤ h) :
    (∫ x, gain a B 1 h x ∂(Λ _)) ≤ B.plot.fee (Λ _) a (h-B.h) := by
  have i := rad_integrable ha B.plot cap
  have j : IntegrableOn (fun _ => h - B.h) (B.plot.region a) (Λ _) :=
    integrableOn_const (region_finite ha _).ne
  calc
    _ ≤ ∫ x, (B.plot.region a).indicator (fun y => rad y + (h-B.h)) x ∂(Λ _) := by
      refine integral_mono (gain_integrable ha B _ h)
        ((integrable_indicator_iff (region_meas ..)).mpr (i.add j)) ?_
      intro x
      rw [gain]
      by_cases hx : x ∈ B.plot.region a
      · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,NNReal.coe_one]
        have r := ha.trans hx.1
        have h1 : B.h - 2 * rad x ≤ top B x := by
          rw [top,hc,NNReal.coe_ofNat]
          exact le_max_right ..
        exact max_le (by linarith) (by linarith)
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    _ = _ := by
      rw [integral_indicator (region_meas ..),integral_add i j,setIntegral_const,
        smul_eq_mul, Plot.fee, Plot.mass]
      ring

theorem start_gain (P : Plot ι) (base : ℝ) (lo : ∀ x ∈ P.region a, base ≤ -(2*rad x))
    (c : ℝ≥0) (lc : c ≤ 2) :
    (∫ x, gain a (seed P base) c 0 x ∂(Λ _)) = (2-c)*P.mass (Λ _) a := by
  have g : gain a (seed P base) c 0 = (P.region a).indicator (fun x => (2-c)*rad x) := by
    funext x
    simp only [gain,top,NNReal.coe_ofNat,zero_sub]
    by_cases hx : x ∈ P.region a
    · have p : 0 ≤ (2-c)*rad x :=
        mul_nonneg (sub_nonneg.mpr (by exact_mod_cast lc)) (ha.trans hx.1).le
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,max_eq_right (lo x hx),
        show -(c * rad x) - -(2 * rad x) = (2-c)*rad x by ring,max_eq_right p]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx]
  rw [g,integral_indicator (region_meas ..), integral_const_mul, Plot.mass]

variable {A : Type} [Ring A] [Algebra ℚ A] (s : Sky ι A)
  [ScoreAPI] [ScalarAPI] [NuAPI]

def family : Family (Λ (Mom ι)) a A (Grove ι) where
  w := s.market ha
  z := z
  bill := bill a
  nn n := (z_pos n).le
  blank n _ := (s.market ha n).empty s.law.toLaw
  exact_bill D := (s.cash_law ha D).mono fun _ => And.left
  small c := scale_small (ι := ι) c
  free B c h le := by
    have p := mark_rate ha (s.ready ha) B c h
    rwa [free_zero B c h le] at p
  pay B hc cap h le :=
    ⟨_,fee_bound ha B hc cap h le,mark_rate ha (s.ready ha) B 1 h⟩
  init P base _ lo c lc := by
    rw [← start_gain ha P base lo c lc]
    exact mark_rate ha (s.ready ha) _ c 0
  overlap := overlap_rate ha (s.ready ha)

omit ha
include s

public theorem Sky.noArbitrage : NoArbitrage (Λ (Mom ι)) A :=
  Family.noArbitrage (Ω := Grove ι) fun _ ha => ⟨family ha s⟩

end Optic
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Dirichlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Harmonicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cris
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Local

/-!
# Euler comparison for tori
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.CategoryTheory CategoryTheory Set Filter Real MeasureTheory InnerProductSpace
open Common P3.Potential P4 Relative P6.Interpolation
open scoped TensorProduct Topology

variable (B : Basin) {S : Finset Nat.Primes}

/-- Opening another prime, torus case. -/
theorem enlarge_torus (hs : Guarded S) :
    Enlarge S (GS.Gm ℚ).euler (primary B (GS.Gm ℚ) 1) := by
  rw [← GS.eulerCompatible_Gm.proj_one]
  exact enlarge_geo B .one hs (Entry.gm _) GS.eulerCompatible_Gm
    fun p _ => GS.crisCompatible_Gm p

theorem euler_torus (hs : Guarded S) :
    Integrated (GS.Gm ℚ).euler (primary B (GS.Gm ℚ) 1) 0 S := by
  rw [show (0:ℝ) = -1 + 1 by norm_num]
  exact integrated_geo _ .one hs (Entry.gm _) GS.eulerCompatible_Gm.good
    (enlarge_torus B hs)

/-- Euler comparison for any low primary satisfying the enlargement rule. -/
theorem euler_low {E : Euler Nat.Primes} {σ : ℝ} {Y : Primary}
    (hE : E.Good σ) (hl : Y.Low)
    (hs : Guarded S) (hy : Entry S Y) (he : Enlarge S E (raw B Y)) :
    Integrated E (raw B Y) (σ + 1) S := by
  have hd := Windows.estimates_one B hl (Eventually.of_forall
    (fun _ hs hy => raw_plots B hs hy))
  have hn := (P6.sectionPotential_series B S hs Y hy).normalized
  have h := P6.sectionPotential_sparse B S hs Y hy
  rw [← raw_eq ..] at hn h
  exact .of_inputs hE he (hd.rapid S) hn
    h.1 h.2.chart ⟨h.2.discrete,h.2.cubic⟩ hd.growth

private lemma odd (hs : Guarded S) {p : Nat.Primes} (hp : p ∉ S) :
    p.val ≠ 2 := by
  intro e
  have h := hs.spaced p hp
  rw [e,Nat.cast_ofNat] at h
  nlinarith [T₀_large, Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

theorem euler_gaussian (hs : Guarded S) :
    Integrated gaussian (raw B Primary.tate.gauss) 0 S := by
  rw [show (0:ℝ) = -1 + 1 by norm_num]
  have hy : Entry S Primary.tate.gauss :=
    fun _ hp => (Entry.tate S _ hp).gauss (odd hs hp)
  exact euler_low B gaussian_good Primary.low_tate.gauss hs hy fun T ht p hp =>
    Joint.circle_increment B (hs.subset ht) hp (hy.subset ht)
      (odd (hs.subset ht) hp) gaussian (ite_eq_right (odd (hs.subset ht) hp))
      (raw_plots ..) (raw_plots ..)

theorem zeta_ae (hs : Guarded S) :
    restore (GS.Gm ℚ).euler (primary B (GS.Gm ℚ) 1 S) S
      =ᵐ[volume] fun z => log ‖riemannZeta (1+z)‖ :=
  realizes_zeta (euler_torus B hs).restored

theorem gaussian_ae (hs : Guarded S) :
    restore gaussian (raw B Primary.tate.gauss S) S
      =ᵐ[volume] fun z => log ‖DirichletCharacter.LFunction chi (1+z)‖ :=
  realizes_gaussian gaussian_reverse (euler_gaussian B hs).restored

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

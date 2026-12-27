module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Regularize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Atomic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.SplitBase

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Volume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.EllMatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Earn.Match.Float
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Dirichlet

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.FromBinary

/-!
# Split period calibration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Common P4 P5 P3.Potential Real MeasureTheory
open scoped Topology


variable (B : Basin)

open SampleSeed

theorem realizes_split {S : Finset Nat.Primes} (hs : Guarded S) :
    Realizes (restore (GS.Gm ℚ).euler (primary B (GS.Gm ℚ) 1 S) S)
      (GS.Gm ℚ).euler.L 0 := by
  have hr : Realizes (tate.pot B S) (GS.Gm ℚ).euler.L 0 := by
    rw [show 0 = tate.exponent + 1 by norm_num [exponent]]
    exact Split.realizes false B hs
  have he : restore (GS.Gm ℚ).euler (primary B (GS.Gm ℚ) 1 S) S =ᵐ[volume] tate.pot B S := by
    rw [primary_eq_section B _ hs (Entry.gm _)]
    exact tate.restore_coeff B (Split.here false hs) _ GS.Gm.cofIso.symm _
  exact ⟨hr.atomic.congr isOpen_univ (ae_restrict_of_ae he.symm),
    EventuallyEq.trans (ae_restrict_of_ae he) hr.matches_log,
    hr.analytic,hr.nonzero⟩

theorem split_ae {S : Finset Nat.Primes} (hs : Guarded S) :
    restore (GS.Gm ℚ).euler
        (primary B (GS.Gm ℚ) 1 S) S
      =ᵐ[volume] fun z => log ‖riemannZeta (1+z)‖ :=
  realizes_zeta (realizes_split B hs)

theorem bsd_split_given (E : EC ℚ) (hp : E.HasPeer) : Goal E := by
  classical
  let B := Basin.chosen
  obtain ⟨T,hg,ht⟩ := hp
  obtain ⟨S,e,t⟩ := ((ell E).eventually_here.and (ell T).eventually_here).exists
  apply EC.Earn.common B {E,T} e.1 (by simpa using And.intro e.2 t.2)
  intro _ fam
  let a := fam E (by simp) ⟨_,hg,ht⟩
  let b := fam T (by simp) (EC.hasPeer_zero ht)
  have hd := B.degree_gm_zero_at S e.1
  have ea := realize B (a.absolute hd)
  have eb := b.absolute hd
  have goal : Goal T := by
    obtain ⟨hne,v⟩ := eb.center ht
    have z := T.analyticRank_eq_zero.mpr hne
    exact ⟨z.trans ht.symm, by simpa [EC.leadingCoeff, z]⟩
  have d := (goal_iff t (realize B eb) (.inl ht)).mp goal
  have d' := (B.degree_eq_of_geom hg.geom).trans d
  exact (goal_iff e ea (.inr (Aligned.of_zeta hd (realizes_split B e.1)))).mpr d'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

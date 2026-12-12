module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Theta.Activation
import OAI.AlgebraicGeometry.ZilberPink.Grid.Active.DiskBound
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SparsePerturbation
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseDistance
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.RegisterUnitsProofs

/-!
ArithmeticOrbits inequality for the difference orbit. Uses disk stamps for exponentials on
a cold exists_legendre register; adapted from PeriodBounds.GateCosts.HolomorphicLaw and Accounting.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
open OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel hiding Alphabet StateSpace
open Circuit CAT ComplexGL Shear CuspComparison GateCosts GateCosts.Panel
open scoped OAI.Analysis.Harmonic Alphabet
open MeasureTheory

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.OldUnits.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
attribute [local instance] drip

open Arena
variable (e : Engine) {X Q Y : Type} [Alphabet X] [Alphabet Q] [Alphabet Y]
local notation "F" => e.fuel

private lemma single [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    {l u : ℝ} (h : l ≤ u)
    (p : ℂ → X → Q → ℂ) (hp : ∀ x q, AnalyticOnNhd ℂ (fun z => p z x q) (Metric.closedBall 0 1)) :
    DiskWitness ((fabric F 0 (e.fuel.A.anchor X l)).pair (quantumPanel F 0 Q u))
      (fun z => Function.uncurry (p z)) := by
  have k := chord_up (Q := Q) F h (fun _ : X => ()) (fun _ => ()) 0
  rw [chord_zero,reread_const h] at k
  obtain ⟨gc,gh⟩ := waves F p hp
  obtain ⟨q,hq,b⟩ := loop_up (duoModest F 0 (max |l| |u|)).hull (keeps_hull _) gc gh
    (transit_twirl F) (.const Circle _) (fun _ => k)
  have t z := transit_twirl F (fun x => ComplexGL.wave fun i => e.fuel.k * p z x i)
    (seat F (e.fuel.A.anchor X l) Q u)
  simp only [block_wave] at t
  erw [wCenter_const] at hq
  refine ⟨q,?_,fun z => ?_⟩
  · rw [hq]
    exact t 0
  · rw [b]
    exact t _

theorem paired_disk {l u : ℝ} (h : l ≤ u) (b : e.arena Y) (g : Equiv.Perm (X × Y))
    (hb : run g ((e.arena.anchor X l) ⊠ b) = (e.arena.anchor X l) ⊠ b)
    (p : ℂ → X → Q → ℂ)
    (hp : ∀ x q, AnalyticOnNhd ℂ (fun z => p z x q) (Metric.closedBall 0 1)) :
    let f := fun z => (Theta.glass e).fee u ((e.arena.anchor X l) ⊠ b)
      (fun i q => p z (g i).1 q - p z i.1 q)
    f 0 ≤ ∫ z : Circle, f z ∂OAI.Analysis.Harmonic.circleMeasure := by
  classical
  intro f
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Q
  let a := (e.arena.anchor X l) ⊠ b
  let P := (fabric F 0 a).pair (quantumPanel F 0 Q u)
  have d : DiskWitness P (fun z i => p z i.1.1 i.2) :=
    ((single e h p hp).left (fabric F 0 b)).pass
      ((((assoc ..).trans ((link _).pair (swap ..))).trans (assoc ..).symm).trans
        ((fabric_pack ..).pair (link _))) (fun _ _ => rfl)
  have ha := fabric_run F 0 g a
  have eqa : run g a = a := hb
  rw [eqa] at ha
  have d' : DiskWitness P (fun z i => p z (g i.1).1 i.2) := by
    refine d.pass (ha.symm.pair (link _)) ?_
    intro z i
    change _ = p z (g (g.symm i.1)).1 i.2
    rw [Equiv.apply_symm_apply]

  obtain ⟨y,hy,ky⟩ := d
  obtain ⟨x,hx,kx⟩ := d'
  have eq : f 0 = dist (wCenter x) (wCenter y) :=
    records F 0 u a _ (difference hx hy)
  have bd (z : Circle) : f z = dist (x z) (y z) :=
    records F 0 u a _ (difference (kx z) (ky z))
  rw [eq]
  simp_rw [bd]
  exact dist_wCenter_le x y

end OAI.AlgebraicGeometry.ZilberPink.Grid.Activity

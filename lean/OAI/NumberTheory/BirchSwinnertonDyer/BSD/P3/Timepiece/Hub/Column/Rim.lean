module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Core
public import Mathlib.FieldTheory.IsSepClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Pull
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Compass.Rose
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Exhaust.Exhaust

/-!
# The rim of the tower

For a column that is Artin–Schreier closed, in fact no separable
extension remains. The action of the cyclotomic kernel realizes the
column as Galois over a complete field. The residue field is
algebraically closed; the value group is divisible by comparison with
the actual tower. So `Exhaust` applies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column

open BSDSpec.Timepiece.Recognition.Lantern
open Cyc Common.Hodge

variable {p : Nat.Primes} (C : Column p)

private lemma to_tilt (x : C.F) : ∃ y : Tilt p, ‖y‖ = ‖x‖ := by
  by_cases h : x = 0
  · exact ⟨0,by simp [h]⟩
  obtain ⟨H,hx⟩ := C.smooth x
  obtain ⟨z,hz⟩ := C.discrete H _ hx h
  obtain ⟨t,-,ht⟩ := Hub.parameter H
  exact ⟨t^z, by rw [norm_zpow, (order_iff ..).mp ht,zpow_one,hz]⟩

private lemma from_tilt (x : Tilt p) : ∃ y : C.F, ‖y‖ = ‖x‖ := by
  by_cases h : x = 0
  · exact ⟨0,by simp [h]⟩
  have dense : Dense (L p : Set (Tilt p)) := (Hub.cyclotomic p).dense
  obtain ⟨z,hz,e⟩ := dense.exists_dist_lt x (norm_pos_iff.mpr h)
  have e' : ‖x‖ = ‖z‖ := by
    rw [dist_eq_norm,sub_eq_add_neg] at e
    simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max (e.trans_le (le_max_left ..))
  obtain ⟨H,hH⟩ := exists_stage hz
  obtain ⟨n,hn⟩ := Hub.discrete hH (norm_pos_iff.mp (e' ▸ norm_pos_iff.mpr h))
  obtain ⟨t,-,ht⟩ := C.parameter H
  exact ⟨t^n, by rw [norm_zpow,ht,e',(order_iff ..).mp hn]⟩

private lemma divisible (x : C.F) (n : ℕ) (hn : 0 < n) :
    ∃ y : C.F, ‖y‖^n = ‖x‖ := by
  obtain ⟨z,hz⟩ := to_tilt C x
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hn
  obtain ⟨y,hy⟩ := from_tilt C w
  exact ⟨y,by rw [hy, ← norm_pow,hz]⟩

variable {C}

theorem Closed.isSepClosed (h : C.Closed) : IsSepClosed C.F := by
  let := NontriviallyNormedField.mk (Compass.large C)
  have := Compass.complete C
  have := Compass.galois C
  let : NormedAlgebra (Compass.K C) C.F := {
    norm_smul_le := fun a x => (norm_mul a.val x).le }
  exact Exhaust.criterion (p : ℕ) (Compass.K C) C.κ (fun _ => C.norm_κ)
    (fun _ => C.residue) (divisible C) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column

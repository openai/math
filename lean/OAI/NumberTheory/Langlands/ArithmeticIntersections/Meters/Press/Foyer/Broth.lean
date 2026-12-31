module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Skillet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirKite
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirSolo

/-!
# Getting raw positive digit points from fixed raw atoms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter
open scoped Ac SG PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable [HaveSys] {p : Nat.Primes}

namespace Press.Foyer

open Tiny

variable {d : Press B} (j : d.Foyer) (rd : d.Ready)
variable (e : Dish (fun i : d.c.Sky p => (j.k i).S))
variable (n : ℕ)

open Digit

variable [VerticalSystem]

def Tang (P : Spool) : Prop :=
  ∀ (D : ALab finiteKit) [PPower p D] (r : Air.Range), r.Octave p → r.base = 0 →
  ∀ xs : List (Air.Note p D Unit r), (∀ x ∈ xs, x.w.Kite) →
    Hot e (j.R.sensorRow (P.roll D.lab))
      (fun i => Air.receive xs P _ (j.k i) ())

lemma tang_empty : j.Tang e Spool.empty := by
  intro D _ r _ _ xs _
  have h i : Air.receive xs Spool.empty _ (j.k i) () = 0 :=
    Spool.emit_empty D.lab (j.scans i) _
  simp only [h]
  exact e.cooks.zero _

variable [PacketAPI] [PeriodAPI] [Digit.RowAPI]

theorem broth (gust : Air.Updraft) (cook : Semiplump e) (P) (taste : j.Tang e P)
    (D : ALab finiteKit) [PPower p D] {U : DShell p D} (hU : Stony U) :
    Hot e (j.R.sensorRow (P.roll D.lab)) (fun i => (P.solo _ (j.k i)).read D U) := by
  obtain ⟨_,h,win⟩ := hU.bounded
  obtain ⟨r,ho,hb,xs,hx,lim⟩ := gust hU.shell h win
  let V m := Air.lattice (xs m) ()
  have hv m : Stony (V m) := Air.stony _ _
  have hot m : Hot e (j.R.sensorRow (P.roll D.lab))
      (fun i => (P.solo _ (j.k i)).read D (V m)) := by
    simp only [V, Air.solo (sc := j.scans _) _ _ _ ho]
    exact taste D r ho hb (xs m) (hx m)

  apply cook.closed hot
  intro i
  erw [tendsto_iff_dist_tendsto_zero]
  have t := (lim.const_mul P.rate).sqrt
  rw [mul_zero,Real.sqrt_zero] at t
  refine t.congr' (.of_forall fun m => ?_)
  rw [← (P.solo_valid (j.scans i)).dist_sq D
        (stony_iff.mp (hv m)) (stony_iff.mp hU),
    Real.sqrt_sq dist_nonneg]
  rfl

end Press.Foyer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

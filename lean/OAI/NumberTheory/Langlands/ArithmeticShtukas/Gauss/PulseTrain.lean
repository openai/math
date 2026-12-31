module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Interval
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! Trip through a leaf -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
open LatticeModifications EN Lab Compression

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
variable {h : Chassis c} {m : Micro} {l : m.Leaf}
variable (D : Vox R p C) (x : Chip) (y : h.Songs p m l)

def company (R : RateAtlas K) (h : Chassis c) (x : Chip) (m : Micro) (l : m.Leaf) :
    Gang K :=
  (Gang.rate R m.anchorRate (Lab.ofFinite Bool)).duo <|
    .pack fun r => .rate R (h.rate x m l r) (m.equip (h.Axis m l r))

def run (t : ℝ) : Chord D.geo (company R h x m l) :=
  .duo (.rate m.anchorRate <|
      (RayBeam.anchors R D.geo _).point ((D.vibe y).pilot x * laps m t))
    (.pack fun r => interval D.choir (h.msg D.tuner m l r) (y r)
      (m.hum _) (tempo x m l t) (h.rate x m l r))

def flash : RayBeam (State D.geo (h.leafLab R x m l)) :=
  ((D.vibe y).voltage x).scale m.peak⁻¹

variable {D x y} (air : D.OnAir h x m)
include air

lemma flash_unit (hy : y.Clear) : (flash D x y).variance = 1 := by
  change m.peak⁻¹^2 * _ = _
  rw [(air.taut hy).voltage]
  field_simp

lemma pulse_bill (hy : y.Clear) (t : ℝ) :
    ∑ r : h.Row m l, fee x t r ≤ (debris m*t)^2 :=
  fee_total (air.taut hy)
    (fun r => (one_le_pow₀ m.lg_gt.le).trans (air.var y r (hy r).1 (hy r).2).1) t

lemma pilot_eq {y' : h.Songs p m l} (hy : y.Clear) (hy' : y'.Clear) :
    (D.vibe y).pilot x = (D.vibe y').pilot x :=
  Vibe.pilot_eq fun _ =>
    congrArg₂ (·+·)
      ((air.inTune _ _ _ (hy _).1 (hy _).2).variance_eq.trans
        (air.inTune _ _ _ (hy' _).1 (hy' _).2).variance_eq.symm)
      rfl

variable [PlayedAPI] [SpliceAPI]

lemma run_error (hq : D.choir.Valid) (hy : y.Clear) {t} (ht : 0 < t) :
    dist ((run D x y t).atRate 0) ((flash D x y).point t) ≤ debris m*t := by
  apply le_of_sq_le_sq _ (mul_nonneg (debris_pos m).le ht.le)
  simp only [flash, RayBeam.scale, abs_of_pos (show 0 < m.peak⁻¹ by positivity),
    Vibe.voltage_point,Vibe.leaf_point]
  let p := anchor D.geo (m.anchorLab R) ((D.vibe y).pilot x * laps m t)
  let z (r) : State D.geo (h.rowLab R x m l r) :=
    (interval D.choir (h.msg D.tuner m l r) (y r)
      (m.hum _) (tempo x m l t) (h.rate x m l r)).atRate 0
  change dist (p ⊗ₑ tensPi (Parts.pack _) z) (p ⊗ₑ tensPi _ _) ^2 ≤ _
  rw [dist_tens_sq, dist_self,zero_pow (by decide),zero_add,dist_tensPi]
  refine le_trans (Finset.sum_le_sum fun r _ => ?_) (pulse_bill air hy _)
  rw [Vibe.rowBeam_point]
  exact interval_error hq (air.ripe _ _).valid (hy r).1 air.resonant
    (air.inTune _ _ _ (hy r).1 (hy r).2) (tempo_pos _ _ _ ht) (m.hum _) _

variable [FiniteAPI] [ThermalNaturalAPI] [ActAPI] [Digit.ShellAPI] [Fr.API p]
variable {I J Z : Type} [Nonempty Z] {U : Ultrafilter I} {V : Ultrafilter J}
variable {P : Pool D.geo U} {S : Receiver.{0} P V Z}

lemma run_heard (hq : D.choir.Valid) (sw : SwapBound D.geo)
    {bits : ℕ → Z → AinfC p} {Y : Z → h.Songs p m l}
    (hy : ∀ z, (Y z).Clear) (hs : ∀ r, Session bits (fun z => Y z r))
    (loud : ∀ v, (S.pull (R v)).Loud (D.choir.model v) bits)
    {t} (ht : 0 < t) :
    S.Coherent (fun z => run D x (Y z) t) ((debris m*t)^2) := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  unfold run
  have eq (z) := pilot_eq air (hy z) (hy z₀)
  -- fix the pilot
  let p := (D.vibe (Y z₀)).pilot x
  have eq' : ∀ z, (D.vibe (Y z)).pilot x = p := eq
  simp_rw [eq']
  open Receiver.Coherent in
  refine (duo (static _) (pack (fee:=fee x t) (fun r => ?_))).mono
    ((zero_add _).trans_le (pulse_bill air (hy z₀) _))
  exact (hs r).interval hq sw loud air.resonant.toFired (air.ripe _ _)
    (fun z => hy z r) (tempo_pos _ _ _ ht) _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

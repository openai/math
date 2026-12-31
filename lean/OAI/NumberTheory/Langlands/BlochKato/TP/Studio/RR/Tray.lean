module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Price
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Pebble.Pebbles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.PairRates

/-!
Internal rectangle object in a clear ambient. All sharpness is a Price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable (K) in
structure Tray (E : Point) where
  A : Type
  [add : AddCommGroup A]
  [mod : Module E.R A]
  [clear : Clear E A]
  t : Weight
  W : Box (Pole K) → Pebble E A

attribute [instance] Tray.add Tray.mod Tray.clear

namespace Tray
variable {E : Point} (X : Tray K E) {c : Catalog (Profile K) (Pole K)}

def showPlate : Rectangular K E where
  A := X.A
  W B := (X.W B).sub
  t := X.t

def fromPlate (Y : Rectangular K E) (h : Y.Rect) : Tray K E where
  A := Y.A
  clear := h.clear
  t := Y.t
  W B := ⟨_, h.stone B, h.finite B⟩

theorem plate_from (Y : Rectangular K E) (h : Y.Rect) :
    (fromPlate Y h).showPlate = Y := rfl

open Pebble

theorem jPlate (i j te B) :
    (sieve X.W i j te B).sub = X.showPlate.J i j te B := by
  refine le_antisymm ((X.showPlate.le_J).mpr ⟨sub_le.mpr sieve_le,
    fun _ _ t => sub_le.mpr (sieve_hit (W := X.W) (B := B) (i := i) (j := j) t)⟩) ?_
  obtain ⟨le,h⟩ := X.showPlate.le_J (i := i) (j := j) (te := te) (d := B) |>.mp le_rfl
  unfold sieve
  rw [sub_meet]
  apply le_iInf
  rintro (_|⟨_,t⟩)
  · exact le
  · exact h _ _ t

theorem rectPlate : Rect X.t X.W ↔ X.showPlate.Rect := by
  constructor
  · intro h
    refine ⟨X.clear, fun B C => congrArg sub (h.meet B C).symm, fun B => (X.W B).stone, ?_⟩
    intro B
    change _ = ENNReal.ofReal (X.t.atBox B).vol
    rw [← h.len, rk_eq, ENNReal.ofReal_toReal (X.W B).finite]
    rfl
  · intro h
    refine ⟨fun B C => ext_sub (h.inf B C).symm, fun B => ?_⟩
    change (E.length (X.showPlate.W B)).toReal = _
    rw [h.length]
    exact ENNReal.toReal_ofReal ((X.showPlate.weight B).coeff_nn ∅)

theorem price (h : X.showPlate.OK c) : Price c X.t X.W where
  toRect := X.rectPlate.mpr h.toRect
  pull ne g nn := by
    apply ext_sub
    rw [Pebble.sub_inf, jPlate, jPlate]
    exact h.pull_duet ne g nn
  lower ne g rate := by rw [rk_eq,jPlate]; exact h.lower ne g rate
  upper ne g rate := by rw [rk_eq,jPlate]; exact h.upper ne g rate
  high ne g rate := by rw [rk_eq,jPlate]; exact h.high ne g rate
  guard ne g ga gb gc := by
    rw [← sub_le, Pebble.sub_sup, jPlate, jPlate, jPlate]
    exact h.guard ne g ga gb gc

open Rectangular (duet plane_z)

theorem ok (h : Price c X.t X.W) (width : c.width = Pole.width) :
    X.showPlate.OK c := by
  refine ⟨X.rectPlate.mp h.toRect,width,?_⟩
  intro i j ne d di dj
  have u p : c.width (p false) = (X.t.atBox (d + duet i j p)).w i := by
    rw [width]
    simpa [di] using! (X.showPlate.weight_duet_left ne d p).symm
  have v p : c.width (p true) = (X.t.atBox (d + duet i j p)).w j := by
    rw [width]
    simpa [dj] using! (X.showPlate.weight_duet_right ne d p).symm
  have f p := (X.showPlate.coeff_duet d i j p).symm
  have len F b : (E.length (X.showPlate.J i j (c.Test F) b)).toReal =
      rk (sieve X.W i j (c.Test F) b) := by rw [rk_eq,jPlate]; rfl
  constructor
  · intro F p q g le
    rw [plane_z, plane_z]
    have m := congrArg sub (h.pull (d := d + duet i j p) ne g (sub_nonneg.mpr le))
    rw [map_sub, add_assoc, add_sub_cancel, Pebble.sub_inf, jPlate, jPlate] at m
    exact m
  · intro F _ _ _ _ p g rate
    rw [u p,v p,f p,plane_z,len]
    exact h.lower ne g rate
  · intro F _ _ _ _ p g rate
    rw [u p,v p,f p,plane_z,len]
    exact h.upper ne g rate
  · intro F _ _ _ _ p g rate
    rw [u p,v p,f p,plane_z,len]
    exact h.high ne g rate
  · intro A B C _ p g ga gb gc
    rw [u p,v p]
    intro wi wj
    simp only [plane_z, map_sub, ← add_sub_assoc]
    have m := sub_le.mpr (h.guard ne g ga gb gc wi wj)
    rw [Pebble.sub_sup, jPlate, jPlate, jPlate] at m
    exact m

end Tray

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

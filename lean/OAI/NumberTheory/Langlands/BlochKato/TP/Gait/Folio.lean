module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Offset

/-!
# Desk pages in a batch
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio
open scoped Classical

abbrev swift (k : ℕ → ℕ) : Prop := POL' (fun n => 2 ^ k n)

lemma swift_dy {k} : swift k ↔ POL' (fun n => (dy (k n) : ℝ)) := by
  simp only [swift,dy,Nat.cast_pow,Nat.cast_ofNat]

lemma swift.poly {k} (h : swift k) : POL' (fun n => (dy (k n) : ℝ)) := swift_dy.mp h

section
variable (I : Batch)

@[no_expose] def hrate (f : ℕ → ℝ) : HB I :=
  if h : QP' f then HB.mk _ (RowQP.uniform h) else 0

lemma hrate_draw {f : ℕ → ℝ} (h : QP' f) :
    Draw (hrate I f) (fun n _ => f n) := by
  rw [hrate,dite_eq_left h]
  exact HB.draw_mk ..

end

namespace Desk

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (d : Desk K) (I : Batch)

def stripe (k : ℕ → ℕ) : HP I K :=
  HP.stamp d.S (hrate I (fun n => days (k n)))

def base : HD I K := REC.charge I d.v
def head (x : ℕ) : HD I K := mark x (HP.const I (d.header x))
def start (x : ℕ) := d.base I - d.head I x

variable {I} in
def spend (x : ℕ) (u : HP I K) : HD I K :=
  mark x (HP.tag (fun _ _ => sparePlace d.S) (HP.width u))

variable {I} in
def leaf (x : ℕ) (u : HP I K) := d.start I x - mark x u

variable {I} in
def Pad (x : ℕ) (u : HP I K) := d.start I x + d.spend x u

variable {I} in
def Neat (u : HP I K) : Prop := 0 ≤ u ∧ ∃ r : HB I, u ≤ HP.stamp d.S r

def bill (x : ℕ) (k : ℕ → ℕ) := d.leaf x (d.stripe I k)
def Page (x : ℕ) (k : ℕ → ℕ) := d.Pad x (d.stripe I k)

end Desk

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait

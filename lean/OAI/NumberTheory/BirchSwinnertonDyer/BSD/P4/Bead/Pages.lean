module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OddArch

/-!
# Unary wide sections at fixed widths — interface (data)

We use **total**, uniform poles (`Width`, finitely supported over places of ℚ).

* Scalar sections are from the unary wire. Their arch-pin expansions are
  the ordinary pane reads.
* Primary sections `B.sec V P` are in a chosen integral gauge,
  for cutoff at the low endpoint of the bead.
  They expand, per Betti coordinate, to the same panes.

For fixed bead and coefficient these are used for poles above suitable
thresholds (`roof`, `roofS`). They restrict rationally to the bead,
for multiplicity one or two there. The scalar restriction comes with
an integral section at wide poles.

Below: data and basic splitting; further properties elsewhere.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory P2 P3 Log

@[expose] public noncomputable section

/-- Total uniform pole. -/
abbrev Width := Place ℚ →₀ ℝ

abbrev infinity : Place ℚ := .infinite ()

/-- Height of total pole at infinity is `P infinity`. -/
abbrev totalPole : Width → Pole := Pole.uniform

variable {C : Context} (B : Bead C)

/-- Physical axis. -/
abbrev axis := realAxis B.x

/-- Scalar wire on this axis. -/
abbrev wire := C.R.sWire B.axis

/-- Scalar sections at a total pole. -/
abbrev wireSec (P : Width) : Raw C.R.A := (B.wire.obj (totalPole P)).raw

/-- Slot read of duration `j` will start at date `-h`, i.e. pole height `h`. -/
abbrev pane (h : ℝ) (j : ℕ) := Pane.band infinity (-h) (-h + j)

abbrev paneObj (h : ℝ) (j : ℕ) : Raw C.R.A :=
  ((pane h j).obj B.wire).raw

/-- Cropping; in use for `k ≤ j` (prefix truncation). -/
abbrev paneCrop (h : ℝ) (j k : ℕ) : B.paneObj h j ⟶ B.paneObj h k :=
  (Pane.crop infinity B.wire (-h) (-h+j) (-h) (-h+k)).raw

/-- Ordinary expansion. Use when `P infinity = h`. -/
def expandS (P : Width) (h : ℝ) (j : ℕ) : B.wireSec P ⟶ B.paneObj h j :=
  ((pane h j).read B.wire (totalPole P)).raw

/-- The two thresholds, primary gauges and expansions,
and the restrictions. Data meaningful only above the thresholds. -/
structure Pages where
  roofS : Width
  roof : Primary → Width
  sec : Primary → Width → Raw C.R.A
  expand (V : Primary) (i : V.obj.ι) (P : Width) (h : ℝ) (j : ℕ) :
    sec V P ⟶ B.paneObj h j
  restrictS (P : Width) (τ : ℕ) : (B.wireSec P).rational ⟶ (B.S τ).rational
  splitS (P : Width) (τ : ℕ) : B.S τ ⟶ B.wireSec P
  restrict (V) (P : Width) (τ : ℕ) : (sec V P).rational ⟶ (B.L V τ).rational
  split_restrict {P : Width} (hp : roofS ≤ P) {τ : ℕ} (ht : τ = 1 ∨ τ = 2) :
    (splitS P τ).rational ≫ restrictS P τ = 𝟙 _

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

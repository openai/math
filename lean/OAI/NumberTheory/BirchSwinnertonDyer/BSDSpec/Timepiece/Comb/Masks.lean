module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.CombSlot
public import Mathlib.Data.ZMod.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical

scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

variable {A : Type*} [Ring A] [Calculus A] {G : Grid A}
  {I : Type} {P : G.Pair} {r : ℝ}

/-- Mask addition identity on a configuration.
For the path x→y→z, the endpoint mask at width r+s agrees,
modulo the path relations, with sum of the two masks. -/
def AddMask (W : Weft G) (F : G.Frame I) (m : (Bool ↪ I) → ℝ → LM Bool A) : Prop :=
  ∀ (t : Tri ↪ I) (r s : ℝ),
    let R := path (W.slot (F.along (xy.trans t)) r) (W.slot (F.along (yz.trans t)) s)
    R * onAxes xz (m (xz.trans t) (r + s)) =
      R * (onAxes xy (m (xy.trans t) r) + onAxes yz (m (yz.trans t) s))

/-- Can read the indicated two scalar values on some branch of width ≥ h. -/
def OnBranch (U : Slot P r) (a b : LM Bool A) (h : ℝ) (i j : ℕ) : Prop :=
  ∃ s, h ≤ s ∧ ∃ V : Slot P s,
    V.Restricts U ∧ V.rep * a = i • V.rep ∧ V.rep * b = j • V.rep

/-- Calibration data, in a weaker form sufficing for the theorem.
Only a pair of masks, and only three test branches at unbounded widths. -/
def Calibrated (W : Weft G) (F : G.Frame I) : Prop :=
  ∃ m n, AddMask W F m ∧ AddMask W F n ∧ ∀ e,
    let P := F.along e
    (∀ r, P.Supported (m e r) ∧ P.Supported (n e r)) ∧
    (∀ h : ℝ, ∃ r ≥ h,
      let on := OnBranch (W.slot P r) (m e r) (n e r) h
      on 0 0 ∧ on 1 0 ∧ on 0 1)

/-- Configuration of all one type. -/
def uniform (e : I ↪ G.Axis) (k : G.Kind) : G.Frame I :=
  ⟨e, fun _ => k⟩

/-- Main primitive phase theorem hypotheses on a weft:
a family of default chart types, with rescaling and calibration
(on four axes). -/
structure Tuning (p : Nat.Primes) (W : Weft G) where
  chart : ℤ → G.Kind
  size (j) : G.size (chart j) = (p : ℝ) ^ j * G.size (chart 0)
  cells (j i m a) :
    (G.rail i (chart j)).high m ((p : ℝ) ^ j * a) = (G.rail i (chart 0)).high m a
  seam (j) (e : Bool ↪ G.Axis) (r : ℝ) :
    let U := W.slot (uniform e (chart 0)) r
    let V := W.slot (uniform e (chart j)) ((p : ℝ) ^ j * r)
    U.Restricts V ∧ V.Restricts U
  calibration (e : Fin 4 ↪ G.Axis) : Calibrated W (uniform e (chart 0))

/-- Splitting into p branches. -/
structure Paint (p : Nat.Primes) (U : Slot P r) where
  slot : ZMod p → Slot P (r / (p : ℝ))
  split : Split U slot

/-- Color mask. We are interested in characteristic p, so any integer lifts
of the colors give the same formula. -/
def Paint.mask {p : Nat.Primes} {U : Slot P r} (D : Paint p U) : LM Bool A :=
  ∑ i : ZMod p, i.val • D.split.put i

/-- Branch decomposition, labeled in the prime field.
Cost bound linear in width; mask addition; branch restriction to smaller width. -/
structure Colors (p : Nat.Primes) (W : Weft G) (F : G.Frame I) (B : ℝ) where
  pos : 0 < B
  paint : ∀ (e : Bool ↪ I) (r : ℝ), Paint p (W.slot (F.along e) r)
  cost (e) (r : ℝ) : (paint e r).split.Cost (B * r)
  add : AddMask W F (fun e r => (paint e r).mask)
  shrink (e) {r s : ℝ} : r ≤ s → ∀ i, ((paint e r).slot i).Restricts ((paint e s).slot i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

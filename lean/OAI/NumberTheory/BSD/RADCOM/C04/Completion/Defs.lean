module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs

public section
open Filter

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

variable {W : Coh} [W.Here]

structure LateKernels (T : W.C.Radial) (P : GoodSet) (c : ℝ)
    (K : Box → ℝ → W.G.Cut) : Prop where
  tape : T.IsTape P
  reg (B : Box) : ∀ᶠ w in atTop, W.Reg (T.obj w) (K B w)
  codim (B : Box) : ∀ᶠ w in atTop, (W.η.ob (T.obj w)).codim (K B w) = T.mult * B.mass
  bound (B : Box) : ∀ᶠ w in atTop,
    W.qdeg (T.obj w) (K B w) ≤ T.mult * B.vol * (w + c * B.allowance)
  radix (B : Box) : ∀ᶠ w in atTop, ∀ p ∈ P, ∀ w' ≥ w,
    (W.η.arr (T.rad p w w')).map (K B w) ≤ K B w'
  mono {B A : Box} (ha : A ≤ B) : ∀ᶠ w in atTop, K B w ≤ K A w
  period {p : Nat.Primes} (hp : p ∈ P) {h : ℝ}
      {ι : Type} [Fintype ι] [Nonempty ι] {A : ι → Box} (part : Box.Period p h A) :
    ∀ᶠ w in atTop,
      T.mult * (h * logPrime p) ≤
      W.charge.codim ((W.place p).red 1 (T.obj w))
        (Finset.univ.inf' Finset.univ_nonempty fun i => (W.place p).spec 1 (T.obj w) (K (A i) w))
  crossing {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
      {B A : Box} (align : Box.Aligned p d B A) :
    ∀ᶠ w in atTop,
      (W.place p).spec d (T.obj w) (K B w) ≤ (W.place p).spec d (T.obj w) (K A w)
  lower (B : Box) {p : Nat.Primes} (hp : p ∈ P) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ w in atTop,
      ((W.place p).redArr (B.lowDepth p s) (T.rad p w (w+s))).im ≤
      (W.place p).spec (B.lowDepth p s) (T.obj (w+s)) (K B (w+s))

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table

namespace OAI.NumberTheory.BSD.RADCOM

class SlotCompletion : Prop where
  exists_rf {W : Coh} [W.Here] [W.FormComplete] [W.TorComplete]
      {T : W.C.Radial} {P : GoodSet} {c : ℝ} {K : Box → ℝ → W.G.Cut}
      (h : T.LateKernels P c K) :
    ∃ F : W.C.RF, F.IsRF P ∧ F.tape = T ∧ F.Bound c ∧
      ∀ B, ∀ᶠ w in atTop, F.evalKer B w = K B w

end OAI.NumberTheory.BSD.RADCOM

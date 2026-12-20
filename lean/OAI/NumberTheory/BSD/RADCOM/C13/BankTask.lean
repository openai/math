module
public import OAI.NumberTheory.BSD.RADCOM.C13.Stock
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Deck
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Retrofit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13
open Translation Cube Sheet

/-!
For a fixed Axis and vertical parameters, we choose both:

* a model q on marker widths. It comes from s (phase system)
  tensor a neutral; it allows pricing on the renewal.
* an actual bank for the translation test.

They are related at the given vertical width:

* by specializing isomorphisms identifying the packets and box kernels;
* via integral isomorphism at centered width, matching extensions
  of packets and box kernels through V.
-/

abbrev anchor (d : ℕ) (w : ℚ) := yWidth (d := d) (fun _ => w)
abbrev off {d : ℕ} (w : ℚ) (t : Fin d → ℚ) := yCenter (fun _ => w) t

abbrev goodPlaces (D : Coh) [D.Here] (Ps : GoodSet) :=
  fun p : {p : Nat.Primes // p ∈ Ps} => D.place p

section
variable {T : Tower} {D : Coh} [D.Coords] {Ps : GoodSet} [D.RRegular Ps] {d : ℕ}
    (q : PacketRF D Ps T.E) (b : Bank D T.E)

/-- Identify cuts through V on the two widths. -/
def Portal (V : Pen T D.C) (a c : HMat ℕ) (f : D.C.Arr) (X Y : D.G.Cut) : Prop :=
  ∃ Z, V.gen.LexCut Z ∧ Z a = X ∧ (D.η.arr f).map (Z c) = Y

abbrev boxCut (R : D.C.RF) (B : Box) (r : ℝ) (C : Box) :=
  (D.η.arr (R.res B C r)).ker

/-- A specialized identification. -/
structure BankPath (y : Finset ℕ) (a : HMat ℕ) (B : Box) (r : ℝ) (f : D.G.Arr) : Prop where
  spec : D.SpecIso (goodPlaces D Ps) (q.S a B r) (b.R.S B r) f
  packet {i} : i ∈ y → ∀ g h, f.map (q.axes a i B r g h) = b.σ i B r g h
  box (C : Box) : f.map (boxCut (q.rf a) B r C) = boxCut b.R B r C

/-- An integral iso relating the bank to center. -/
structure OpenAt (y : Finset ℕ) (a c : HMat ℕ) (B : Box) (r : ℝ)
    (V : Pen T D.C) (f : D.C.Arr) : Prop where
  on : f :ₒ V.obj c ⟶ b.R.S B r
  iso : f.Iso
  packet {i} : i ∈ y → ∀ g h, Portal V a c f (q.axes a i B r g h) (b.σ i B r g h)
  box (C : Box) : Portal V a c f (boxCut (q.rf a) B r C) (boxCut b.R B r C)

structure Opened (w : ℚ) (t : Fin d → ℚ) (V : Vertical T D) : Prop where
  vertical : b.Vertical Ps d w
  path (B r) : ∃ f, BankPath q b (Y d) (anchor d w) B r f
  opens (B r) : ∃ f, OpenAt q b (Y d) (anchor d w) (off w t) B r (V.pen B r) f

end

/-- Model at diagonal widths permitting pricing the renewal slots. -/
structure Model {T : Tower} {D : Coh} [D.Coords] {Ps : GoodSet} [D.RRegular Ps]
    (q parent : PacketRF D Ps T.E) (d : ℕ) (K : ℝ)
    (R : HMat ℕ → D.C.RF) (J : Pen T D.C) : Prop where
  eq : ∃ u : D.N.Ob, u.widen = J.obj 0 ∧ q = parent.right u
  full : q.Full (Y d) 1 K
  retro : q.Retrofit (Y d) K R

class OpenBank : Prop where
  exists_opened
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [W.Coords] [D.Coords]
    [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {Ps : GoodSet} [W.RRegular Ps] [D.RRegular Ps]
    [EvalTheory] {G : QGroup}
    (i : W.Strong D) [i.Coords] (Q : Tests T W.N)
    (R : Rotation (W.evalBase Ps) G) (K : ℝ)
    {n : ℕ} (M : Mix T D n) [M.Core] [M.Energy] [M.Transfer]
    (j : Fin n) (o : Renew.Output W D Ps G T)
    {d : ℕ} (v : PhaseV T W Ps G) (V : Vertical T D)
    (Q' : Tests T D.N) (s : PhaseV T D Ps G) :
    Stock i Q R K M j o (d := d) v V Q' s →
    (∀ B, Balance d B (V.pen B B.mass)) ∧ ∃ q,
      Model q s.q d K (Vertical.base v o) o.J ∧
      ∀ {w : ℚ}, 0 < w → ∀ t : Fin d → ℚ, ∃ b, Opened q b w t V

end OAI.NumberTheory.BSD.RADCOM.C13

module
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Independence

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
open Mix LitMult Sheet

variable {a : ℕ} {T : Tower} {W : Coh} {ι : Type}

def z (i : Fin a) := (startPost i).z

def dbl (L : HMat ℕ) := L+L

def rep (T : Tower) [T.CoreBridge] (L : HMat ℕ) (x : T.A) : LitMult T.E :=
  T.baseMult (dbl L) x

def also {X : Type*} (f : ι → X) (x : X) : Option ι → X
  | none => x
  | some i => f i

/-- Splitting data at a literal (marker) target width A. -/
structure Pair (T : Tower) [T.CoreBridge] (A L : HMat ℕ)
    [Fintype ι] (d : ι → HMat ℕ) (m : ι → LitMult T.E) (C : ℝ) where
  φ : Bool → T.A
  pen : T.Pencil (dbl L) (φ false) (φ true)
  τ : Bool → LitMult T.E
  good (i) : Good L (τ i) C

  cover (i) : ImgLE A (dbl L) (rep T L (φ i)) (also d L) (also m (τ i))
  vanish : ImgLE A (L + dbl L)
    (τ false * rep T L (φ true) - τ true * rep T L (φ false)) d m

class Splitting : Prop where
  split (T : Tower) [T.Laws] [T.Levels] [T.Bridge] {a : ℕ} :
    0 < a →
    ∃ C, ∀ (v : Fin a → ℤ) (m : Fin a → ℕ) (x : Fin a → Coord → Option KB)
      (P : Fin a → T.E.Point KB),
      (∀ i, 10 < m i) → (∀ i, Site (x i) (P i)) → ∑ i, v i • P i = 0 →
        Nonempty (Pair T (diagonal z m) (S v) (dec z) (sh T.E z x) C)

/-- Mix width A has a quotient of small slope h. -/
structure Ticket (M : Mix T W a) (b : Frame a) (A : HMat ℕ) (h : ℝ) where
  ok : b.OK A
  B : W.C.Ob
  bundle : W.Bundle B
  pos : 0 < W.r B
  low : W.d B ≤ h * W.r B
  p : W.C.Arr
  on : p :ₒ M.obj b A ⟶ B
  epi : p.Epi

/-- Support constraint at literal test multiplier m. -/
structure Ticket.Support {M : Mix T W a} {b A h}
    (t : Ticket M b A h) (d : HMat ℕ) (m : LitMult T.E) : Prop where
  fits : b.Fits A d
  adm : Adm d m
  kill : (M.mult b A d m).im ≤ (W.η.arr t.p).ker

class Descent : Prop where
  bound {a : ℕ} {T : Tower} {W : Coh} [T.Laws] [T.Levels] [T.Bridge] [W.Coords]
    {M : Mix T W a} [M.Core] [M.Energy] [M.Transfer]
    {ι : Type} [Fintype ι] {d : ι → HMat ℕ} {m : ι → LitMult T.E}
    {b : Frame a} {A L : HMat ℕ} {h C : ℝ}
    (t : Ticket M b A h) (k : Pair T (A.onSet b.mark) L d m C) :
    L.Step → L.Width b.mark → b.Fits A ((4 : ℚ) • L) →
    (∀ i, t.Support (d i) (m i)) →
    b.energy (A+L) ≤ h + C

end OAI.NumberTheory.BSD.RADCOM.C15.Endpoint

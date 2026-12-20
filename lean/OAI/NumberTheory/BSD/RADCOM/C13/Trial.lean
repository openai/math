module
public import OAI.NumberTheory.BSD.RADCOM.C13.Translation
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Axes
public import OAI.NumberTheory.BSD.RADCOM.C13.AmpDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Retrofit
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Packet
public import OAI.NumberTheory.BSD.RADCOM.Mix.Core
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer

/-!
# Freight: comparison from diagonal fees to bank fees

We use `w,A` for vertical, horizontal widths, and `a,c` for
alternate vertical, horizontal widths such as in amplification.
Tail thresholds are `ta,tw` respectively.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

section
variable {n d : ℕ} {D : Coh} (p : Fin d → Post n)

abbrev vw (d : ℕ) (w : ℚ) := yWidth (d := d) (fun _ => w)
abbrev hw (A : ℚ) := zWidth p (fun _ => A)

section
variable {Λ : Type*} [Add Λ] (l : Loom D Λ) (B : Box) (e L : ℝ)

abbrev cone (τ : ℕ → Λ) :=
  (l.net B B.mass).cone B (offset p τ) (.const (Y d) e L)

abbrev join (S : D.C.Ob)
    {ι : Type*} (u : Finset ι) (τ : ι → ℕ → Λ) (U : ι → D.G.Cut) :=
  l.pairedTest B B.mass (Y d) (mate p) (D.η.ob S) u τ U e L

end

variable [D.Coords] {Ps : GoodSet} [D.RRegular Ps] {E : Curve}
    (q : PacketRF D Ps E) (R : HMat ℕ → D.C.RF)
    (l : Loom D E.dyadic)

/-- Diagonal loom for geometry and pricing. -/
abbrev raw (a c : ℚ) :=
  q.loom E .E (vw d a) (hw p c)

/-- Retrofit pricing object. -/
abbrev basis (E : Curve) (B : Box) (a c : ℚ) :=
  (R (vw d a)).S B B.mass * D.horiz E (hw p c)

structure Freight (w A : ℚ) : Prop where
  single {B : Box} {ta tw e L} :
    0 < B.h → Safe B ta tw e L → ta < w → tw < A →
    ∀ {τ F},
      CostLE (basis p R E B w A) (cone p (raw p q w A) B e L τ) F →
      CostLE (l.obj B B.mass) (cone p l B e L τ) F
  amplify {B : Box} {ta tw e L} :
    0 < B.h → Safe B ta tw e L → ta < w → tw < A →
    (ta : ℝ) ≤ 2 * A / B.nuLo →
    ∀ {a c}, Amp.Choice d B.nuLo w A a c → ta < a → tw < c →
    ∀ {S} {ι : Type} {u : Finset ι} {τ U F},
      D.Neutral S → 0 < D.r S → (∀ k ∈ u, D.Reg S (U k)) →
      (∀ k ∈ u, D.Reg (basis p R E B a c) (cone p (raw p q a c) B e L (τ k))) →
      CostLE (basis p R E B a c * S) (join p (raw p q a c) B e L S u τ U) F →
      CostLE (l.obj B B.mass * S) (join p l B e L S u τ U) (2*F)

end

class Numeric : Prop where
  conclude
    {T : Tower} [T.Laws] [T.CoreBridge] {D : Coh} [D.Coords]
    [D.Scaled] [D.TorComplete] {Ps : GoodSet} [D.RRegular Ps]
    {n : ℕ} (M : Mix T D n) [M.Core] [M.Energy] [M.Transfer]
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C, 1 ≤ C ∧ ((∀ p ∈ Ps, T.E.Good p) →
      ∀ {d : ℕ} {p : Fin d → Post n} {q : PacketRF D Ps T.E}
        {R : HMat ℕ → D.C.RF} {l : Loom D T.E.dyadic} {w A},
      0 < d → Spread p →
      q.Full (Y d) 1 K → q.Retrofit (Y d) K R →
      0 < w → 0 < A →
      (∀ τ, l.Law Ps (shape p w A) (offset p τ)) →
      Freight p q R l w A →
      Joint M Ps C l p w A)

end OAI.NumberTheory.BSD.RADCOM.C13.Trial

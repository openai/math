module

public import OAI.NumberTheory.BSD.C13.Casting.Base
public import OAI.NumberTheory.BSD.C07.Pair.Board
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Multiplier
import OAI.NumberTheory.BSD.C04.Herm.Order

/-!
# Raw-to-arena trades: the interface to raw cone estimates

A box/gate in good standing (`GoodGate`) is one whose threshold is
known to give good cuts at *all* rational widths in the prescribed
tail. This lets us apply trades lifted through the lexicon.

`Auction`: arena cost clauses from trading.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting
open RankCircuits.EC (Geo)
open C07

lemma span_diag_axis {ι : Type} [Finite ι] {a : ι → ℚ} (ha : ∀ i, 0 < a i) (i : ι) :
    (Herm.diag a).span ((Col.axis i).vec ℚ) = a i := by
  classical
  rw [Herm.span, Herm.inv_diag (fun i => (ha i).ne'), Col.vec_axis,
    Herm.quad_single, Herm.diag_diag, inv_inv]

lemma frame_diag {ι : Type} [Finite ι] {a : ι → ℚ} (ha : ∀ i, 0 < a i)
    (m : PktMode) :
    m.Frame (.diag a) Col.axis :=
  PktMode.Frame.axes m (Herm.isDiag_diag _) (Herm.pd_diag_iff.mpr ha)
    (Function.Embedding.refl _)

variable [_root_.OAI.NumberTheory.BSD.RFClosed]

section
variable {S : ArithSys} {E : Geo} {d : ℕ} (X : PacketSys S E (Fin d))

section
variable (B : Box) (a c : Fin d → ℚ)

abbrev rawBoard : Board S E (Fin d) (Fin d) :=
  X.board B B.m (.diag a) c

def rawPattern : Pattern d (rawBoard X B a c).obj.DCut where
  slot := (rawBoard X B a c).slot
  v i := (rawBoard X B a c).v (.axis i)
  h := (rawBoard X B a c).h

def raw (g : Gate B) : Stock S.A (Label d) :=
  (rawPattern X B a c).stock _ B g.l g.e

lemma raw_cut (g : Gate B) (σ : Label d) :
    (raw X B a c g).cut σ =
      (rawBoard X B a c).cone Col.axis id σ g.l g.e := by
  rw [Board.cone_def]
  change (rawPattern X B a c).cone B g.l g.e σ = _
  rw [Pattern.cone]
  exact congrArg (fun r => coneCut B (rawBoard X B a c).slot r g.l g.e)
    (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      (Board.rect_def ..).symm)

lemma raw_span (ha : ∀ i, 0 < a i) (i : Fin d) :
    (rawBoard X B a c).span (.axis i) = a i :=
  congrArg (fun x : ℚ => (x : ℝ)) (span_diag_axis ha i)

lemma raw_valid {m : PktMode} {r K : ℝ} (h : X.Valid m r K)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    (rawBoard X B a c).Valid m :=
  ⟨⟨_, _, h⟩, (frame_diag ha m).pd, hc⟩

end

def GoodGate {B : Box} (g : Gate B) : Prop :=
  ∀ a c : Fin d → ℚ, g.Above a c → (raw X B a c g).Sound

def Trading {pr : Set Nat.Primes} (G : Arena S.A pr d) (a c : ℚ) (ε : ℝ) : Prop :=
  ∀ (B : Box) (g : Gate B), g.Fits a c → GoodGate X g →
    ∀ a' c', Gain d B.band.lower a c a' c' →
      (raw X B (fun _ => a') (fun _ => c') g).Trade
        (G.stock B B.m g.l g.e) 2 (ε * B.band.upper)

end

class Auction : Prop where
  settle {S : ArithSys} {E : Geo} {pr : Set Nat.Primes} {d : ℕ} {m : PktMode}
    {X : PacketSys S E (Fin d)} {G : Arena S.A pr d}
    {r K : ℝ} {a c : ℚ} {ε C : ℝ}
    (h : X.Valid m r K) (hr : 0 < r) (hd : 0 < d)
    (ha : 0 < a) (hc : 0 < c)
    (ht : Trading X G a c ε) (hC : 2 * meanMul E K ≤ C) :
    G.Cheap a c ε C
      (fun c' => horizObj S.coord (fun _ : Fin d => c'))
      (fun c' i g => horizPkt S.coord E (fun _ => c') i g) ∧
    (d = 1 → G.Single a c ε C)

end OAI.NumberTheory.BSD.C13.Casting

module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Diagram
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Product
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Optimization
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Action
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

def Row (v : QRow ℕ) : Prop := ∃ s, PacketRow s v

/-- A state, unbundled. -/
@[ext] structure State (W : Coh) [W.Coords] (P : GoodSet) [W.RRegular P]
    (E : Curve) extends Dia (W.R P) where
  cut : HMat ℕ → Box → ℝ → QRow ℕ → E.dyadic → ℝ → W.G.Cut

namespace State
variable (d : State W P E)

/-- Forget permutation action. -/
def packets : PacketRF W P E where
  X := d.ob
  d p := d.arrow (.wall p)
  cut := d.cut

/-- Act by a finite permutation. -/
def perm (σ : FPerm) : HMat ℕ → (W.R P).Arr := d.arrow (.perm σ)

/-- Window on finite axes. -/
def window (s : Finset ℕ) : PacketRF W P E :=
  d.packets.shift (-HMat.diagId s)

structure Windows (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  basic (s) : (d.window s).Basic s c
  triangle (s) : (d.window s).Triangle s

/-- Action of a single permutation respects both walls and packets. -/
structure Respects (σ : FPerm) : Prop where
  on {A} : Width A → d.perm σ A :ₒ d.ob A ⟶ d.ob (A.ren σ)
  wall {p A} : Allowed p → Width A →
    d.perm σ (A + p.wt) ⊚ d.packets.d p A =
      d.packets.d (p.ren σ) (A.ren σ) ⊚ d.perm σ A
  cut {A v} : Width A → Row v → ∀ B w g b,
    ((W.gv P (.slot B w)).arr (d.perm σ A)).map (d.cut A B w v g b) ≤
      d.cut (A.ren σ) B w (v.renR σ) g b

/-- Symmetric state. Also used with partial symmetry, where `H`
will be a subgroup supported on some finite set. -/
structure Symmetric (c : ℝ) (H : Set FPerm) : Prop extends d.Windows c where
  respects {σ} : σ ∈ H → d.Respects σ
  one {A} : Width A → d.perm 1 A = (d.ob A).id
  mul {A} : Width A → ∀ {σ τ}, σ ∈ H → τ ∈ H →
    d.perm σ (A.ren τ) ⊚ d.perm τ A = d.perm (σ * τ) A

/-- Full symmetry. -/
abbrev Valid (c : ℝ) : Prop := d.Symmetric c Set.univ

end State

/-- PP coefficients for charging states. -/
structure Meter (W : Coh) where
  g : Grid
  S : Shape
  coeff : Rep S W.N
  valid : coeff.Valid

abbrev Meter.Q (M : Meter W) : Shape := prodQ (wallQ M.g) M.S

/-- Cash coordinates. Include a zero dummy for indexing convenience. -/
inductive CashIdx (E : Curve) (Q : Shape) : Type
  | price (s : Finset ℕ) (r : PRTest E) (h : r.Valid s)
  | pp (t : Test Q)
  | dummy

/-- Space of cash vectors. -/
abbrev Cash (E : Curve) (Q : Shape) : Type := CashIdx E Q → ℝ

namespace State

/-- Quiver realization on which the PP costs are evaluated. -/
def play (d : State W P E) (M : Meter W) : Rep M.Q (W.R P) :=
  both (W.ract P) (d.wallRep M.g) M.coeff

/-- Vector used in optimization. -/
def cash (d : State W P E) (M : Meter W) : Cash E M.Q
  | .price s r _ => (d.window s).price s r
  | .pp t => (d.play M).cost t
  | .dummy => 0

end State

/-- Attainable set. -/
def attainable (W : Coh) [W.Coords] (P : GoodSet) [W.RRegular P]
    (E : Curve) (M : Meter W) : Set (Cash E M.Q) :=
  { x | ∃ d : State W P E, d.Valid 1 ∧ d.cash M = x }

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer

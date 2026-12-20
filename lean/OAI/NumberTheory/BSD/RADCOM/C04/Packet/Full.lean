module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Tests
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet
variable {W : Coh} {P : GoodSet} {E : Curve}

namespace Sheet.Table

variable [W.Coords] (F : W.C.RF)

/-- Ambient object in the diagonal bound. -/
def dbAmbient (B : Box) (w c : ℝ) : W.G.Ob :=
  W.η.ob (F.S B w) * W.η.ob (W.unary 0 c)

/-- Kernel for a prefix (product by a horizontal bundle). -/
def dbPref (B : Box) (w c h : ℝ) : W.G.Cut :=
  (W.η.arr (F.res B (B.band.box h) w)).ker * (W.η.ob (W.unary 0 c)).full

/-- Kernel for a rectangle on a prefix. -/
def dbRect (σ : W.RFPacket E) (B : Box) (w c h : ℝ)
    (g : E.dyadic) (y z : ℝ) : W.G.Cut :=
  (W.η.ob (F.S B w)).cross (W.η.ob (W.unary 0 c))
    ((W.η.arr (F.res B (B.band.box h) w)).ker ⊔ σ B w g y)
    (W.jet E 0 c g z)

/-- Diagonal bound for a single slot packet against
the horizontal system at width `c`. -/
def PacketDB (a : ℝ) (σ : W.RFPacket E) (B : Box) (w c : ℝ) : Prop :=
  DiagBound B a c (fun _ => True) OAI.NumberTheory.HeckeWeil.AR.len (F.dbAmbient B w c).full
    (F.dbPref B w c) (F.dbRect σ B w c)

end Sheet.Table

namespace PacketRF

section Grid

variable [W.Here] [W.RRegular P] (q : PacketRF W P E)

/-- Cut for a grid test. -/
def gridCut (s : Finset ℕ) (r : GridTest E) : W.G.Cut :=
  PacketGrid.ker ⊥ (q.gS r.A r.B r.B.mass).full (r.a s)
    (fun i => q.cut r.A r.B r.B.mass (r.v i)) r.I r.n r.cells

/-- Grid price: cost of the dual join (degree of the bundle quotient
in the primal picture). -/
def gridPrice (s : Finset ℕ) (r : GridTest E) : ℝ :=
  W.qdeg (q.S r.A r.B r.B.mass) (q.gridCut s r)

end Grid

variable [W.Coords] [W.RRegular P] (q : PacketRF W P E)

/-- Cut for a diagonal test. The bound `DiagBound` asks for witnesses
for each test; this is the canonical (maximal) candidate. -/
def dbCut (r : DBTest E) : W.G.Cut :=
  fmeet ((q.rf r.A).dbPref r.B r.w r.c r.u) r.tests
    (fun x => (q.rf r.A).dbRect (q.packet r.A r.v) r.B r.w r.c x.h x.g x.y x.z)

/-- Diagonal price: length of the dual join (codimension of the primal meet). -/
def dbPrice (r : DBTest E) : ℝ :=
  ((q.rf r.A).dbAmbient r.B r.w r.c).codim (q.dbCut r)

/-- Price for a test. -/
def price (s : Finset ℕ) : PRTest E → ℝ
  | .grid g => q.gridPrice s g
  | .db d => q.dbPrice d

/-- Quantitative bounds with wall factor `c` and grid constant `K`. -/
def PriceBound (s : Finset ℕ) (c K : ℝ) : Prop :=
  ∀ ⦃r : PRTest E⦄, r.Valid s → q.price s r ≤ c * r.target s K

/-- Full restriction system with wall factor `c` and grid constant `K`.

Does not include triangle or strict positivity, nor fix a global
restriction-family constant (the latter can be taken uniform for
`W.R P`). -/
structure Full (s : Finset ℕ) (c K : ℝ) : Prop extends q.Basic s c where
  K_nonneg : 0 ≤ K
  priceBound : q.PriceBound s c K

end PacketRF

end OAI.NumberTheory.BSD.RADCOM

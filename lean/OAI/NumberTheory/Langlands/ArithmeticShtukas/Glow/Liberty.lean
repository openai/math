module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Bond
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Cast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Drive
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw

/-!
# Lamp criterion for an actual two-slot stationary booth

Low criterion. An active slot X, considered in two allocations of
seed/test resources. At **both**, the active booking for a fixed
static satellite pays a natural row of receipts, and its
corresponding phase meter is adequately driven. The detection goal
is on the primary allocation. The bond and the accounting are
needed on the second allocation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications Peak PIT Supply Lab Wall Rees Emission Cache DG _root_.CategoryTheory UpperHalfPlane

namespace Day
variable [Serre.Available.{0}] {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {ro : Roster} {S : Wall.Shape ro} {K : Type}

variable (d : Day S x) (p : Pass x)

abbrev C := (d.bare p .direct).C

abbrev arrow (K : Type) := Nick K (d.C p) (d.C p)

abbrev ray (z : ℂ) := (d.bare p .direct).P.price (z • rc (qr d.H))

abbrev issue := (d.deposit p).passbook.issue .direct

abbrev matrix : Enh (cpx (d.Seed p)) (d.C p) :=
  p.years.matrix d.U d.F d.m

abbrev mint := d.dep.berth.mint

abbrev feasible := (d.deposit p).berth.feasible

abbrev slipbook (a : d.feasible p) :=
  (d.deposit p).berth.logbook (p.years.scene d.U d.F d.m) (d.deposit p).door a

abbrev face (a : d.feasible p) :=
  (d.slipbook p a).till.home.defer d.F.cone d.Q.dir.old

abbrev showRep (a : d.feasible p) :=
  (d.slipbook p a).till.home.delay d.F.cone d.Q.dir.old

abbrev scene := p.years.scene d.U d.F d.m

abbrev heart := d.dep.paint.bill.reader.heart

abbrev Ticket (a : d.feasible p) :=
  (d.scene p).Ticket .direct (d.slipbook p a).till.home d.Q.dir.old (d.slipbook p a).seed 1

/-- Receipt on the complex-of-grains generators, through a ticket to
the unary paid face. -/
def Paid (b : Bourse (d.active p) d.y d.heart K)
    (c j : ℚ) (u : d.arrow p K) :=
  ∃ (a : d.feasible p) (θ : d.C p ⟶ (d.face p a).C)
      (t : Cleaver.Bets (d.kiosk p) (d.active p) K d.mint),
    d.Ticket p a θ ∧
      Nonempty (Cleaver.Bill b c j d.static t) ∧
      Nonempty (((u.pre (d.matrix p)).post θ.rep) ≅ t.post (d.showRep p a).rep)

def ignition (k : K) (g : ℕ) (w : ℝ) (u : d.arrow p K) :=
  Drive (fun z : ℍ => d.ray p z) g (castBow (u.cash k)) w

def detects (k : K) (g : ℕ) (w : ℝ) (u : d.arrow p K) (s : d.Q.desk.Script) :=
  ∃ M, 0 < M ∧ Lit (fun t => d.ray p ((t : ℂ) * Complex.I)) g
    (castBow (u.cash k)) w (d.issue p s) 0.435 M

end Day

class Liberty : Prop where
  detect
    [Serre.Available.{0}] {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
    {ro : Roster} {S : Wall.Shape ro} {K : Type}
    (d : Day S x) (p q : Pass x)
    {v : Arena S d.M} (r : Duo (d.active q) d.y v)
    (b : Bourse (d.active q) d.y d.heart K) (k : K)
    (h : ℚ) (j : Window h) (c : ℚ) (g : ℕ) (w : ℝ)
    (u : d.arrow p K) (u' : d.arrow q K)
    (s : d.Q.desk.Script) (e : d.Q.E) :
    d.Ready p → d.Ready q → p.Spare q d.U → d.F.Nonempty → 0 < c →
    d.satellite.yaw = 0 →
    d.Paid p (Day.rebase p b) c j u → d.ignition p k g w u →
    d.Paid q b c j u' → d.ignition q k g w u' →
    d.Banked q r b h j c →
    Bond r b h j d.satellite.width k e →
    Spark d.Q d.H s e →
      d.detects p k g w u s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow


module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Pilot
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Sounding
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Network
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Radio

/-!
# Internal hypotheses for Eye

A backstage supplements the public pilot with scalar cap operations and laws,
including Atlas-derived radio identities and scalar consensus. These will be
verified for actual cap diagrams separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF Local Filter

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [Ring R] {K : Kit p ι} {J : Finset ℕ} (G : Pilot R K J)

/-- The Torch action extends this Light action. -/
def Fires {V : Type} [AddCommGroup V] [Module R V]
    (a : Act (Torch p) V) (b : Light p → Module.End R V) : Prop :=
  ∀ g v, a (ignite p g) v = b g v

structure Backstage where
  vertex (x) : Act (Torch p) (G.V x)
  normal (x) : Act (Torch p) (G.U x)
  root (e) : Act (Torch p) (G.D e)
  leaf (e) : Act (Torch p) (G.E e)
  paid (e) : Mesh (Torch p) (G.P e)
  cube (x) : Gauge R p (G.U x)
  lift (x) : G.V x →+ G.U x
  spend (e) : G.E e →+ G.P e
  sendX (e : Edge J) : G.U e.x →+ G.P e
  sendY (e : Edge J) : G.U e.y →+ G.P e

namespace Backstage

variable {G} (B : Backstage G) (d : Panel p)

def Joint (w : ℕ) (e : Edge J) (a : G.U e.x) (b : G.U e.y) :=
  B.sendX e a - B.sendY e b ∈ (B.paid e).pair (d.low ^ w) (d.low ^ w)

abbrev Accord (w : ℕ) : Prop :=
  Consensus d w B.normal (fun x => G.ins x) (B.Joint d w)

structure Base : Prop where
  fire (x) : Fires (B.vertex x) (G.vertex x)
  fireX (e) : Fires (B.root e) (G.root e)
  fireY (e) : Fires (B.leaf e) (G.leaf e)
  second (e g v) : G.pay e (G.second e g v) = (B.paid e).y (ignite p g) (G.pay e v)
  normal (x) : Lines R (B.normal x)
  lineX (e) : Lines R (B.paid e).x
  lineY (e) : Lines R (B.paid e).y
  sendX (e : Edge J) : Sync (B.normal e.x) (B.paid e).x (B.sendX e)
  sendY (e : Edge J) : Sync (B.normal e.y) (B.paid e).y (B.sendY e)
  lift (x) : Pay (Panel.depth p) (B.vertex x) (B.normal x) (B.lift x)
  pay (e) : Pay (Panel.depth p) (B.root e) (B.paid e).x (G.pay e).toAddMonoidHom
  spend (e) : Sync (B.leaf e) (B.paid e).y (B.spend e)
  spend_deep (e) : ∃ k : ℕ, ran ((B.paid e).x (Panel.depth p ^ k)) ≤ ran (B.spend e)
  squareX (e v) : G.pay e (G.vx e v) = B.sendX e (B.lift _ v)
  squareY (e v) : B.spend e (G.vy e v) = B.sendY e (B.lift _ v)
  nom (e t) : B.sendX e (G.ins _ t) = B.sendY e (G.ins _ t)
  invert : ∀ n : ℕ, Function.Bijective (fun t : G.nom => (p^n : ℕ) • t)
  stable (x) : Stable (G.gauge x) (B.vertex x)
  stableU (x) : Stable (B.cube x) (B.normal x)
  reflect (x v) : B.lift x v ∈ (B.cube x).unit → v ∈ (G.gauge x).unit
  complete (x) : (G.gauge x).Complete
  sep (x) : (G.gauge x).Sep
  paid_inj (e) (n : ℕ) : Function.Injective ((B.paid e).x (Panel.depth p ^ n))
  paid_sep (e v) : (∀ n : ℕ, v ∈ ran ((B.paid e).x (Panel.depth p ^ n))) → v = 0

variable (W : K.Wing)

def Receives (e : Edge J) : Prop :=
  ∃ r : Radio d W (B.paid e),
    (∀ v, r.Clear (col (B.spend e) v) (across (G.pay e) (G.move e v))) ∧
    (∀ v, r.Clear' (col (B.sendY e) v) (G.wy e v))

structure OnAir : Prop extends B.Base where
  sound : W.Sound.{0}
  nonempty : Nonempty ↥J
  fast (x) : (G.gauge x).IsoBall (G.gauge x) (G.vertex x d.beatZ)
  wx (e v) : G.wx e v = (d.display W.over).up (B.paid e).x (col (B.sendX e) v)
  receives (e) : B.Receives d W e
  accord (w) : 0 < w → w ≤ K.w → B.Accord d w

end Backstage

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

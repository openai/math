module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Awake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Zip

/-!
# Horizontal signal on the cell payload
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}
variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

open Hall Brine DG.Brand

set_option backward.isDefEq.respectTransparency.types false in
/-- A matched pair of auxiliary payloads. -/
structure Echo (u : Arc e g) (X : a.br.Spool) (Y : o.br.Spool) where
  palm : Palm u.helm X.1 Y.1
  cover : Cover g X Y
  cert : u.flight.Cert palm cover

namespace Echo

lemma exists_right [CertLaw] (u : Arc e g) (X : a.br.Spool) : ∃ Y, Nonempty (Echo u X Y) := by
  obtain ⟨k,rfl⟩ := Bark.exists_left X
  exact ⟨_,⟨_,_,u.flight.cert_std k⟩⟩

def unit [CertLaw] (u : Arc e g) : Echo u (tUnit _) (tUnit _) :=
  ⟨_,_,u.flight.cert_unit⟩

open scoped Ac

variable {X X' : a.br.Spool} {Y Y' : o.br.Spool}

@[instance_reducible]
def mul [CertLaw] (p : Echo u X Y) (q : Echo u X' Y') : Echo u (X ⊗ₒ X') (Y ⊗ₒ Y') :=
  ⟨_,_,p.cert.zip q.cert⟩

end Echo

variable {L : Layout S}

set_option backward.isDefEq.respectTransparency.types false in
inductive PairCell (W : u.Awake F L) :
    a.bow.Cell F L → o.bow.Cell F L → Type where
  | pair (v) {X Y} (k : Echo u X Y) : PairCell W ⟨v,X⟩ ⟨W.echo v,Y⟩

namespace PairCell

variable {W : u.Awake F L}

@[instance_reducible]
def bud : ∀ {x y}, PairCell W x y → Bud u.helm (a.bow.grain x.y x.X) (o.bow.grain y.y y.X)
  | _,_,.pair v k => W.bud v _ _ k.palm

variable [Db.Law] [WakeLaw] [S.Pulls] [a.U.CI] [o.U.CI]

abbrev startIso (W : u.Awake F L) (v) {X Y} (k : Echo u X Y) :=
  letI := W.iso v k.cover
  asIso (W.start v k.cover)

def signal : ∀ {x y}, PairCell W x y → Brand (o.dock F L).D.Obj
  | _,_,.pair v k => sig (startIso W v k)

variable {x x' : a.bow.Cell F L} {y y' : o.bow.Cell F L}
    (p : PairCell W x y) (q : PairCell W x' y')

lemma fits : Fits p.signal
    ((e.pass F L).ob ((a.dock F L).cell x.y x.X)) ((o.dock F L).cell y.y y.X) := by
  cases p
  exact Brand.fits _

lemma issue (f : a.bow.Arrow F L x x') :
    ∃ h : o.bow.Arrow F L y y', p.bud.Trades q.bud f.shoot h.shoot ∧
      Across p.signal q.signal ((e.pass F L).h.map ((a.dock F L).send f)) ((o.dock F L).send h) := by
  obtain ⟨v,k⟩ := p
  obtain ⟨v',k'⟩ := q
  obtain ⟨h,t⟩ := W.issues _ _ k.palm k'.palm f
  refine ⟨h,t, (across _ _).mpr ?_⟩
  exact W.trades k.cert k'.cert t

end PairCell
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

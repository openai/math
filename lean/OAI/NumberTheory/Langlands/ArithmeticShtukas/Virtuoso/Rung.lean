module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Audible
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantata.Frets
public import OAI.NumberTheory.Langlands.Low.Dock

/-!
# Rung chords give pod primitives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open FundamentalCurve Cyc
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
  {d : Donor T.K} {n : ℕ} {X Y : B.R.N}

local notation "S" => T.atLevel d.joined
local notation "H" => T.atLevel (d.rung n)

def climb : (H).sys.Emb (S).sys :=
  WireSys.Sub.inclusion (T.atLevel_anti (d.joined_rung n))

theorem climb_act (g : T.Z) (x : (H).sys.pred X) :
    climb ((T.atLevelAct (d.rung n)).act g x) = (T.atLevelAct d.joined).act g (climb x) := rfl

theorem rung_tr (tr : UniversalTransverse T.D.sub.sys.mass) :
    UniversalTransverse (H).sys.mass := tr

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {A : Cloud} {G : TFun B.R.N A.N} {F : TFun A.N (FB C)}
  {f : Cantata d (G.seq F)} {k : Cantata.Fingered f}

local notation "P" => Pod.Gens.pod (Cantata.guitar f k)

theorem table_at {x : (H).sys.pred (bip X Y)} {u} (hu : Cantata.Table f (climb x) u) :
    (P).At n (fun z => A.W.wire.map (u z)) :=
  ⟨.prim (Cantata.Fret.mk (climb x) x.property u hu), by funext; erw [Pod.Gens.Expr.eval]; rfl⟩

variable [Subsingleton (Eval C)] [A.Central] [Wires.ExtensionKit.{0,0}]
  (L : Low.Dock A F)

include L

private theorem tables_of_all {x : (S).sys.pred (bip X Y)}
    (h : ∀ z : Pt d.p, Audible f x z.val) :
    ∃ u, Cantata.Table f x u := by
  choose m hm using fun z => (h z).mor
  choose u hu using fun z => L.full (X := G X) (Y := G Y) (m z)
  exact ⟨u, fun z t => by rw [hu]; exact hm z t⟩

theorem tables (law : f.Law) {x : (S).sys.pred (bip X Y)} (z : Pt d.p)
    (h : Audible f x z.val) : ∃ u, Cantata.Table f x u :=
  tables_of_all L fun w => h.move law z.property w.property

theorem primitive {x : (H).sys.pred (bip X Y)} (hx : Chord x) :
    ∃ u, Cantata.Table f (climb x) u ∧ (P).At n (fun z => A.W.wire.map (u z)) := by
  obtain ⟨u,hu⟩ := tables_of_all L (f := f) fun _ => (hx.emb climb).audible
  exact ⟨u,hu,table_at hu⟩

theorem song_rank (f : Cantata d (G.seq F)) (X : B.R.N) :
    A.W.rank (G X) = (S).sys.mass X :=
  (L.rank_eq _).symm.trans (low_rank f X)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

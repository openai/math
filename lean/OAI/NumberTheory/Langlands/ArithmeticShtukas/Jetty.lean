module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Slipway
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Porch.Fare

/-!
# Posting by boarding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Cove
open LatticeModifications PIT
variable {I : Type} {B : Bench} {B' : I → Bench}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}
variable {E : Enamel R R'}
variable {p q r s : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt B.N Grade} {p' q' r' s' : ∀ i, _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (B' i).N Grade}
variable {f : Mat R B.A p q} {g : ∀ i, Mat (R' i) (B' i).A (q' i) (s' i)}
variable {h : ∀ i, Mat (R' i) (B' i).A (p' i) (r' i)} {k : Mat R B.A r s}

lemma Cleared.impossible (e : (void E).Cleared f g h k) : False := by
  obtain ⟨e⟩ := e
  exact e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Cove

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Rise

open High
namespace Season.Vase
open Cart

variable {J : Type} {V : UFrame J} {x' : Rise l y J} {r' : x'.Forms t} {j' : x'.Season}
variable {a : j.Vase s r U f D ι} {b : j'.Vase s r' V f D ι}
variable {T : Bridge (x.engine s r) (x'.engine s r')}

/-- Taut, and lit entails valuable. -/
structure Buoyant (a : j.Vase s r U f D ι) : Prop where
  taut : a.taut
  value {p : a.Cargo} : Lit a.old.st a.head p → a.value p

variable (a b T) in
structure Couple (p : a.Cargo) (p' : b.Cargo) : Prop extends T.Pair p p' where
  left : a.value p
  right : b.value p'

variable {C : Ac.{0}} [Abel C] [EMeasured C]

structure Mast (z : x.Pose v) (j : x.Season) (U : UFrame I)
    (C : Ac.{0}) [Abel C] [EMeasured C] where
  AF : AF (z.dome j U).plan.cat C
  exact : AF.Exact
  cost X : elen C (AF X) = elen _ X

def Mast.native (z : x.Pose v) (j : x.Season) (U : UFrame I) :
    Mast z j U (z.dome j U).plan.cat :=
  ⟨.id _,.id _,fun _ => rfl⟩

namespace Mast
variable {rd : x.RawD s r} {z : x.Pose v}

variable (k : Mast z j U C)
variable (a rd)

abbrev win (p : a.Cargo) := k.exact.sq (a.viewSq rd z p)

lemma fare : Porch.Fare ((a.launch rd z).seq k.AF) :=
  Porch.Fare.incl.via k.exact k.cost

abbrev bail := (k.fare a rd).carriage

end Mast

/-- Between a pair of poses. Match the washed windows by hinge.
For arrows, left-allowed + Matched leads to compatible fits, preserving the hinge. -/
structure Jetty (a : j.Vase s r U f D ι) (b : j'.Vase s r' V f D ι)
    (T : Bridge (x.engine s r) (x'.engine s r'))
    (rd : x.RawD s r) (rd' : x'.RawD s r') {z : x.Pose v} {z' : x'.Pose v}
    (k : Mast z j U C) (l : Mast z' j' V C) where
  link {p p'} : Couple a b T p p' →
    Mor (k.AF (z.berth j U rd p.box)) (l.AF (z'.berth j' V rd' p'.box))
  hinge {p p'} (hp : Couple a b T p p') :
    (k.win a rd p).Hinge (l.win b rd' p') (link hp)
  rig {p q p' q'} (hp : Couple a b T p p') (hq : Couple a b T q q')
      {f : MX _ p.box q.box} {f' : MX _ p'.box q'.box} {g : rd.Entry p.box q.box} :
    T.Matched f f' → rd.BoardsOften v j U f g →
    ∃ g', rd'.BoardsOften v j' V f' g' ∧
      k.AF.map (z.cast j U rd g) ≫ₐ link hq = link hp ≫ₐ l.AF.map (z'.cast j' V rd' g')

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [EMeasured C] in
private lemma via {X Y X' Y' : C} {q : Sq X Y} {r : Sq X' Y'}
    {f g : Mor X X'} {a b : Mor Y Y'} (e : f = g)
    (u : q.Square r f a) (v : q.Square r g b) : a = b := by
  cases e; exact u.unique v

namespace Jetty

variable {rd : x.RawD s r} {z : x.Pose v} {rd' : x'.RawD s r'} {z' : x'.Pose v}
variable {k : Mast z j U C} {l : Mast z' j' V C}
variable (e : Jetty a b T rd rd' k l)

abbrev iso {p p'} (hp : Couple a b T p p') :
    IsoA (k.bail a rd ((a.read rd z).obj p)) (l.bail b rd' ((b.read rd' z').obj p')) :=
  (Coat.foyer _).liftIso (e.hinge hp).iso

lemma natural (ha : a.taut) (hb : b.taut) {p q p' q'}
    (hp : Couple a b T p p') (hq : Couple a b T q q')
    {f f'} (u : a.allow rd v p q f) (u' : b.allow rd' v p' q' f') (m : T.Matched f f') :
    (k.bail a rd).map ((a.read rd z).map p q f) ≫ₐ (e.iso hq).hom =
      (e.iso hp).hom ≫ₐ (l.bail b rd').map ((b.read rd' z').map p' q' f') := by
  obtain ⟨g,hg⟩ := rd.boards v f u.2
  obtain ⟨g',hg',H⟩ := e.rig hp hq m hg
  have h := k.exact.square (view_square rd z ha hp.left hq.left u hg)
  have h' := l.exact.square (view_square rd' z' hb hp.right hq.right u' hg')
  have hh := via H (h.seq (e.hinge hq).square) ((e.hinge hp).square.seq h')
  exact hh

include e in
theorem post [QLinear C] (ha : a.Buoyant) (hb : b.Buoyant)
    (nonempty : T.f.NeBot) (void : ∀ i, T.cove i = .void (T.enamel i)) (m n) :
    ∃ P : Post T (a.poseDesk rd v z m) (b.poseDesk rd' v z' n), P.Level := by
  have c {p p'} (h : Joint T (a.poseDesk rd v z m) (b.poseDesk rd' v z' n) p p') :
      Couple a b T p p' :=
    ⟨h.pair,ha.value ⟨⟨m,h.left.marked⟩,h.left.live⟩,hb.value ⟨⟨n,h.right.marked⟩,h.right.live⟩⟩
  refine ⟨{
    H := Coat.atrium C
    L := k.bail a rd
    R := l.bail b rd'
    iso hp := e.iso (c hp)
    natural hp hq := e.natural ha.taut hb.taut (c hp) (c hq)
    mixed := ?_ },(k.fare a rd).scales,(l.fare b rd').scales⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨i,h⟩ := Filter.Eventually.exists h
  rw [void] at h
  exact False.elim h.impossible

end Jetty
end Season.Vase
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps


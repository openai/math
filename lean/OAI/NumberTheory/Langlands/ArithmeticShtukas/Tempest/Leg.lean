module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Mast
public import OAI.NumberTheory.Langlands.VendorAlign
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Rain

/-!
# Outfitting armor with an alternate laboratory

We fix the mast and gauge prior to installing charts; the gauge gives
an exact-embedding interface at global wires. The `signal` therefore
determines specialization entirely.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications WireSys
open scoped Ac

structure Davit (K : Ac.{0}) [Tensor K] where
  L : Ac.{0}
  [tensor : Tensor L]
  core : TFun K L
  a : Armor
  inc : TFun L a.B.N
  bij : Function.Bijective inc.toAF.obj
  wire : TFun K a.B.N
  through : TI (core.seq inc) wire
  cab (v : a.View) : Cabin L a.B.S.Region
  c (v : a.View) : Gauge ((a.cabin v).pull inc) (cab v)
  good (v : a.View) : (c v).Good

namespace Davit
attribute [instance] tensor

variable {K : Ac.{0}} [Tensor K] (d : Davit K) (v : d.a.View) {X : K}

abbrev port := (d.a.port v).pull d.wire
abbrev lab := (d.cab v).sys.pull d.core

/-- Read a cut as a lab predicate; application formula integral to usage. -/
def read : (d.port v).sys.Emb (d.lab v) :=
  ((d.good v).emb.pull d.core).comp ((d.a.port v).sys.embTI d.through)

theorem onto_read : (d.read v).Surjective :=
  fun _ => (d.good v).surj.comp ((d.a.port v).sys.ontoTI d.through _)

theorem read_apply (p : Sb ((d.a.eye v).eval (d.wire X))) :
    d.read v p = (d.c v).send (((d.a.eye v).eval.map (d.through.app X).hom).pull p) := rfl


/-- Specify passive data on the nose through a lab specialization. -/
def written {P : WireSys K} (r : P.Spec (d.lab v)) : P.Spec (d.port v).sys :=
  ((d.read v).inv (d.onto_read v)).spec.comp r

theorem read_written {P : WireSys K} (r : P.Spec (d.lab v)) (p : P.pred X) :
    d.read v ((d.written v r).sp p) = r.sp p :=
  (d.read v).app_inv (d.onto_read v) _

end Davit

/-- A tailor with active lab view. -/
structure Boat {K : Ac.{0}} [Tensor K] (P : WireSys K) extends Davit K where
  seed : a.B.S.Region
  test : a.B.S.Region
  special (v : a.View) : P.Spec (toDavit.port v).sys

namespace Boat

def signal {K : Ac.{0}} [Tensor K] {P : WireSys K} (x : Boat P) (v : x.a.View) :
    P.Spec (x.lab v) := (x.read v).spec.comp (x.special v)

end Boat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

/-!
# Going between labs

Active data for one era year. We fix two boats and two action kitchens;
angles in target boat always use that one boat (views still varying).
A leg defines a junction on active lab data over K. Under the
freshness condition, that junction is valid (i.e., really seeing a
ranked embedding).

An accompanying passive answer, prescribed at each angle,
may then be synchronized to this junction by the signal clause in
`Safe`. The counit approximation needed here is particularly weak:
only that the passive images exterior to the lab are correctly
represented; the criterion naturally allows any error tending to zero
in the active rank. This is helpful for the zero-width germs.

-/



namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K]

structure Ship (S : Store.{0}) (P : WireSys K) extends Boat P where
  loc : S.Region → a.B.S.Region

abbrev Ship.View {S : Store.{0}} {P : WireSys K} (x : Ship S P) := x.a.View

variable {S : Store.{0}} {P Q R : WireSys K} {I J : Type}
  {U : UFrame I} {V : UFrame J}

structure Leg (x : Ship S P) (v : x.View) (y : Ship S Q) (w : I → y.View) where
  vane : Vane x.core y.core (x.cab v) (fun i => y.cab (w i))

namespace Leg

variable {x : Ship S P} {y : Ship S Q} {z : Ship S R}
    {v : x.View} {w : I → y.View} (f : Leg x v y w)

def junction : (x.lab v).Junction (fun i => y.lab (w i)) := ⟨f.vane.Line⟩
abbrev Line {X : K} := @f.junction.rel X

abbrev Fresh (U : UFrame I) := f.vane.Fresh U S x.loc y.loc

structure Safe (U : UFrame I) (p : I → ∀ {X}, P.pred X → Q.pred X) : Prop where
  fresh : f.Fresh U
  signal {X} (a : P.pred X) :
    f.Line ((x.signal v).sp a) (fun i => (y.signal (w i)).sp (p i a))

variable {f}

theorem valid (h : f.vane.gust.Valid U) : f.junction.Valid U :=
  (h.pullWire _).trimWire (WireSys.Emb.id _)
    (fun i => (y.cab (w i)).sys.embTI (f.vane.slot i).sq)
    (fun i => (y.cab (w i)).sys.ontoTI (f.vane.slot i).sq)

variable {t : J → z.View} (f) (b : U.Branch V) (g : ∀ i, Leg y (w i) z t)

@[instance_reducible]
def stitch : Leg x v z t :=
  ⟨f.vane.stitch b (fun i => (g i).vane)⟩

variable {f g}

theorem stitch_fresh (hf : f.Fresh U) (hg : ∀ᶠ i in U.f, (g i).Fresh (b.over i)) :
    (f.stitch b g).Fresh V where
  valid := Vane.valid_stitch (hg.mono fun _ h => h.valid) hf.valid
  guards r h := Vane.guards_stitch (hg.mono fun _ h => h.valid) (hf.guards r h)
    (hg.mono fun _ k => k.guards r h)

theorem stitch_line (hg : ∀ᶠ i in U.f, (g i).Fresh (b.over i)) {X}
    {a : (x.lab v).pred X} {a' a''}
    (hf : f.Line a a') (hc : ∀ᶠ i in U.f, (g i).Line (a' i) a'') :
    (f.stitch b g).Line a a'' :=
  Vane.line_stitch (hg.mono fun _ h => h.valid) hf hc

/-- Commutation certificate using one handpicked lift pair per cut. -/
def Triangle (_b : U.Branch V) (f : Leg x v y w) (g : ∀ i, Leg y (w i) z t) (k : Leg x v z t) : Prop :=
  ∀ X (a : (x.lab v).pred X), ∃ a' a'', f.Line a a' ∧
    (∀ᶠ i in U.f, (g i).Line (a' i) a'') ∧ k.Line a a''

theorem Triangle.chain {k : Leg x v z t} (h : Triangle b f g k)
    (hf : f.Fresh U) (hg : ∀ᶠ i in U.f, (g i).Fresh (b.over i)) (hk : k.Fresh V)
    {X} {a : (x.lab v).pred X} {a' a''}
    (h₁ : f.Line a a') (h₂ : ∀ᶠ i in U.f, (g i).Line (a' i) a'') :
    k.Line a a'' := by
  obtain ⟨p,q,hp,hq,hpq⟩ := h X a
  apply (valid hk.valid).close hpq
  exact (valid (stitch_fresh b hf hg).valid).same
    (stitch_line b hg hp hq) (stitch_line b hg h₁ h₂)


/-- Reindexing certificate. -/
def Twin (ρ : J → I) (f : Leg x v y w) (k : Leg x v y (w ∘ ρ)) : Prop :=
  ∀ X (a : (x.lab v).pred X), ∃ a', f.Line a a' ∧ k.Line a (fun j => a' (ρ j))

theorem Twin.along {ρ : J → I} {k : Leg x v y (w ∘ ρ)} (h : Twin ρ f k)
    (hf : f.Fresh U) (hk : k.Fresh V) (hρ : Tendsto ρ V.f U.f)
    {X} {a : (x.lab v).pred X} {a'}
    (ha : f.Line a a') :
    k.Line a (fun j => a' (ρ j)) := by
  obtain ⟨_,hp,hq⟩ := h X a
  exact (valid hk.valid).close hq (((valid hf.valid).same hp ha).comp hρ)

section

variable {y : Ship S P} {w : I → y.View}
    {f : Leg x v y w} {g : ∀ i, Leg y (w i) z t}

abbrev SelfSafe (f : Leg x v y w) (U : UFrame I) :=
  f.Safe U (fun _ _ a => a)

/-- Useful when the first leg is stationary on passive wires and the
second leg uses the same passive prescription in every row. -/
theorem stitch_safe {r : J → ∀ {X}, P.pred X → R.pred X} (hf : f.SelfSafe U)
    (hg : ∀ᶠ i in U.f, (g i).Safe (b.over i) r) :
    (f.stitch b g).Safe V r where
  fresh := stitch_fresh b hf.fresh (hg.mono fun _ h => h.fresh)
  signal a := stitch_line b (hg.mono fun _ h => h.fresh) (hf.signal a)
    (hg.mono fun _ h => h.signal a)

end
end Leg
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

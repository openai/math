module

meta import OAI.NumberTheory.Langlands.ArithmeticShtukas.PalisadeTools.FinishTyped

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Tack.Lugger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Velvet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.Tinsel

/-!
# Annual slot link
-/

@[expose] public section

noncomputable section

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

variable {k : Cabin} {ρ : k.Reindex x.cabin}
namespace Rise
open Timbral Cart Yard
namespace Tack
variable (b : x.Tack s v ρ r)
include b
variable [JacketKit]
open Vista
open scoped PalisadeTools

def repacket (i : I) : b.rd.pk i → b.rd'.pk i := (b.courier i).pkt

abbrev sendCut (a : Pennant I) {i} (u : b.rd.pk i) :
    a.Cut b.rd u → a.Cut b.rd' (b.repacket i u) := by
  finish_typed ((b.courier i).spool u).dye (a.width i)

/-- Pricing criterion at a common pennant. -/
def Spinnaker (a : Pennant I) (d : a.Forecast b.rd D) (d' : a.Forecast b.rd' D) : Prop :=
  ∀ i y e u, b.Hotel u → ∀ c, d y e i u c →
    d' y e i (b.repacket i u) (b.sendCut a (i := i) u c)

end Tack

abbrev RawD.permit (rd : x.RawD s r) (v : t.Valid) (w : Vista.Width) {i} {p q : rd.pk i} (g : rd.entry p q) :=
  (rd.pigment v i w).ok g

abbrev RawD.logs (rd : x.RawD s r) (v : t.Valid) (w : Vista.Width) {i} {p q : rd.pk i}
    (f : rd.mat p q) (g : rd.entry p q) :=
  (rd.frame v w p).Square (rd.frame v w q)
    (((x.shell t i).armor.eye _).map g) (((x.shell t i).armor.eye _).map f.eval)

namespace Tack
variable (b : x.Tack s v ρ r)
include b
variable [JacketKit]
open Vista
open scoped PalisadeTools

structure Leg (_ : x.Tack s v ρ r) where
  a : Pennant I
  flag : Bool
  pack : I → Pack (chart p) k

namespace Leg
variable {b} (e : b.Leg)

abbrev z := x.pose v (.slot k ρ e.flag e.pack)
abbrev w := (x.recore k).pose v (.slot k (.id _) e.flag e.pack)

variable (i : I)
abbrev native :=
  t.nativeProbe v _ _ ((e.pack i).shoot t v (x.isle i) e.flag)

abbrev left := (e.z.probe i).film (e.a.width i)
abbrev right := (e.w.probe i).film (e.a.width i)

def tinsel : (b.courier i).Tinsel (e.a.width i) ((t.slotLens k).heart (e.a.width i)) where
  d := by finish_typed e.right i
  sp := by finish_typed @(e.left i).sp
  wash := by finish_typed fun X => ((e.left i).wash X).toFun
  sp_eq := by finish_typed fun (_X _Y)
    (f : (t.root (x.dBand i) x.cabin).armor.B.Arr _X _Y) =>
      (e.native i).recore_sp (w := e.a.width i) ρ (f := f)
  wash_eq := by finish_typed (e.native i).recore_wash (w := e.a.width i) ρ
  u := by finish_typed t.adder v s (x.host i) (e.a.width i) (b.rd.jD i)
  v := by finish_typed t.adder v s ((x.recore k).host i) (e.a.width i) (b.rd'.jD i)


abbrev stage := ((t.slotLens k).heart (e.a.width i)).C
abbrev L (u : b.rd.pk i) : e.stage i := (e.left i).v (b.rd.pier u)
abbrev R (u : b.rd'.pk i) : e.stage i := (e.right i).v (b.rd'.pier u)
abbrev link : ∀ u, IsoA (e.L i u) (e.R i (b.repacket i u)) := by
  finish_typed (e.tinsel i).link

abbrev lft (u : b.rd.pk i) (c : e.a.Cut b.rd u) : Sb (e.L i u) :=
  (e.left i).wash _ ((b.rd.frame v (e.a.width i) u).pull c)

abbrev rgt (u : b.rd'.pk i) (c : e.a.Cut b.rd' u) : Sb (e.R i u) :=
  (e.right i).wash _ ((b.rd'.frame v (e.a.width i) u).pull c)

lemma link_price :
    ∀ u c, (e.link i u).hom.push (e.lft i u c) =
      e.rgt i _ (b.sendCut e.a (i := i) u c) := by
  finish_typed (e.tinsel i).shine


open RawD

abbrev cast {p q} (g : b.rd.entry p q) : Mor (e.L i p) (e.L i q) := (e.left i).sp g
abbrev cast' {p q} (g : b.rd'.entry p q) : Mor (e.R i p) (e.R i q) := (e.right i).sp g

variable (b) in
abbrev Across (U : UFrame I) {p q : b.rd.pk i} {p' q' : b.rd'.pk i}
    (f : b.rd.mat p q) (f' : b.rd'.mat p' q') :=
  ((b.bridge U).enamel i).Matched f (fun _ => f')

private lemma job (U : UFrame I) : ∀ (p q : b.rd.pk i) (f : b.rd.mat p q)
    (f' : b.rd'.mat (b.repacket i p) (b.repacket i q))
    (g : b.rd.entry p q),
    Across b i U f f' →
    b.rd.permit v (e.a.width i) g →
    b.rd.logs v (e.a.width i) f g →
    ∃ g' : b.rd'.entry (b.repacket i p) (b.repacket i q), b.rd'.permit v (e.a.width i) g' ∧
      b.rd'.logs v (e.a.width i) f' g' ∧
      e.cast i g ≫ₐ (e.link i q).hom = (e.link i p).hom ≫ₐ e.cast' i g' := by
  finish_typed (e.tinsel i).joins


lemma job_board (U : UFrame I) (p q : b.rd.pk i) (f : b.rd.mat p q)
    (f' : b.rd'.mat (b.repacket i p) (b.repacket i q)) (m : Across b i U f f') (g : b.rd.entry p q)
    (h : b.rd.Boards v (e.a.width i) f g) :
    ∃ g', b.rd'.Boards v (e.a.width i) f' g' ∧
      e.cast i g ≫ₐ (e.link i q).hom = (e.link i p).hom ≫ₐ e.cast' i g' := by
  obtain ⟨_,a,r,s⟩ := e.job i U p q f f' g m h.ok h.fits
  exact ⟨_,⟨a,r⟩,s⟩

end Leg
end Tack
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

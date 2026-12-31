module
public import OAI.NumberTheory.Langlands.Gnossienne
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Porch.Voucher

/-!
# Domestic mail: common posting ABI
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

namespace Trail
variable (c : a.Trail)

open Porch

def Fits (d : Option D) {p} {Y : c.furnace.plan.cat} (q : Sq (c.kiln p) Y) : Prop :=
  ∀ b, q.rim b = c.coatA d b p

/-- Presentation of posting for the Trail.

No story hypotheses. The actual route will be `airmail`;
the structure lets us work independent of this implementation. -/
structure Route where
  C : Ac.{0}
  [abel : Abel C]
  [measured : EMeasured C]
  [linear : QLinear C]
  F : AF c.furnace.plan.cat C
  G : AF c.cistern.plan.cat C
  exactF : F.Exact
  exactG : G.Exact
  faithfulF : F.Faithful
  faithfulG : G.Faithful
  sizeF (X) : elen C (F X) = elen _ X
  sizeG (X) : elen C (G X) = elen _ X
  bill {d p Y} {q : Sq (c.kiln p) Y} (fit : c.Fits d q)
    {Z} (v : c.Veneer d p Z) : Voucher F q (G Z)
  shows {d p Y} {q : Sq (c.kiln p) Y} {fit : c.Fits d q} {Z} {v : c.Veneer d p Z}
    {e r W} {s : Sq (c.kiln r) W} {matchup : c.Fits e s} {X} {w : c.Veneer e r X}
    {f g} : Sends v w f g → (bill fit v).Shows (bill matchup w) f (G.map g)
  timing {d p Z} (v : c.Veneer d p Z) :
    Sends v v (c.dumbwaiterE.app _) (c.dumbwaiterA.app _)

attribute [instance] Route.abel Route.measured Route.linear

namespace Route

variable {c} (r : c.Route)
variable {d : Option D} {p : Batch a.engine.N} {Y : c.furnace.plan.cat}
variable {q : Sq (c.kiln p) Y} (fit : c.Fits d q)
variable {Z : c.cistern.plan.cat} (v : c.Veneer d p Z)

abbrev native (q : Sq (c.kiln p) Y) : Voucher r.F q (r.F Y) :=
  .native r.exactF _

def signet : IsoA (r.F Y) (r.G Z) :=
  (r.native q).iso (r.bill fit v)

lemma signet_tick :
    r.F.map (c.dumbwaiterE.app Y) ≫ₐ (r.signet fit v).hom =
      (r.signet fit v).hom ≫ₐ r.G.map (c.dumbwaiterA.app Z) := by
  have h := Voucher.shows_native r.exactF (Coat.scale_square c.dumbwaiterE q)
  exact h.natural (r.shows (r.timing v)) (by
    change ((c.dumbwaiterE.app (c.kiln p)) - (c.dumbwaiterE.app (c.kiln p))).push _ ≤ _
    rw [sub_self, Mor.zero_push]
    exact bot_le)

include r fit v in
lemma signet_size : elen _ Y = elen _ Z := by
  rw [← r.sizeF, ← r.sizeG]
  exact (elen r.C).iso (r.signet fit v)

variable (w : a.Ceramic)
variable {x y : Qty} (hp : Swarm a.old.st x p)

abbrev token : Voucher r.F (c.heartwood p) (r.G (c.nacre (c.parrot p))) :=
  r.bill (w.gear c hp) (c.egg p)

/-- Gear isomorphism in common posting. -/
def emblem : IsoA (r.F (c.bisque p)) (r.G (c.nacre (c.parrot p))) :=
  r.signet (w.gear c hp) (c.egg p)

lemma emblem_tick :
    r.F.map (c.dumbwaiterE.app (c.bisque p)) ≫ₐ (r.emblem w hp).hom =
      (r.emblem w hp).hom ≫ₐ r.G.map (c.dumbwaiterA.app (c.nacre (c.parrot p))) :=
  r.signet_tick (w.gear c hp) (c.egg p)

variable {q : Batch a.engine.N} (hq : Swarm a.old.st y q)
variable {f : MX a.engine p q} {g : MX c.engine (c.parrot p) (c.parrot q)}

lemma emblem_natural (e : c.passer.Matched f g) :
    r.F.map (c.bisqueMap f) ≫ₐ (r.emblem w hq).hom =
      (r.emblem w hp).hom ≫ₐ r.G.map (c.nacreMap g) := by
  obtain ⟨u,v,hu,hv,k⟩ := matched_wheels e
  have z : (r.token w hp).Shows (r.token w hq) _ _ := r.shows hv.egg
  exact (Voucher.shows_native _ hu.gear.2).natural z (k.gear w hq _)

lemma emblem_echo (e : ∀ᶠ i in U.f,
    (c.foam i).EchoM (a.j.level i) (f.val i ()) (c.reprise g i)) :
    r.F.map (c.bisqueMap f) ≫ₐ (r.emblem w hq).hom =
      (r.emblem w hp).hom ≫ₐ r.G.map (c.nacreMap g) :=
  r.emblem_natural w hp hq ((c.crossing_matched _).mpr e)

end Route

lemma matched_visible {p q : Batch a.engine.N} {f : MX a.engine p q}
    {g : MX c.engine (c.parrot p) (c.parrot q)}
    (e : c.passer.Matched f g) :
    (a.tusk p).Visible a.sleeve (a.tusk q) (a.tuskMap f) := by
  obtain ⟨_,_,k,_⟩ := matched_wheels e
  exact k.gear.1

end Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

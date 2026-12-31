module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Horizon
public import OAI.NumberTheory.Langlands.TightArmor

/-!
# Stock data on the horizon

Low interface for the twice-spooled horizontal actor.
A `Pontoon` is a tight stock on a larger category than the wires in use.
Restricting to the full image gives an armor with wire category having the
very same objects; restricting all the way back gives a raw stock `hull`.
Recall stock pullback transports predicates literally (no renaming);
the port of the armor still provides access to *all* the cuts.
This module uses pontoons both on base wires K and the twice-spooled
wires over K.

`Pier` models a successful construction of the latter pontoon as a step of
the former; its ultralimit identification specifies what passing through the
two spools sees at the fully active level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter WireSys Diagonal
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}

structure Pontoon (K : Ac.{0}) [Tensor K] (S : Store.{0}) where
  N : Ac.{0}
  [abel : Abel N]
  [tensor : Tensor N]
  [measured : Measured N]
  [tensorMeasured : TensorMeasured N]
  w : Stock N S
  [sound : w.Sound]
  scales : w.F.Scales 1
  t : TFun K N
  tight : w.Tight t

namespace Pontoon

attribute [instance] abel tensor measured tensorMeasured
-- `sound` is not made global: these can depend on the particular `t`, etc.
variable (p : Pontoon K S)

abbrev hull := p.w.pull p.t
abbrev raft := roof p.hull
abbrev hold := p.w.pull p.t.contract

theorem sound_hull : p.hull.Sound :=
  letI := p.sound
  p.w.sound_pull p.t p.tight.has_rank

theorem rank_hull (X : K) : p.hull.rank X = len p.N (p.t X) := by
  let := p.sound
  rw [p.w.pull_rank, ← p.w.len_eq, p.scales.len_mul, one_mul]

section
variable [QLinear K]

@[instance_reducible]
def armor : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Armor := letI := p.sound; p.tight.armor
abbrev port := (p.armor.port ()).pull p.t.expand

theorem expand_cyl (Y : K) {X} (x : p.port.sys.pred X) :
    p.port.sys.ten.cyl Y x = p.hull.sys.ten.cyl Y x :=
  p.hold.sys.map_aid (X := p.t.expand (X ⊗ₒ Y)) _

def toPort : p.hull.sys.Emb p.port.sys where
  toHom := .id _
  app_cyl Y _ x := (p.expand_cyl Y x).symm
  rk_app _ := rfl

def ofPort : p.port.sys.Emb p.hull.sys where
  toHom := .id _
  app_cyl Y _ x := p.expand_cyl Y x
  rk_app _ := rfl

end

theorem hull_sys : p.hull.sys = p.w.sys.pull p.t := rfl

end Pontoon

variable {σ : SpoolData K} (s : Stage σ S) (p : Pontoon K S)
    {M : Type} (A : UFrame M)

structure Pier where
  up : Pontoon (deck s A) (stall s A)
  cards : UL (extent s A) (fun a => (shoreline s p.hull A a).sys) up.hull.sys

namespace Pier

variable {s p A} (v : Pier s p A)

@[instance_reducible] def outlook : Outlook s p.hull A := ⟨v.up.raft,v.cards⟩

abbrev lakeWire := (yacht s A).seq v.up.t
abbrev lakeEval := v.lakeWire.toAF.seq v.up.w.F

abbrev Listens {X} (p' : ∀ _a : interval s (M := M), p.hull.sys.pred X)
    (q : v.up.hull.sys.pred (yacht s A X)) : Prop :=
  v.cards.cls p' = q

/-- The repeated mass gauge on double-spool wires. -/
abbrev mass (s : Stage σ S) (A : UFrame M) : SpoolData (deck s A) :=
  A.spoolMass (fun _ => thickness s)

structure Built : Prop where
  gauge (X) : v.up.hull.rank X = (mass s A).mass X
  buffered : v.outlook.Buffered
  holds {X} (q : Outlook.card (s := s) (H := p.hull) (A := A) X) (r) :
    (∀ a, (shoreline s p.hull A a).Holds r (q a)) →
    v.up.raft.Holds ((extent s A).cls fun _ => r) (v.cards.cls q)
  graphs {X Y : K} (f : interval s (M := M) → p.hull.arr X Y) :
    ∃ g, v.Listens (fun a => p.hull.F.graphSb (X := X) (Y := Y) (f a))
      (v.lakeEval.graphSb g)
  /-- On passive graphs (before active amplification), including
  graphs in the larger category. -/
  passive {X Y : K} (f : Mor (p.t X) (p.t Y)) :
    ∃ g : Mor (v.lakeWire X) (v.lakeWire Y),
      v.Listens (fun _ => p.hull.F.graphSb (X := X) (Y := Y) (p.w.F.map f))
        (v.lakeEval.graphSb (v.up.w.F.map g))

end Pier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

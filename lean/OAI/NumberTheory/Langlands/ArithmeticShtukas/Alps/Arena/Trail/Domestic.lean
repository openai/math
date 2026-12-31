module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.DomesticBase
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Atoll.Sailing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nautical

/-!
# The domestic route

Post in the burst assembly, using the Atoll. The two
sides give the same posted hall (and operator, and rims),
since loading and shipping commute with the broken-out
identification there.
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

/-- Year geometry for this EP policy. -/
def island (_c : a.Trail) : Yard.Atoll I where
  U := U
  c := x.cabin
  A := m.A
  w := a.j.level
  factor := a.j.factor
  nonneg i := (a.j.pos i).le

abbrev postage := c.island.post.plan.cat

abbrev postF : AF c.furnace.plan.cat c.postage := c.island.F

abbrev postG : AF c.cistern.plan.cat c.postage := c.island.G

abbrev freight (p : Batch a.engine.N) (i : I) : c.island.N :=
  (c.ash i (p i)).X

variable {p q : Batch a.engine.N}

lemma post_room (p) : c.postF (c.kiln p) = c.postG (c.arcade p) :=
  rfl

lemma post_drum (f : c.Roller p q) :
    c.postF.map (c.drum f) = c.postG.map (c.glide f) :=
  c.island.load_map (c.freight p) (c.freight q) f

lemma post_stock (f : ∀ i, Sb (c.parlor p i)) :
    c.postF.sub (c.furnace.shard (c.stock f)) =
      c.postG.sub (c.cistern.shard f) :=
  c.island.ship_sub (c.freight p) f

theorem postG_exact : c.postG.Exact := c.island.G_exact

variable {d e : Option D} {Y W : c.furnace.plan.cat}
    {r : Sq (c.kiln p) Y} {r' : Sq (c.kiln q) W}
    {X Z : c.cistern.plan.cat}

/-- Posting an actual-side veneer gives a voucher for any
fitting presentation. -/
def stamp (fit : c.Fits d r) (v : c.Veneer d p X) :
    Voucher c.postF r (c.postG X) where
  sq := c.postG_exact.sq (above v)
  rim b := by
    rw [fit b, ← c.stock_lintel]
    refine (c.postG_exact.rim _ _).trans ?_
    rw [above_rim]
    exact (c.post_stock _).symm

lemma shows_stamp (fit : c.Fits d r) (fit' : c.Fits e r')
    {v : c.Veneer d p X} {w : c.Veneer e q Z} {f g}
    (h : Sends v w f g) :
    (c.stamp fit v).Shows (c.stamp fit' w) f (c.postG.map g) := by
  obtain ⟨t, rfl, square⟩ := h
  rw [Voucher.Shows, post_drum]
  exact c.postG_exact.square square

/-- Clock motion, roller by scalar. -/
private def swing (p) : c.Roller p p :=
  fun i => (c.office.lamp i).τ.app _

private lemma swing_drum (p) : c.drum (c.swing p) = c.dumbwaiterE.app (c.kiln p) := by
  suffices (fun i => c.act i fun j => c.swing p ⟨i,j⟩) =
    (fun i => (c.stair i).app (c.loft i (p i))) from congrArg c.roll this
  funext i
  let : QLinear (c.island.hold i).A.op.C := m.minusQ
  let : QLinear (c.island.hold i).B.op.C := c.showpiece.lens.qLinear
  have h := (c.island.hold i).load_scalar (Cloud.normalize (x.W₀ i)) (c.freight p i)
  refine Eq.trans ?_ h
  refine congrArg ((c.island.hold i).load _ _) (funext fun j => ?_)
  exact congrArg (fun t => AT.app t (c.parlor p ⟨i,j⟩))
    (τ_clock a.j m.toPodium i)

lemma sends_clock (v : c.Veneer d p X) :
    Sends v v (c.dumbwaiterE.app _) (c.dumbwaiterA.app _) := by
  refine ⟨c.swing p, c.swing_drum p, ?_⟩
  have h := (AF.Exact.id _).square_app (AF.Exact.id _) c.dumbwaiterA (above v)
  rw [AF.Exact.id_sq] at h
  exact h

/-- Domestic posting route via year breakout to burst. -/
def airmail : c.Route where
  C := c.postage
  linear := by
    let : QLinear c.island.A.op.C := m.minusQ
    infer_instance
  F := c.postF
  G := c.postG
  exactF := c.island.F_exact
  exactG := c.postG_exact
  faithfulF := c.island.F_faithful
  faithfulG := c.island.G_faithful
  sizeF := c.island.F_elen
  sizeG := c.island.G_elen
  bill fit _ v := c.stamp fit v
  shows := c.shows_stamp _ _
  timing v := c.sends_clock v

end Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

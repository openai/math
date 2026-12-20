module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Expand

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Cell

open OAI.NumberTheory.HeckeWeil.G SlotsLA

/-- A rational matrix as linear map. -/
abbrev Route (I J : Slots) := (I → ℚ) →ₗ[ℚ] J → ℚ

variable {P Q : Slots → Type 1}
variable [∀ I, Lattice (P I)] [∀ I, BoundedOrder (P I)]
  [∀ I, Lattice (Q I)] [∀ I, BoundedOrder (Q I)]
variable (c : Cell P) (d : Cell Q)

def pad (K I : Slots) (k : K) (x : P I) : P (K.prod I) :=
  c.stack K I (K.only k x ⊥)

structure Corner : Prop where
  injective (K I : Slots) (k : K) : Function.Injective (c.pad K I k)
  fill (K I : Slots) (k : K) {y} : y ≤ c.pad K I k ⊤ → ∃ x, c.pad K I k x = y

structure Sync (r : ∀ I, P I → Q I → Prop) : Prop where
  bot (I) : r I ⊥ ⊥
  top (I) : r I ⊤ ⊤
  inf {I x y z w} : r I x y → r I z w → r I (x ⊓ z) (y ⊓ w)
  sup {I x y z w} : r I x y → r I z w → r I (x ⊔ z) (y ⊔ w)
  stack (K I : Slots) {x : K → P I} {y : K → Q I} : (∀ k, r I (x k) (y k)) →
    r (K.prod I) (c.stack K I x) (d.stack K I y)
  perm (I J : Slots) (e : I ≃ J) {x y} : r I x y →
    r J (c.perm I J e x) (d.perm I J e y)
  mix (I : Slots) (g : I.GLQ) {x y} : r I x y →
    r I (c.mix I g x) (d.mix I g y)
  reflect (K I : Slots) (k : K) {x y} : r (K.prod I) (c.pad K I k x) (d.pad K I k y) → r I x y

/-- Exact representation closed under all rectangular matrix images and
preimages. -/
structure Model where
  V : Type 1
  [group : AddCommGroup V]
  [isModule : Module ℚ V]
  read {I : Slots} : P I → Submodule ℚ (I → V)
  map {I J} : Route I J → P I → P J
  comap {I J} : Route I J → P J → P I
  read_le {I} (x y : P I) : read x ≤ read y ↔ x ≤ y
  read_bot (I) : read (⊥ : P I) = ⊥
  read_top (I) : read (⊤ : P I) = ⊤
  read_inf {I} (x y : P I) : read (x ⊓ y) = read x ⊓ read y
  read_sup {I} (x y : P I) : read (x ⊔ y) = read x ⊔ read y
  read_stack (K I : Slots) (x : K → P I) : read (c.stack K I x) = striped V (fun k => read (x k))
  read_perm (I J : Slots) (e : I ≃ J) (x) :
    read (c.perm I J e x) = (read x).map (relabel V e).toLinearMap
  read_mix (I : Slots) (g : I.GLQ) (x) :
    read (c.mix I g x) = (read x).map (expand V g.toLinearMap)
  read_map {I J} (f : Route I J) (x) : read (map f x) = (read x).map (expand V f)
  read_comap {I J} (f : Route I J) (x) : read (comap f x) = (read x).comap (expand V f)

attribute [instance] Model.group Model.isModule

structure SyncRoutes (r : ∀ I, P I → Q I → Prop) (m : Model c) (n : Model d) : Prop where
  map {I J} (f : Route I J) {x y} : r I x y → r J (m.map f x) (n.map f y)
  comap {I J} (f : Route I J) {x y} : r J x y → r I (m.comap f x) (n.comap f y)

class ExactTheory : Prop where
  model {P : Slots → Type 1} [∀ I, Lattice (P I)] [∀ I, BoundedOrder (P I)]
    {c : Cell P} : c.Win ⊥ ⊤ → c.Corner → Nonempty (Model c)
  sync {P Q : Slots → Type 1}
    [∀ I, Lattice (P I)] [∀ I, BoundedOrder (P I)]
    [∀ I, Lattice (Q I)] [∀ I, BoundedOrder (Q I)]
    {c : Cell P} {d : Cell Q} {r} (m : Model c) (n : Model d) :
    Sync c d r → SyncRoutes c d r m n

end OAI.NumberTheory.BSD.RADCOM.C02.Cell

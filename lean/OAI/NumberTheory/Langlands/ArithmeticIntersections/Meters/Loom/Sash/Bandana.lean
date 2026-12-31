module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Clothes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.SashRoll

/-!
# Loom: washed sash
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {c : Conservatory B} {p : Nat.Primes} {s : ℕ}

namespace Sash

structure Covers {X : ℕ → Type} [∀ s, Finite (X s)] (x : Sash c p X)
    (m : c.Mist p X) (v : ℕ → ℝ) : Prop extends Drapes x m v where
  wash (s : ℕ) : (x s).Wash

lemma bundle_wash {X I : Type} [Finite X] [Finite I] {x : Textile c p s X Unit} (h : x.Wash) :
    (bundle I x).Wash := Fabric.wash_stack fun _ => h.pull _

lemma Covers.roll (X : Lab finiteKit) {x : Sash c p (fun _ => X)} {m v} (h : x.Covers m v)
    (P : Spool) :
    (x.roll X P).Covers (m.roll X P) (fun s => Nat.card (P.index s) * v s) where
  toDrapes := roll_drapes X P h.toDrapes
  wash s := (bundle_wash (bundle_wash (h.wash s))).pull _

variable [Full B.R] {D : Type} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable [HaveSys] [Finite D]

lemma Covers.wrap (A : Row L.cat) {x : Sash c p A.lLab.flat} {m v} (h : x.Covers m v)
    (r : c.Roof p L) (wet : m.Wet Epoch.norming) :
    (x.wrap A v).Clothes (r.sheet A m wet) :=
  ⟨used A r h.toDrapes wet,fun s => ⟨h.wash s,h.wash s⟩⟩

end Sash
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

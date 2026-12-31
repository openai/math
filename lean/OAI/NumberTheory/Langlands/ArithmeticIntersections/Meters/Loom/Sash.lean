module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.FabricTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Mist.MistDraft

/-!
# Loom: pricing a textile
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

abbrev Sash (c : Conservatory B) (p : Nat.Primes) (X : ℕ → Type) [∀ s, Finite (X s)] :=
  ∀ s, Textile c p s (X s) Unit

namespace Sash

structure Drapes {X : ℕ → Type} [∀ s, Finite (X s)]
    (x : Sash c p X) (m : c.Mist p X) (v : ℕ → ℝ) : Prop where
  raw (s u) : (x s).raw u = m.pose s u
  price (s u) : (m.pose s u).val.price = v s
  tight : ∀ᶠ s in atTop, (x s).Tight (c.ceiling s)

variable [Full B.R] {D : Type} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable (A : Row L.cat)

@[implicit_reducible] def wrap (x : Sash c p A.lLab.flat) (v : ℕ → ℝ) :
    Bolt c p L A Unit :=
  fun s => ⟨_,x s,fun _ => -v s/2,.id _,_,x s,-(fun _ => -v s/2),.id _⟩

lemma used [HaveSys] [Finite D] (r : c.Roof p L)
    {x : Sash c p A.lLab.flat} {m : c.Mist p A.lLab.flat} {v}
    (h : x.Drapes m v) (wet : m.Wet Epoch.norming) :
    (x.wrap A v).Used (r.sheet A m wet) where
  raw s u := by
    simp only [Garb.raw, wrap, Roof.sheet,h.raw,h.price,EReal.toReal_coe]
    rfl
  fits := (h.tight.filter_mono haze_free).mono fun _ a => ⟨a,a⟩

end Sash
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

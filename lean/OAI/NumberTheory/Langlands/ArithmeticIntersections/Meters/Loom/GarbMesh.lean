module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Soak

/-!
# Loom: net bill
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
variable {X Y K J : Type} [Finite X] [Finite Y]
open PF PF.Charts

lemma Fabric.Wash.add {x : Textile c p s X K} {y : Textile c p s Y J}
    (h : x.Wash) (l : y.Wash) (w) : (x.add w y).Wash :=
  fun _ _ _ => soak_sup (h _) (l _)

namespace Garb
variable {A C : Space (B.prime p).L}
variable {x : Garb ((c.X s).localD p) A K} {y : Garb ((c.X s).localD p) C J}

def Mesh (x : Garb ((c.X s).localD p) A K) : Prop := x.low.Wash ∧ x.high.Wash

lemma Mesh.lsc [Finite K] [Finite J]
    (h : x.Mesh) (l : y.Mesh) (a b : Finset (Book c.N)) (f : Mat A C) (H : ℝ) :
    LowerSemicontinuous (fun u => (c.counter s u).p H
      ((x.showpiece (c.ceiling s) a u).connect f (y.showpiece (c.ceiling s) b u))) := by
  simp only [showpiece,counter, Scene.tariff, Scene.bill,Scene.window,Scene.window',
    Patch.connect,lay, Panel.state_of]
  refine Net.lsc (X := c.X s) (p := p) (L := x.L.abc × y.R.abc) ?_
  refine (Net.mul ?_ (Net.pull (Net.mul (h.1.trim a) ?_) Prod.fst)).mul
    (Net.pull ((Net.mul (l.2.trim b) ?_).vert H) Prod.snd)

  · let M := x.f ≫ₛ f ≫ₛ y.g
    exact token_mesh (L := x.L.abc × y.R.abc) (c.X s) p (.leaf x.L.port 0 0)
      (.leaf y.R.port H 0) .triv 0 (fun a (_ : Unit) => M a.1 a.2)
  · exact token_mesh (L := x.L.abc) (c.X s) p .one .one (.single (0,0)) x.s
      (fun i => spot i (aid _))
  · exact token_mesh (L := y.R.abc) (c.X s) p .one .one (.single (0,0)) (-y.v)
      (fun i => spot i (aid _))

end Garb
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

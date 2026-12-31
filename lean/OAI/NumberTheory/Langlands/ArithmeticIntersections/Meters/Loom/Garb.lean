module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.LoomSeam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Fabric.FabricSum

/-!
# Loom: dressing patches
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

open Patchwork Measurements Directed
open scoped Ac Classical

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N Ω : Type}
variable {p : Ω → Scene D (RayStar N) good} {w : Finset (Book N)}
variable {X Y K J : Type} [Finite X] [Finite Y]
variable {A B : Space D}

variable (p) in
structure Garb (A : Space D) (K : Type) where
  L : Space D
  low : Fabric p L.abc K
  s : L.abc → ℝ
  f : Mat L A
  R : Space D
  high : Fabric p R.abc K
  v : R.abc → ℝ
  g : Mat A R

namespace Garb
variable (w) (x : Garb p A K)

def Fits : Prop := x.low.Tight w ∧ x.high.Tight w

@[implicit_reducible] def raw (u) : Patch ((p u).canvas w) A :=
  lay x.f x.g x.s x.v (x.low.raw u) (x.high.raw u)

variable [Finite K]

@[implicit_reducible] def showpiece (c : Finset (Book N)) (u) :
    Patch ((p u).canvas w) A :=
  lay x.f x.g x.s x.v (x.low.trim c u) (x.high.trim c u)

variable {w x}

lemma Fits.bind (h : x.Fits w) (hc : (0,0) ∈ w) {c}
    (hg : ∀ a ∈ c, Stitchable p w a) {u}
    (hv : ((p u).canvas w).Valid) (hx : (x.raw w u).Good) :
    Bind (x.raw w u) (x.showpiece w c u) (Nat.card K) :=
  Loom.bind hv hc (x.low.stitch h.1 c u) (x.high.stitch h.2 c u)
    (h.1.trim_guard hg u) (h.2.trim_guard hg u) hx

end Garb
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

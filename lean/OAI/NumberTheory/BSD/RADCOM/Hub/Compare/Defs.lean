module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.Studio
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.BSD.RADCOM.Log OAI.NumberTheory.HeckeWeil.AR

variable {I : Type 1} {W V : Coh}

/-- Interpretation of letters as bundles. -/
structure Anchors (W : Coh) (I : Type 1) where
  val : I → W.C.Ob
  ok (i) : W.Bundle (val i)

namespace Anchors
variable (A : W.Anchors I) {x y : Expr I}

abbrev bun (x : Expr I) : W.C.Ob := x.eval A.val
abbrev host (x : Expr I) : W.G.Ob := W.η.ob (A.bun x)
abbrev top (x : Expr I) : W.G.Cut := (A.host x).full
abbrev arr (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : W.G.Arr := W.η.arr (f.eval A.val)

def Covers : Prop :=
  ∀ ⦃X⦄, W.Bundle X → ∃ x f, (f :ₒ A.bun x ⟶ X) ∧ f.Iso

end Anchors

/-- Comparison on cuts. -/
structure Comparison (A : W.Anchors I) (B : V.Anchors I) where
  cut : Expr I → W.G.Cut → V.G.Cut
  le {x U} : U ≤ A.top x → cut x U ≤ B.top x
  top (x) : cut x (A.top x) = B.top x
  bot (x) : cut x ⊥ = ⊥
  inf {x U V} : U ≤ A.top x → V ≤ A.top x →
    cut x (U ⊓ V) = cut x U ⊓ cut x V
  sup {x U V} : U ≤ A.top x → V ≤ A.top x →
    cut x (U ⊔ V) = cut x U ⊔ cut x V
  map {x y} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) {U} : U ≤ A.top x →
    cut y ((A.arr f).map U) = (B.arr f).map (cut x U)
  comap {x y} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) {U} : U ≤ A.top y →
    cut x ((A.arr f).comap U) = (B.arr f).comap (cut y U)
  right {x U} (y) : U ≤ A.top x →
    cut (x * y) (U * A.top y) = cut x U * B.top y
  len_cut {x U} : U ≤ A.top x → len (cut x U) = len U
  reg {x U} : W.Reg (A.bun x) U → V.Reg (B.bun x) (cut x U)
  deg {x U} : W.Reg (A.bun x) U →
    V.deg (B.bun x) (cut x U) = W.deg (A.bun x) U

variable {A : W.Anchors I} {B : V.Anchors I}

/-- Witnesses that a map extends a comparison. Iso component is on coherent
objects but identification of cuts is on generic fibers. -/
structure Comparison.Via [W.Strict] [V.Strict] (P : Comparison A B) (F : W.Map V) where
  iso : Expr I → V.C.Arr
  on (x) : iso x :ₒ F.c.ob (A.bun x) ⟶ B.bun x
  isIso (x) : (iso x).Iso
  one : iso 1 = 1
  plus (x y) : iso (x ⊞ y) = iso x ⊞ iso y
  mul (x y) : iso (x * y) = iso x * iso y
  cut {x U} : U ≤ A.top x →
    (V.η.arr (iso x)).map (F.g.cut U) = P.cut x U

/-- Additionally pressure preservation (specifically on anchors). -/
def Comparison.Deep (P : Comparison A B) : Prop :=
  ∀ x {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ),
    p.Nonneg → (∀ i, p.tgt i ≤ A.top x) →
    (V.D (B.bun x)).P (p.map (P.cut x)) t = (W.D (A.bun x)).P p t

class ComparisonTheory : Prop where
  extend {I : Type 1} {W V : Coh} [W.Strict] [W.Metric] [W.Trimmed] [W.G.FreeShape]
      [V.Strict] [V.Metric]
      {A : W.Anchors I} {B : V.Anchors I}
      (P : Comparison A B) :
    A.Covers → ∃ F : W.Map V, Nonempty (P.Via F)
  strong {I : Type 1} {W V : Coh} [W.Strict] [W.Metric] [W.Trimmed] [W.G.FreeShape]
      [V.Strict] [V.Metric]
      {A : W.Anchors I} {B : V.Anchors I}
      (P : Comparison A B) :
    A.Covers → P.Deep → ∃ F : W.Strong V, Nonempty (P.Via F.toMap)

end OAI.NumberTheory.BSD.RADCOM.Coh

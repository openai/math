module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bare
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Comp
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag OAI.NumberTheory.HeckeWeil.AR

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι} {W D : Coh} [W.Here]

/-- In extension, Packs over identity map. -/
abbrev Part (L : Joint U W D) := Pack (Strong.id W) L

structure Loom (L : Joint U W D) (G : QGroup) where
  slot : D.C.Ob
  profile : Profile G
  ρ : ℝ
  lifts : Part L → (ZSeq G ι → D.C.Ob) → D.C.Ob → Prop

variable {L : Joint U W D} {G : QGroup}
namespace Loom
variable (p : Loom L G)

abbrev base : D.G.Ob := D.η.ob p.slot

/-- Predicted degree from rank and degree of vertical asset. -/
def bill (r d : ℝ) : ℝ :=
  r * D.d p.slot + d * (p.ρ * p.profile.comass)

/-- Predicted degree based on the degree function on translates. -/
def invoice (r : ℝ) (g : Z G → ℝ) : ℝ :=
  r * D.d p.slot + p.ρ * ∫ z, g z * p.profile z ∂kappa G

/-- Equality in supermodularity (on regular cuts). -/
def Equality {W : Coh} (A : W.C.Ob) (x y : W.G.Cut) : Prop :=
  W.deg A (x ⊓ y) + W.deg A (x ⊔ y) = W.deg A x + W.deg A y

def Cap (A : Part L) (B : ZSeq G ι → D.C.Ob) (X : D.C.Ob) : Prop :=
  ∀ (N H : Part L) (x y : D.G.Cut) (g : Z G → ℝ),
    let x' := p.base.full * x
    let v := x * H.base.full
    let w := A.base.full * y
    let v' := x' * H.base.full
    let w' := (D.η.ob X).full * y
    let host := fun z => B z * N.tgt * H.tgt
    let host' := X * N.tgt * H.tgt
    N.NL → (A*N).Wit x → (N*H).Wit y →
    (∀ z, D.Reg (B z * N.tgt) x) →
    D.Reg (X * N.tgt) x' →
    D.deg (X * N.tgt) x' = p.bill (len x) (D.deg (B 1 * N.tgt) x) →
    (∀ z, Equality (host z) v w) → Equality host' v' w' →
    Continuous g → (∀ z, D.deg (host z) (v ⊓ w) = g (z.lim U)) →
    D.deg host' (v' ⊓ w') ≤ p.invoice (len (v ⊓ w)) g

/-- Witnessed asset arrow in identity bundle. -/
structure Wired (A : Part L) (B : ZSeq G ι → D.C.Ob)
    (A' : Part L) (B' : ZSeq G ι → D.C.Ob) (f : D.C.Arr) : Prop where
  on : f :ₒ B 1 ⟶ B' 1
  graph : A.Graph A' (D.η.arr f)

/-- Same arrow on the slot. -/
structure Arrow (X X' : D.C.Ob) (f F : D.C.Arr) : Prop where
  on : F :ₒ X ⟶ X'
  eta : D.η.arr F = p.base.id * D.η.arr f

structure Sound : Prop where
  slot : D.Bundle p.slot
  placed {A B X} : p.lifts A B X → Placed A B
  bundle {A B X} : p.lifts A B X → D.Bundle X
  eta {A B X} : p.lifts A B X → D.η.ob X = p.base * A.base
  degree {A B X} : p.lifts A B X → D.d X = p.bill (D.r (B 1)) (D.d (B 1))
  wire {A B X A' B' X' f} : p.lifts A B X → p.lifts A' B' X' →
    Wired A B A' B' f → D.Integral X X' (p.base.id * D.η.arr f)
  epi {A B X A' B' X' f g F G'} : p.lifts A B X → p.lifts A' B' X' →
    Wired A B A' B' f → Wired A B A' B' g → (f.copair g).Epi →
    p.Arrow X X' f F → p.Arrow X X' g G' → (F.copair G').Epi
  cap {A B X} : p.lifts A B X → p.Cap A B X

end Loom
end OAI.NumberTheory.BSD.RADCOM.Renew

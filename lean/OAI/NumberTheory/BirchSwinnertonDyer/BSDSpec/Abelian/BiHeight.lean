module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiLine

/-!
# The height pairing via a biextension

Use the height pairing on `A` times its dual, on rational points.
Given a biextension `P` on `A × B`, evaluate it at the point of the dual
corresponding to the extension given by `P` at a point of `B`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

namespace BiLine

variable {K : Type} [Field K] {A B : Points K} (P : BiLine A B)

/-- A map of extensions from E to the slice of P at y.
Coordinates are frames. -/
structure Bond (y : B.rational) (E : Extension A Unit) where
  app {S : Type} [CommRing S] (f : K →+* S) : E.G.pt f → P.E f
  fst {S : Type} [CommRing S] (f : K →+* S) x :
    P.fst (app f x) = E.p.app f x
  snd {S : Type} [CommRing S] (f : K →+* S) x :
    P.snd (app f x) = B.map f rfl y
  naturality {S T : Type} [CommRing S] [CommRing T] {f : K →+* S} {g : K →+* T}
      (i : S →+* T) (hi : i.comp f = g) x :
    app g (E.G.map i hi x) = P.map i hi (app f x)
  add {S : Type} [CommRing S] (f : K →+* S) x x' :
    app f (x + x') = (P.h f).add (app f x) (app f x')
  units {S : Type} [CommRing S] (f : K →+* S) u :
    app f (E.i.app f u) = (u ()).toMul • (P.h f).zero (B.map f rfl y)

def Bonds (y : B.rational) (E : Extension A Unit) : Prop :=
  Nonempty (P.Bond y E)

def Matches (D : Dual A) (u : B.rational →+ D.D) : Prop :=
  ∀ y, P.Bonds y (D.ext (u y))

variable [NumberField K]

/-- P-height. `SoundHeight` pins the value. -/
def height (x : A.rational) (y : B.rational) : ℝ :=
  Classical.epsilon fun h =>
    ∃ (C : Completions K) (D : Dual A) (q : D.D),
      P.Bonds y (D.ext q) ∧ ∃ H, IsHeight C D H ∧ H x q = h

structure SoundHeight : Prop where
  bond (y : B.rational) (D : Dual A) : ∃! q, P.Bonds y (D.ext q)
  match_exists (D : Dual A) : ∃! u, P.Matches D u
  bijective : P.IsDuality → ∀ (D : Dual A) u, P.Matches D u → Function.Bijective u
  value (C : Completions K) (D : Dual A) H :
    IsHeight C D H → ∀ x y q, P.Bonds y (D.ext q) → P.height x y = H x q

end BiLine

def BiHeight : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {A B : Points K}
    (P : BiLine A B), A.IsAV → B.IsAV → P.SoundHeight

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

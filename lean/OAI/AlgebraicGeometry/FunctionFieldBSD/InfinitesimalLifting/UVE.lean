module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomOver

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import Mathlib.Algebra.Exact.Basic

/-!
# Universal vector extensions

Our universal property includes the linearity requirement on vector parts.
(Beware `AGp.VecExt.Universal` is for characteristic zero!)

`U.IsUniversal test s` is the universal property after base change by
the point s, working in a category of test rings. We will use not only
the algebraic situation (all test rings), but also the dagger setting
(weakly complete test rings).
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {R : Type} [CommRing R]

/-- Underlying vector extension with coordinates on its vector group. -/
structure UVBase (A : AGp S) where
  n : ℕ
  E : AGp S
  p : E ⟶ A
  i {T : Type} [CommRing T] (s : S.pt T) : (Fin n → T) →+ E.pt s
  map_i {T T' : Type} [CommRing T] [CommRing T'] {s : S.pt T} {s' : S.pt T'}
    (φ : T →+* T') (h : s.map φ = s') (v : Fin n → T) :
    E.map φ h (i s v) = i s' (fun j => φ (v j))
  inj {T : Type} [CommRing T] (s : S.pt T) : Injective (i s)
  exact {T : Type} [CommRing T] (s : S.pt T) : Exact (i s) (p.pt s)
  surj {T : Type} [CommRing T] (s : S.pt T) : Surjective (p.pt s)

namespace UVBase

section
variable {A : AGp S}

attribute [simp] map_i

@[simp] lemma p_i (U : A.UVBase) (s : S.pt R) (v : Fin U.n → R) :
    U.p.pt s (U.i s v) = 0 :=
  (U.exact s _).mpr ⟨v,rfl⟩

lemma exists_add_i (U : A.UVBase) {s : S.pt R} {x y : U.E.pt s}
    (h : U.p.pt s x = U.p.pt s y) :
    ∃ v, y = x + U.i s v := by
  obtain ⟨v,hv⟩ := (U.exact s (y-x)).mp (by simp [h])
  exact ⟨v,by simp [hv]⟩

abbrev Test := (T : Type) → [CommRing T] → Prop

abbrev allTest : Test := fun _ => True

end

variable {K : Type} [CommRing K] {A : AGp (Sp K)}

@[simp] lemma mapPt_i (U : A.UVBase)
    {T D : Type} [CommRing T] [CommRing D] {i : K →+* T} {j : K →+* D}
    (φ : T →+* D) (h : φ.comp i = j) (v : Fin U.n → T) :
    U.E.mapPt φ h (U.i (Sp.pt i) v) = U.i (Sp.pt j) (fun a => φ (v a)) :=
  U.map_i ..

lemma over {T T' : Type} [CommRing T] [CommRing T']
    {i : R →+* T} {j : R →+* T'} {φ : T →+* T'} (s : K →+* R)
    (h : φ.comp i = j) : φ.comp (i.comp s) = j.comp s := by rw [← RingHom.comp_assoc,h]

/-- Normalized additive-torsor cocycle. -/
structure Cocy (A : AGp (Sp K)) (test : Test) (s : K →+* R) where
  val {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j)
    (x : A.atPt (i.comp s)) : D
  zero {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) :
    val t d φ h 0 = 0
  comp {T D B : Type} [CommRing T] [CommRing D] [CommRing B]
    {i : R →+* T} {j : R →+* D} {l : R →+* B}
    (t : test T) (d : test D) (b : test B)
    (φ : T →+* D) (h : φ.comp i = j) (ψ : D →+* B) (k : ψ.comp j = l)
    (x : A.atPt (i.comp s)) :
    val (j := l) t b (ψ.comp φ) (by rw [RingHom.comp_assoc,h,k]) x =
      ψ (val t d φ h x) + val d b ψ k (A.mapPt φ (over s h) x)

variable {test : Test} {s : K →+* R}

/-- A normalized splitting over E, linear on vector parts. -/
structure Split (U : A.UVBase) (c : Cocy A test s) where
  val {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) : T
  zero {T : Type} [CommRing T] (t : test T) (i : R →+* T) : val t i 0 = 0
  affine {T : Type} [CommRing T] (t : test T) (i : R →+* T)
    (z : U.E.atPt (i.comp s)) (r : T) (v : Fin U.n → T) :
    val t i (z + U.i _ (r • v)) = val t i z + r * val t i (U.i _ v)
  naturality {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) (z : U.E.atPt (i.comp s)) :
    val d j (U.E.mapPt φ (over s h) z) = φ (val t i z) + c.val t d φ h (U.p.pt _ z)

@[ext (iff := false)]
lemma Split.ext {U : A.UVBase} {c : Cocy A test s} {x y : U.Split c}
    (h : ∀ {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)),
      x.val t i z = y.val t i z) : x = y := by
  cases x
  cases y
  congr
  funext
  apply h

/-- Torsor splitting + auxiliary constancy of functions. -/
structure IsUniversal (U : A.UVBase) (test : Test) (s : K →+* R) : Prop where
  exists_split (c : Cocy A test s) : Nonempty (U.Split c)
  unique_split {c : Cocy A test s} (f g : U.Split c) : f = g
  rigidity (f : ∀ {T : Type} [CommRing T] (_t : test T) (i : R →+* T),
      A.atPt (i.comp s) → A.atPt (i.comp s) → T)
    (nat : ∀ {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
      (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) (x y : A.atPt (i.comp s)),
      f d j (A.mapPt φ (over s h) x) (A.mapPt φ (over s h) y) = φ (f t i x y))
    {T : Type} [CommRing T] (t : test T) (i : R →+* T) (x y : A.atPt (i.comp s)) :
    f t i x y = f t i 0 0

end UVBase

variable {K : Type} [CommRing K]

/-- Universal vector extension, with properties of its total space. -/
structure UVE (A : AGp (Sp K)) extends UVBase A where
  abVar : A.AbVar
  rdim (x : A.alg.X) : A.alg.π.rdim x = n
  smooth : Smooth E.alg.π
  universal {T : Type} [CommRing T] (s : K →+* T) :
    toUVBase.IsUniversal UVBase.allTest s

end OAI.NumberTheory.Transcendence.AGp

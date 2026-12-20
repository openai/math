module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Probe

/-!
# Čech H¹ using the probe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Probe

open CategoryTheory _root_.AlgebraicGeometry AGp.UVBase

variable {K R T S : Type} [CommRing K] [CommRing R] [CommRing T] [CommRing S]
    {A : AGp (Sp K)}

structure Match (P : Probe A) (s : K →+* R) (i : R →+* T) (x y : P.B →+* T) : Prop where
  left : x.comp P.base = i.comp s
  proj : P.proj x = P.proj y

namespace Match

variable {P : Probe A} {s : K →+* R} {i : R →+* T} {x y z : P.B →+* T}

lemma right (h : Match P s i x y) : y.comp P.base = i.comp s := by
  apply P.base_eq
  rw [← h.proj,P.proj_base,h.left]

lemma symm (h : Match P s i x y) : Match P s i y x := ⟨h.right,h.proj.symm⟩

lemma trans (h : Match P s i x y) (k : Match P s i y z) : Match P s i x z :=
  ⟨h.left,h.proj.trans k.proj⟩

lemma map (h : Match P s i x y) (φ : T →+* S) :
    Match P s (φ.comp i) (φ.comp x) (φ.comp y) :=
  ⟨over_comp h.left φ, by rw [proj_comp,proj_comp,h.proj]⟩

end Match

/-- Functorial function of a pair of probes over the same point. -/
structure Transition (P : Probe A) (test : Test) (s : K →+* R) where
  val {T : Type} [CommRing T] (t : test T) (i : R →+* T) (x y : P.B →+* T)
    (h : Match P s i x y) : T
  natural {T S : Type} [CommRing T] [CommRing S]
    (t : test T) (d : test S) (φ : T →+* S) (i : R →+* T)
    (x y : P.B →+* T) (h : Match P s i x y) :
    φ (val t i x y h) = val d (φ.comp i) (φ.comp x) (φ.comp y) (h.map φ)

/-- A 0-cochain. -/
structure Scalar (P : Probe A) (test : Test) (s : K →+* R) where
  val {T : Type} [CommRing T] (t : test T) (i : R →+* T) (x : P.B →+* T)
    (h : x.comp P.base = i.comp s) : T
  natural {T S : Type} [CommRing T] [CommRing S]
    (t : test T) (d : test S) (φ : T →+* S) (i : R →+* T)
    (x : P.B →+* T) (h : x.comp P.base = i.comp s) :
    φ (val t i x h) = val d (φ.comp i) (φ.comp x) (over_comp h φ)

variable {P : Probe A} {test : Test} {s : K →+* R}

namespace Transition

lemma natural' (c : Transition P test s)
    {t : test T} {d : test S} {i : R →+* T} {j : R →+* S}
    {x y : P.B →+* T} {x' y' : P.B →+* S} {h : Match P s i x y} {k : Match P s j x' y'}
    (φ : T →+* S) (hi : φ.comp i = j) (hx : φ.comp x = x') (hy : φ.comp y = y') :
    φ (c.val t i x y h) = c.val d j x' y' k := by subst j x' y'; exact c.natural ..

/-- Čech cocycle. -/
def Cocycle (c : Transition P test s) : Prop :=
  ∀ {T : Type} [CommRing T] (t : test T) (i : R →+* T) (x y z : P.B →+* T)
    (h : Match P s i x y) (k : Match P s i y z),
    c.val t i x z (h.trans k) = c.val t i x y h + c.val t i y z k

lemma Cocycle.self {c : Transition P test s} (hc : c.Cocycle)
    {t : test T} {i : R →+* T} {x : P.B →+* T} {h : Match P s i x x} :
    c.val t i x x h = 0 := add_left_cancel ((hc t i x x x h h).symm.trans (add_zero _).symm)

end Transition

lemma Scalar.natural' (b : Scalar P test s)
    {t : test T} {d : test S} {i : R →+* T} {j : R →+* S}
    {x : P.B →+* T} {x' : P.B →+* S}
    {h : x.comp P.base = i.comp s} {k : x'.comp P.base = j.comp s}
    (φ : T →+* S) (hi : φ.comp i = j) (hx : φ.comp x = x') :
    φ (b.val t i x h) = b.val d j x' k := by subst j x'; exact b.natural ..

/-- Every 1-cocycle is algebraic up to a coboundary. -/
def H1Surj (P : Probe A) (test : Test) (s : K →+* R) : Prop :=
  ∀ c : Transition P test s, c.Cocycle →
    ∃ (a : Transition P allTest s) (b : Scalar P test s),
      a.Cocycle ∧
      ∀ {T : Type} [CommRing T] (t : test T) (i : R →+* T) (x y : P.B →+* T)
        (h : Match P s i x y),
        c.val t i x y h = a.val trivial i x y h + (b.val t i y h.right - b.val t i x h.left)

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Probe

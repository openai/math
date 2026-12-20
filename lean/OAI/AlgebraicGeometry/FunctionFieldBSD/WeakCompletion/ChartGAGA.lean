module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Defs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic

/-!
# Dagger GAGA on a projective embedding: the low-degree outputs

Chart-local functions and cocycles are presented as natural rules of
evaluation on test points contained in one or more charts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA

open _root_.AlgebraicGeometry CategoryTheory Limits

variable {T S : Type} [CommRing T] [CommRing S]
    {X Y : Scheme.{0}} {ι : Type}

abbrev Tests := (T : Type) → [CommRing T] → Prop
abbrev alg : Tests := fun _ => True

def In (g : X ⟶ PSpace ι) (x : Sp T ⟶ X) (i : ι) : Prop :=
  ∀ t, g (x t) ∈ PSpace.chart i

variable {g : X ⟶ PSpace ι}

lemma In.comp {x : Sp T ⟶ X} {i : ι} (h : In g x i) (φ : T →+* S) :
    In g (Sp.map φ ≫ x) i := fun _ => h _

structure Local (g : X ⟶ PSpace ι) (test : Tests) where
  val {T : Type} [CommRing T] (t : test T) (x : Sp T ⟶ X) (i : ι) (hi : In g x i) : T
  nat {T S : Type} [CommRing T] [CommRing S] {t : test T} {d : test S}
    {x : Sp T ⟶ X} {y : Sp S ⟶ X} {i : ι} {h k}
    (φ : T →+* S) : Sp.map φ ≫ x = y → φ (val t x i h) = val d y i k

structure Cocycle (g : X ⟶ PSpace ι) (test : Tests) where
  val {T : Type} [CommRing T] (t : test T) (x : Sp T ⟶ X)
    (i j : ι) (hi : In g x i) (hj : In g x j) : T
  nat {T S : Type} [CommRing T] [CommRing S] {t : test T} {d : test S}
    {x : Sp T ⟶ X} {y : Sp S ⟶ X} {i j : ι} {hi hj ki kj}
    (φ : T →+* S) : Sp.map φ ≫ x = y → φ (val t x i j hi hj) = val d y i j ki kj
  trans {T : Type} [CommRing T] (t : test T) (x : Sp T ⟶ X) (i j k : ι) (hi hj hk) :
    val t x i k hi hk = val t x i j hi hj + val t x j k hj hk

def Local.Compatible {test : Tests} (b : Local g test) : Prop :=
  ∀ {T : Type} [CommRing T] (t : test T) (x : Sp T ⟶ X) (i j : ι) hi hj,
    b.val t x i hi = b.val t x j hj

structure Comparison (p : ℕ) (g : X ⟶ PSpace ι) : Prop where
  zero (b : Local g (WC p)) (h : b.Compatible) :
    ∃ a : Local g alg, a.Compatible ∧
      ∀ {T : Type} [CommRing T] (t : WC p T) (x : Sp T ⟶ X) (i : ι) hi,
        b.val t x i hi = a.val trivial x i hi
  one (c : Cocycle g (WC p)) :
    ∃ (a : Cocycle g alg) (b : Local g (WC p)),
      ∀ {T : Type} [CommRing T] (t : WC p T) (x : Sp T ⟶ X) (i j : ι) hi hj,
        c.val t x i j hi hj =
          a.val trivial x i j hi hj + (b.val t x j hj - b.val t x i hi)

def Glues {R : Type} [CommRing R] (test : Tests) (g : Sp R ⟶ PSpace ι) : Prop :=
  ∀ b : Local g test, b.Compatible →
    ∃ r : R, ∀ {T : Type} [CommRing T] (t : test T) (x : Sp T ⟶ Sp R)
      (i : ι) hi, b.val t x i hi = Sp.pre x r

structure Theorem : Prop where
  projective {p : ℕ} {R : Type} [CommRing R] (hR : DagFinite p R)
    {ι : Type} [Finite ι] {X : Scheme.{0}}
    (π : X ⟶ Sp R) (g : X ⟶ PSpace ι) (h : IsClosedImmersion (prod.lift π g)) :
    Comparison p g
  glue {R : Type} [CommRing R] {ι : Type} [Finite ι] (g : Sp R ⟶ PSpace ι) :
    Glues alg g
  solve {R : Type} [CommRing R] {ι : Type} [Finite ι] (g : Sp R ⟶ PSpace ι)
    (c : Cocycle g alg) :
    ∃ b : Local g alg, ∀ {T : Type} [CommRing T] x i j hi hj,
      c.val (T := T) trivial x i j hi hj = b.val trivial x j hj - b.val trivial x i hi

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA

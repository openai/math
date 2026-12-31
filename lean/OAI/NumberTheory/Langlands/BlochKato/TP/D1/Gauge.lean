module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Lace
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Badge

/-!
# Reading and comparison through an early seam
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

variable {T : Zoom E} {L : Fabric T.target.R (Paint K)} {S : Finset (Place ℚ)}
  {k : ℝ} {x y : ℕ} {a c : ℝ} {d : Paint K}

structure Gauge (K : Type) [Group K] [TopologicalSpace K] where
  δ : ℝ
  F : Seam K

namespace Gauge
variable (g : Gauge K) (S x y)

abbrev tip : Paint K := seam x y g.F

abbrev cuts (J : Set (Paint K)) := insert (g.tip x y) J

lemma sub (J) : {seam y x g.F.flip} ⊆ g.cuts x y J := by
  simp [cuts,tip,Seam.seam_flip]

abbrev fee := toll K S y g.δ

abbrev outD (d : Paint K) := d + g.fee S y

variable (D : Day K E)

abbrev arrow (c : ℝ) (J) :
    (D.bulb x c).CoOp (D.bulb y g.δ) (g.cuts x y J) (g.fee S y) :=
  D.ferry y x g.F.flip g.δ c _ (g.sub x y J)

abbrev target (J d) := Cells (D.bulb y g.δ) (g.cuts x y J) (g.outD S y d) 1

def reading (c J d) :
    Cells (D.bulb x c) J d 1 ⟶t g.target S x y D J d :=
  (((g.arrow S x y D c J).map le_rfl).H 1).comp
    (((D.bulb x c).res (Set.subset_insert ..) d).H 1)

def read (c J d) :
    D.room T x c J d 1 →ₗ[T.target.R] D.room T y g.δ (g.cuts x y J) (g.outD S y d) 1 :=
  showpiece T D.p (g.reading S x y D c J d)

end Gauge

namespace Day

variable (D : Day K E)

def beam (y δ J) : D.base.CoOp (D.bulb y δ) J 0 :=
  (D.ascend y 0 δ J).putR (D.lamp y J)

abbrev step (y δ J d j) :
    Cells D.base J d j ⟶t Cells (D.bulb y δ) J d j :=
  ((D.beam y δ J).map (add_zero d).le).H j

end Day

variable {D D' : Day K E}

def shine (M : Mallet T L D.scalar) (y δ J d j) :
    (L.slot J d).H j →ₗ[T.target.R] D.room T y δ J d j :=
  (showpiece T D.p (D.step y δ J d j)).comp (M.head J d j)

def Echo (M : Mallet T L D.scalar) (M' : Mallet T L D'.scalar)
    {y : ℕ} {δ : ℝ} {J d j}
    (u : D.room T y δ J d j) (v : D'.room T y δ J d j) : Prop :=
  ∃ w : (L.slot J d).H j, u = shine M y δ J d j w ∧ v = shine M' y δ J d j w

namespace Gauge
variable (g : Gauge K) (S x y)

abbrev cert (M : Mallet T L D.scalar) (J d) :=
  shine M y g.δ (g.cuts x y J) (g.outD S y d) 1

def badge (M : Mallet T L D.scalar) (M' : Mallet T L D'.scalar) (c J d) :
    Badge T.target (D.room T x c J d 1) (D'.room T x c J d 1) where
  proof := .of _ ((L.slot (g.cuts x y J) (g.outD S y d)).H 1)
  left := .of _ (D.room T y g.δ (g.cuts x y J) (g.outD S y d) 1)
  right := .of _ (D'.room T y g.δ (g.cuts x y J) (g.outD S y d) 1)
  x := g.read S x y D c J d
  y := g.read S x y D' c J d
  l := g.cert S x y M J d
  r := g.cert S x y M' J d

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.D1

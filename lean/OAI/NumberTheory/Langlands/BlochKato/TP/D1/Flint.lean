module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Dawn
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.MalletHead
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era

/-!
# Generators

Start with a scalar principal part on one beam, move, and take residue.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped Tower ENNReal

variable (K : Type) [Group K] [TopologicalSpace K]
    [GalCompact K] [MeasurableSpace K] [BorelSpace K]
    (E : Point)

/-- A seam with geometry bounds. -/
structure Flint where
  e : Seam K
  l : ℝ
  h : ℝ
  b : ℝ
  sash : e.Sash l h b
  pos : 0 < b

abbrev toll (S : Finset (Place ℚ)) (x : ℕ) (a : ℝ) := tack K x (Pixel.stamp S a)

variable {K E}

def Day.lamp (D : Day K E) (y : ℕ) (J) :
    D.base.CoOp (D.bulb y 0) J 0 :=
  ((D.staff.light y).putR ((D.base.powSpokes Unit).incl ∅ ())).cut (Set.empty_subset J)

def Day.dim (D : Day K E) (y : ℕ) (J) :
    (D.bulb y 0).CoOp D.base J 0 :=
  (((D.base.powSpokes Unit).proj ∅ ()).putR (D.staff.bare y)).cut (Set.empty_subset J)

namespace Flint

variable (f : Flint K)
variable (S : Finset (Place ℚ)) (k : ℝ) (x y : ℕ)

def short : Prop := f.h - f.l ≤ Real.log 2 / 10

abbrev mark : Paint K := seam x y f.e

abbrev fee := toll K S x (k * f.b)

abbrev inputD (d) := (d - f.fee S k x) + f.mark x y

lemma pay (d) : f.inputD S k x y d + f.fee S k x ≤ d + f.mark x y := by
  unfold inputD
  rw [add_right_comm,sub_add_cancel]

abbrev cuts : Set (Paint K) := insert (f.mark x y) ∅

lemma sub : {f.mark x y} ⊆ f.cuts x y := Set.singleton_subset_iff.mpr (Set.mem_insert ..)

variable (T : Zoom E) (D : Day K E)

def ignite (c : ℝ) :
    D.base.CoOp (D.bulb x c) (f.cuts x y) (f.fee S k x) :=
  (D.ferry x y f.e c 0 (f.fee S k x) (f.sub x y)).putR (D.lamp y _)

abbrev source (d) := Cells D.base (f.cuts x y) (f.inputD S k x y d) 0

lemma pierce (F : Fabric E.R (Paint K)) (d) :
    Pierce F ∅ (f.mark x y) (d + f.mark x y) d :=
  ⟨F.monic_empty (seam_nonneg f.sash.nonneg),rfl⟩

def cast (c d) :
    f.source S k x y D d ⟶t Cells (D.bulb x c) ∅ d 1 :=
  (throat (fun _ => f.pierce x y _ _)).comp
    (((f.ignite S k x y D c).map (f.pay S k x y d)).H 0)

variable (L : Fabric T.target.R (Paint K))

abbrev Seed (d) := (L.slot (f.cuts x y) (f.inputD S k x y d)).H 0

variable {D T L}

def gen (M : Mallet T L D.scalar) (c d) :
    f.Seed S k x y T L d →ₗ[T.target.R] D.room T x c ∅ d 1 :=
  (showpiece T D.p (f.cast S k x y D c d)).comp (M.head _ _ _)

end Flint

variable {T : Zoom E} (L : Fabric T.target.R (Paint K)) (S : Finset (Place ℚ)) (k : ℝ)
  (x y : ℕ) (c : ℝ) (d : Paint K)

/-- Input producing a generator in any day. -/
structure Spark where
  f : Flint K
  short : f.short
  affordable : f.b < c
  seed : f.Seed S k x y T L d

variable {L S k x y c d} {D : Day K E}

namespace Spark

def burn (s : Spark L S k x y c d) (M : Mallet T L D.scalar) :=
  s.f.gen S k x y M c d s.seed

def raise {a} (s : Spark L S k x y a d) (le : a ≤ c) : Spark L S k x y c d :=
  ⟨s.f, s.short, s.affordable.trans_le le, s.seed⟩

def grow (s : Spark L S k x y c d) {e} (le : d ≤ e) : Spark L S k x y c e :=
  ⟨s.f, s.short, s.affordable, ((L.up _ (add_le_add_left (sub_le_sub le le_rfl) _)).H 0) s.seed⟩

end Spark

end OAI.NumberTheory.Langlands.BlochKato.TP.D1

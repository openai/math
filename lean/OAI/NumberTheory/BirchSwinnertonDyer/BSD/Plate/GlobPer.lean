module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Glob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Route
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmPeriod

/-!
# Smooth periods of diagrams

An API hiding the construction via the constant sheaf and comparison of
Betti and smooth de Rham cohomology through their respective sheaf variants.

* `Glob.period` is the route.
* `D.globPer` on a diagram.
* `M.per` on a manifold.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open Function Sing

namespace Glob

noncomputable def period : Glob.Route ((Sing ℂ).pre StageCat.space) := by
  exact actual

theorem period_bijective : period.Bijective := by
  exact actual_bijective

theorem period_linear : period.Linear ℂ := by
  exact actual_linear

theorem period_cup :
    Glob.cup.Transport ((tCup ℂ).pre StageCat.space) period period period := by
  exact actual_cup

theorem period_bar :
    period.Square period Glob.bar
      ((tCoeff (starRingEnd ℂ).toAddMonoidHom).pre StageCat.space) := by
  exact actual_bar

end Glob

@[expose] section

namespace Dia

/-- Smooth period isomorphism: smooth de Rham cohomology to Betti. -/
@[instance_reducible] def globPer (D : Dia StageCat) :
    (D.ev Glob).Hom ((D.map StageCat.space).B ℂ) :=
  Glob.period.ev D

lemma globPer_bijective (D : Dia StageCat) : Bijective D.globPer :=
  Glob.period_bijective D

lemma globPer_linear (D : Dia StageCat) : D.globPer.Linear ℂ :=
  Glob.period_linear D

@[simp] lemma globPer_smul (D : Dia StageCat) (z : ℂ) (x) :
    D.globPer (z • x) = z • D.globPer x :=
  D.globPer_linear z x

variable {D E : Dia StageCat} {k : ℤ}

lemma globPer_natural (f : D.Hom E k) (x) :
    D.globPer (f.ev Glob x) = (f.map StageCat.space).B ℂ (E.globPer x) :=
  Glob.period.natural f x

lemma globPer_cup (D E : Dia StageCat) (x y) :
    (D.tensor E).globPer (Glob.cup.ev D E x y) =
      D.cupAlong E StageCat.space ℂ (D.globPer x) (E.globPer y) :=
  Glob.period_cup D E x y

lemma globPer_bar (D : Dia StageCat) (x) :
    D.globPer (Glob.bar.ev D x) =
      (D.map StageCat.space).extB (starRingEnd ℂ) (D.globPer x) :=
  Glob.period_bar D x

end Dia

namespace Stage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (M : Stage X) (N : Stage Y)

/-- Smooth period isomorphism. -/
@[instance_reducible] def per : M.dR.H.Hom (Betti X ℂ) :=
  Glob.period.vertex (.of M)

lemma per_bijective : Bijective M.per :=
  Glob.period_bijective (.of (.of M))

lemma per_linear : M.per.Linear ℂ :=
  Glob.period_linear (.of (.of M))

@[simp] lemma per_smul (z : ℂ) (x) :
    M.per (z • x) = z • M.per x :=
  M.per_linear z x

lemma per_dRPull {f : X → Y} (hf : M.Smooth N f) (x) :
    M.per ((M.dRPull N hf).H x) = bPull hf.continuous ℂ (N.per x) :=
  Glob.period.vertex_natural hf.hom x

lemma per_dRCup (x y) :
    M.per (M.dRCup.H x y) = bCup X ℂ (M.per x) (M.per y) :=
  Glob.period_cup.vertex (.of M) x y

lemma per_dRBar (x) :
    M.per (M.dRBar.H x) = bCoeff X (starRingEnd ℂ).toAddMonoidHom (M.per x) :=
  Glob.period_bar (.of (.of M)) x

@[simp] lemma per_one :
    M.per (M.dR.cl 1 M.dR_cycle_one) = bOne X ℂ := by
  obtain ⟨x,hx⟩ := M.per_bijective.2 (bOne X ℂ)
  rw [← bCup_bOne (M.per _), ← hx, ← per_dRCup]
  congr 1
  induction x using DG.H_induction
  simp

end Stage

lemma Dia.globPer_of (X : StageCat) :
    (of X).globPer = X.stage.per := rfl

end
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer

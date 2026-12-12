module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.LogGraph
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.QuotientTest
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.DualFactor
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality

/-!
# A formal criterion for pinned realizations
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open Availability Function

namespace RealizationRules

variable {R : Diagram} [CharZero R.K]
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

structure Detect (S : RealizationRules R) (p : R.Pick) (low : Set R.Pick) (d : ℕ)
    (X : FilteredComparison R J) (m : ℕ) (Z : FilteredComparison R I)
    (π : Matrix J I R.K) (C : Matrix I I R.K) (N : Matrix I I ℚ)
    (F : R.K → ModuleFlag R.K⸨X⸩ I) : Prop where
  proj : Z.To X π
  paint : Z.snap.GradingCompatibility p Z.F
  residueCompatibility : ResidueCompatibility Z.snap C N
  horizontal : Horizontal Z.conn Z.conn C
  kill : π * C = 0
  nz : C ≠ 0
  nil : IsNilpotent C
  det : Detects C π F m
  double : Doubles F
  arc (c D) : (F c).Griff (covL Z.conn D)
  anti (c) : Antitone (F c)
  arc_lr (c) : S.LR (Z.snap.tensor Z.snap.dual) ((F c).tensor (dualF Z.L))
  log_lr : m = 0 → ∀ t, S.LR (Z.snap.tensor Z.snap.dual) ((logFlag Z C t).tensor (dualF Z.L))
  proj_precise : m = 0 → Z.Out X π
  weight : m = 0 → Z.W.Good
  see : m = 0 → S.See low d (Z.snap.tensor Z.snap.dual)
    (Z.L.tensor (dualF Z.L)) (fun _ => Z.W.tensor (dualF Z.W))

def Detection (S : RealizationRules R) (p : R.Pick) (low : Set R.Pick) (d : ℕ)
    (X : FilteredComparison R J) (m : ℕ) : Prop :=
  ∃ (i : Type) (_ : DecidableEq i) (_ : Fintype i) (Z : FilteredComparison R i), ∃ π C N F,
    S.Detect p low d X m Z π C N F

variable {S : RealizationRules R} {p : R.Pick} {low : Set R.Pick} {d : ℕ}
variable {X : FilteredComparison R J}

lemma Detect.lr {m} {Z : FilteredComparison R I} {π C N F} (h : S.Detect p low d X m Z π C N F)
    {u} (i : (FilteredComparison.unit R).In X u) (c) :
    S.LR Z.snap (F c) :=
  peel_lr h.proj i h.paint.good (h.anti c) (h.arc_lr c)

theorem pinnedRealization {u} (i : (FilteredComparison.unit R).In X u) (still : X.snap.Still)
    (test : ∀ m, S.Detection p low d X m) : S.PinnedRealization low d X := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := test 0
  have o : S.On X := ⟨still, _, S.lr_map h.proj.goodMap h.proj.epi (h.lr i 0),
    fun D => (h.arc 0 D).map (h.proj.horizontal.covL_mulVec D)⟩
  refine ⟨o, rich h.residueCompatibility h.nz h.nil h.paint (h.log_lr rfl),
    peel_see (h.proj_precise rfl) i h.paint.good (h.weight rfl) (h.see rfl), ?_⟩
  intro m D
  obtain ⟨_,_,_,_,_,_,_,_,v⟩ := test m.toNat
  exact route p o v.proj i D v.residueCompatibility v.horizontal v.kill (by omega) v.det v.double (v.lr i) v.arc

end RealizationRules
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

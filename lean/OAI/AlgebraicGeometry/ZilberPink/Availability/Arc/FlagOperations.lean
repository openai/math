module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.LaurentFlags
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization

/-!
# Duals, tensors on represented flags
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Function Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags
open scoped PowerSeries

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [Field L]

namespace Loop

variable (d : Loop K R L)

open scoped LaurentSeries

variable [IsDomain R] [CharZero L]
variable {i j : Type} [Fintype i] [Fintype j]

open FlagGeneration
variable {d} {F : ModuleFlag K⸨X⸩ i} {G : ModuleFlag K⸨X⸩ j}

private lemma book_tensor (h : d.DescendsToFractionField F) (g : d.DescendsToFractionField G) :
    d.DescendsToFractionField (F.tensor G) ∧
    d.deck (F.tensor G) = (d.deck F).tensor (d.deck G) :=
  book (by rw [scale_tensor, h.back, g.back])

lemma DescendsToFractionField.tensor (h : d.DescendsToFractionField F) (g : d.DescendsToFractionField G) :
    d.DescendsToFractionField (F.tensor G) := (book_tensor h g).1

lemma DescendsToFractionField.deck_tensor (h : d.DescendsToFractionField F) (g : d.DescendsToFractionField G) :
    d.deck (F.tensor G) = (d.deck F).tensor (d.deck G) := (book_tensor h g).2

lemma Probe.view_tensor (p : d.Probe) (h : d.DescendsToFractionField F) (g : d.DescendsToFractionField G) :
    p.view (F.tensor G) = (p.view F).tensor (p.view G) := by
  unfold view
  rw [(book_tensor h g).2, scale_tensor]

private lemma book_dual (h : d.DescendsToFractionField F) :
    d.DescendsToFractionField (dualF F) ∧
    d.deck (dualF F) = dualF (d.deck F) :=
  book (by rw [scale_dual, h.back])

lemma DescendsToFractionField.dual (h : d.DescendsToFractionField F) :
    d.DescendsToFractionField (dualF F) := (book_dual h).1

lemma DescendsToFractionField.deck_dual (h : d.DescendsToFractionField F) :
    d.deck (dualF F) = dualF (d.deck F) := (book_dual h).2

lemma Probe.view_dual (p : d.Probe) (h : d.DescendsToFractionField F) :
    p.view (dualF F) = dualF (p.view F) := by
  unfold view
  rw [(book_dual h).2, scale_dual]

lemma reel_jump (d : Loop K R L) (r : ℤ) :
    d.DescendsToFractionField (ModuleFlag.jump r : ModuleFlag K⸨X⸩ i) :=
  (book (scale_jump (I := i) d.formal r)).1

lemma Probe.view_jump (p : d.Probe) (r : ℤ) :
    p.view (ModuleFlag.jump r : ModuleFlag K⸨X⸩ i) = ModuleFlag.jump r := by
  rw [view, (book (scale_jump (I := i) d.formal r)).2, scale_jump]

end Loop

end OAI.AlgebraicGeometry.ZilberPink.Availability

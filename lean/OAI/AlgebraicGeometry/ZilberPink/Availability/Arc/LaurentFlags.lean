module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.LaurentField
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison

/-!
# Represented Laurent flags

DescendsToFractionField: over the field of representable Laurent series, one can view
a flag over `K⸨X⸩` or in samples. Algebraic operations work uniformly.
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

/-- Descends to representable Laurent series. -/
def DescendsToFractionField (F : ModuleFlag K⸨X⸩ i) : Prop :=
  ∃ U : ModuleFlag d.Frac i, F = U.vecScale d.formal

open Classical in
def deck (F : ModuleFlag K⸨X⸩ i) : ModuleFlag d.Frac i :=
  if h : d.DescendsToFractionField F then h.choose else ⊥

def Probe.view {d : Loop K R L} (p : d.Probe) (F : ModuleFlag K⸨X⸩ i) : ModuleFlag L i :=
  (d.deck F).vecScale p.eval

variable {F : ModuleFlag K⸨X⸩ i} {G : ModuleFlag K⸨X⸩ j}

omit [Fintype i] in
lemma reel_of {U : ModuleFlag d.Frac i} (h : F = U.vecScale d.formal) : d.DescendsToFractionField F :=
  ⟨_, h⟩

variable {d}

omit [Fintype i] in
lemma DescendsToFractionField.back (h : d.DescendsToFractionField F) : (d.deck F).vecScale d.formal = F := by
  rw [deck, dite_eq_left h]
  exact h.choose_spec.symm

lemma DescendsToFractionField.deckGood (h : d.DescendsToFractionField F) (g : F.Good) : (d.deck F).Good := by
  rwa [← ModuleFlag.scale_good d.formal, h.back]

lemma book {U : ModuleFlag d.Frac i} (h : U.vecScale d.formal = F) :
    d.DescendsToFractionField F ∧ d.deck F = U := by
  have r := d.reel_of h.symm
  exact ⟨r, ModuleFlag.scale_injective d.formal (r.back.trans h.symm)⟩

lemma Probe.view_good (p : d.Probe) (h : d.DescendsToFractionField F) (g : F.Good) :
    (p.view F).Good := (ModuleFlag.scale_good ..).mpr (h.deckGood g)

lemma Probe.view_inj (p : d.Probe) (h : d.DescendsToFractionField F)
    {G : ModuleFlag K⸨X⸩ i} (j : d.DescendsToFractionField G) :
    p.view F = p.view G ↔ F = G :=
  ⟨fun e => by rw [← h.back, ← j.back, ModuleFlag.scale_injective p.eval e], congrArg _⟩

variable (d)

omit [Fintype i] [Fintype j] in
lemma formal_base_map (A : Matrix j i K) :
    (A.map d.base).map d.formal = castL A :=
  Matrix.ext fun _ _ => d.formal_base _

omit [Fintype i] [Fintype j] in
lemma Probe.eval_base_map {d : Loop K R L} (p : d.Probe) (A : Matrix j i K) :
    (A.map d.base).map p.eval = A.map d.σ :=
  Matrix.ext fun _ _ => p.eval_base _

variable {d}

private lemma book_map (h : d.DescendsToFractionField F) (A : Matrix j i K) :
    d.DescendsToFractionField (F.map (castL A)) ∧
    d.deck (F.map (castL A)) = (d.deck F).map (A.map d.base) :=
  book (by rw [ModuleFlag.scale_map, h.back, formal_base_map])

lemma DescendsToFractionField.map (h : d.DescendsToFractionField F) (A : Matrix j i K) :
    d.DescendsToFractionField (F.map (castL A)) := (book_map h A).1

lemma DescendsToFractionField.deck_map (h : d.DescendsToFractionField F) (A : Matrix j i K) :
    d.deck (F.map (castL A)) = (d.deck F).map (A.map d.base) := (book_map h A).2

lemma Probe.view_map (p : d.Probe) (h : d.DescendsToFractionField F) (A : Matrix j i K) :
    p.view (F.map (castL A)) = (p.view F).map (A.map d.σ) := by
  unfold view
  rw [(book_map h A).2, ModuleFlag.scale_map, eval_base_map]

private lemma book_comap (h : d.DescendsToFractionField F) (A : Matrix i j K) :
    d.DescendsToFractionField (F.comap (castL A)) ∧
    d.deck (F.comap (castL A)) = (d.deck F).comap (A.map d.base) :=
  book (by rw [ModuleFlag.scale_comap, h.back, formal_base_map])

lemma DescendsToFractionField.comap (h : d.DescendsToFractionField F) (A : Matrix i j K) :
    d.DescendsToFractionField (F.comap (castL A)) := (book_comap h A).1

lemma DescendsToFractionField.deck_comap (h : d.DescendsToFractionField F) (A : Matrix i j K) :
    d.deck (F.comap (castL A)) = (d.deck F).comap (A.map d.base) := (book_comap h A).2

lemma Probe.view_comap (p : d.Probe) (h : d.DescendsToFractionField F) (A : Matrix i j K) :
    p.view (F.comap (castL A)) = (p.view F).comap (A.map d.σ) := by
  unfold view
  rw [(book_comap h A).2, ModuleFlag.scale_comap, eval_base_map]

private lemma book_plus (h : d.DescendsToFractionField F) (g : d.DescendsToFractionField G) :
    d.DescendsToFractionField (F.plus G) ∧
    d.deck (F.plus G) = (d.deck F).plus (d.deck G) :=
  book (by rw [ModuleFlag.scale_plus, h.back, g.back])

lemma DescendsToFractionField.plus (h : d.DescendsToFractionField F) (g : d.DescendsToFractionField G) :
    d.DescendsToFractionField (F.plus G) := (book_plus h g).1

lemma DescendsToFractionField.deck_plus (h : d.DescendsToFractionField F) (g : d.DescendsToFractionField G) :
    d.deck (F.plus G) = (d.deck F).plus (d.deck G) := (book_plus h g).2

lemma Probe.view_plus (p : d.Probe) (h : d.DescendsToFractionField F) (g : d.DescendsToFractionField G) :
    p.view (F.plus G) = (p.view F).plus (p.view G) := by
  unfold view
  rw [(book_plus h g).2, ModuleFlag.scale_plus]

private lemma book_scale (d : Loop K R L) (U : ModuleFlag K i) :
    d.DescendsToFractionField (U.vecScale (algebraMap K _)) ∧
    d.deck (U.vecScale (algebraMap K _)) = U.vecScale d.base := by
  apply book
  have e : d.formal.comp d.base = algebraMap K _ := RingHom.ext d.formal_base
  rw [← e]
  exact funext fun _ => vecSpan_vecSpan ..

lemma reel_scale (d : Loop K R L) (U : ModuleFlag K i) :
    d.DescendsToFractionField (U.vecScale (algebraMap K _)) :=
  (book_scale d U).1

lemma Probe.view_scale (p : d.Probe) (U : ModuleFlag K i) :
    p.view (U.vecScale (algebraMap K _)) = U.vecScale d.σ := by
  have e : p.eval.comp d.base = d.σ := RingHom.ext p.eval_base
  rw [view, (book_scale d U).2, ← e]
  exact funext fun _ => vecSpan_vecSpan ..

end Loop

end OAI.AlgebraicGeometry.ZilberPink.Availability

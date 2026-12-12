module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Norms
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SliceStep
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Maxima

/-!
# Compact travel
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open FlagGeneration.GrowthBounds _root_.Topology Filter
open Groups (FI)

lemma traverse {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (P : GrowthTerm → X → X → Prop)
    (mono : ∀ s t, s.eval ≤ t.eval → ∀ x y, P s x y → P t x y)
    (trans : ∀ s t, BoundExists fun u => ∀ x y z, P s x y → P t y z → P u x z)
    (loc : ∀ x, ∃ S ∈ 𝓝 x, BoundExists fun u => ∀ y ∈ S, ∀ z ∈ S, P u y z)
    (x) {C} (h : IsCompact C) :
    BoundExists fun u => ∀ y ∈ C, P u x y := by
  choose U H L using loc
  have go (y) : BoundExists fun t => P t x y := by
    refine isPreconnected_univ.induction₂'
      (fun x y => BoundExists fun t => P t x y) ?_ ?_ (Set.mem_univ x) (Set.mem_univ y)
    · intro x _
      rw [nhdsWithin_univ]
      filter_upwards [H x] with y hy
      have hx := mem_of_mem_nhds (H x)
      exact ⟨⟨_,(L x).pay x hx y hy⟩, ⟨_,(L x).pay y hy x hx⟩⟩
    · exact fun a b c _ _ _ p q => ⟨_,(trans _ _).pay a b c p.pay q.pay⟩
  obtain ⟨t, _, e⟩ := h.elim_nhds_subcover U fun x _ => H x
  let f (z : t) := (trans (go z).bill (L z).bill).bill
  refine ⟨GrowthTerm.gather f,fun y hy => ?_⟩
  obtain ⟨z,hz,l⟩ := Set.mem_iUnion₂.mp (e hy)
  exact mono _ _ (GrowthTerm.le_gather f ⟨z,hz⟩) _ _
    ((trans _ _).pay _ _ _ (go z).pay ((L z).pay z (mem_of_mem_nhds (H z)) y l))

variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}

/-- Two-sided metric proximity, one-sided comparison-lattice proximity. -/
def CompactCost (V : ∀ m, PeriodVariation B (n m)) (t : GrowthTerm) (x y : B.U.Mark) :=
  ∀ m, ∃ d, Step (V m) x y d ∧ WithinBound ⟨m,.two⟩ (d, (((V m).P x)⁻¹ * (V m).P y).val) t

namespace UniformPeriod

variable [Tangent.Current]
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}
variable (h : UniformPeriod G c)
include h

def deposit := BoundExists.bill h.prices

lemma rank (m) : WithinBound ⟨m,.two⟩ (Fintype.card (n m)) h.deposit :=
  (BoundExists.pay h.prices m).fst

lemma omega (m) : WithinBound ⟨m,.two⟩ (V m).ω h.deposit :=
  (BoundExists.pay h.prices m).snd.snd.snd.snd

lemma J (m) : WithinBound ⟨m,.two⟩ (V m).J h.deposit :=
  (BoundExists.pay h.prices m).snd.snd.snd.fst

lemma roof : BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ (cap (V m).vine.pair) t := by
  start_ticket; intro m
  exact WithinBound.fixed.add ((h.rank m).castNat.mul
    ((BoundExists.pay h.prices m).snd.snd.fst.castNat.pow WithinBound.fixed))

lemma compact_fare
    (loc : ∀ x, ∃ S ∈ 𝓝 x, BoundExists fun t => ∀ y ∈ S, ∀ z ∈ S, CompactCost V t y z)
    (x) {C} (hc : IsCompact C) :
    BoundExists fun t => ∀ y ∈ C, CompactCost V t x y := by
  refine traverse _ ?_ ?_ loc x hc
  · intro s t le x y p m
    obtain ⟨_,d,l⟩ := p m
    exact ⟨_,d,l.widen (le m)⟩
  · intro s t; start_ticket
    intro x y z p q m
    obtain ⟨_,d,l⟩ := p m
    obtain ⟨_,e,k⟩ := q m
    apply Exists.intro _
    apply And.intro (d.trans e)
    apply WithinBound.pair (l.fst.add k.fst)
    simpa [← Units.val_mul, mul_assoc] using WithinBound.matMul (h.rank m) l.snd k.snd

end UniformPeriod

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

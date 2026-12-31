module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Tale
import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI

/-!
# Bounded measurable parameters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q U : Part E}

namespace Light

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [MeasurableSpace Y] [TopologicalSpace Y]
  {f : PhasePair G p → X} {g : PhasePair G p → Y}

lemma of_compact (s) (cs : IsCompact s) (in_s : ∀ z, f z ∈ s)
    (h : AEMeasurable f (legMeasure G p)) : Light f :=
  ⟨h, s, cs, Set.range_subset_iff.mpr in_s⟩

lemma const (x : X) : Light (fun _ : PhasePair G p => x) :=
  of_compact _ isCompact_singleton (fun _ => Set.mem_singleton _) aemeasurable_const

lemma pair (a : Light f) (b : Light g) : Light (fun z => (f z, g z)) := by
  obtain ⟨s,cs,hs⟩ := a.bounded
  obtain ⟨t,ct,ht⟩ := b.bounded
  exact of_compact _ (cs.prod ct)
    (fun z => ⟨hs (Set.mem_range_self z), ht (Set.mem_range_self z)⟩)
    (a.meas.prodMk b.meas)

lemma map [OpensMeasurableSpace X] [BorelSpace Y]
    (a : Light f) (k : X → Y) (h : Continuous k) : Light (fun z => k (f z)) := by
  obtain ⟨s,cs,hs⟩ := a.bounded
  exact of_compact _ (cs.image h) (fun z => ⟨_,hs (Set.mem_range_self z),rfl⟩)
    (h.measurable.comp_aemeasurable a.meas)

lemma pi {I : Type*} [Countable I] {k : PhasePair G p → I → X}
    (h : ∀ i, Light (fun z => k z i)) : Light k := by
  choose s cs hs using fun i => (h i).bounded
  exact of_compact _ (isCompact_univ_pi cs) (fun z i _ => hs i (Set.mem_range_self z))
    (AEMeasurable.of_eval (f := k) (fun i => (h i).meas))

variable {u v : PhasePair G p → ℝ}

lemma add (a : Light u) (b : Light v) : Light (fun z => u z + v z) :=
  (a.pair b).map (fun x => x.1 + x.2) (by fun_prop)

lemma sub (a : Light u) (b : Light v) : Light (fun z => u z - v z) :=
  (a.pair b).map (fun x => x.1 - x.2) (by fun_prop)

lemma mul (a : Light u) (b : Light v) : Light (fun z => u z * v z) :=
  (a.pair b).map (fun x => x.1 * x.2) (by fun_prop)

lemma simple (k : SimpleFunc (PhasePair G p) X) : Light k :=
  of_compact _ k.finite_range.isCompact Set.mem_range_self k.measurable.aemeasurable

lemma upper (a : Light u) : ∃ c, ∀ z, u z ≤ c := by
  obtain ⟨_,cs,hs⟩ := a.bounded
  obtain ⟨c,h⟩ := cs.bddAbove
  exact ⟨c,fun z => h (hs (Set.mem_range_self z))⟩

lemma lower (a : Light u) : ∃ c, ∀ z, c ≤ u z := by
  obtain ⟨_,cs,hs⟩ := a.bounded
  obtain ⟨c,h⟩ := cs.bddBelow
  exact ⟨c,fun z => h (hs (Set.mem_range_self z))⟩

lemma above (a : Light u) : ∀ᶠ c in atTop, ∀ z, u z ≤ c := by
  obtain ⟨c,h⟩ := a.upper
  exact (eventually_ge_atTop c).mono (fun _ l z => (h z).trans l)

lemma integrable (a : Light u) : Integrable u (legMeasure G p) := by
  obtain ⟨c,h⟩ := (a.map (fun x => ‖x‖) continuous_norm).upper
  exact Integrable.of_bound a.meas.aestronglyMeasurable c (.of_forall h)

lemma avg {S : Stencil E} {k : PhasePair G p → S.I → ℝ}
    (h : ∀ i, Light (fun z => k z i)) : Light (fun z => S.avg (k z)) :=
  (pi h).map S.avg (by unfold Stencil.avg; fun_prop)

lemma energy {k : PhasePair G p → m.Index → ℝ}
    (h : ∀ s, Light (fun z => k z s)) :
    Light (fun z => ‖tune m (k z)‖^2) :=
  (pi h).map (fun x => ‖tune m x‖^2)
    (((tune m).toLinearMap.continuous_of_finiteDimensional.norm).pow 2)

lemma curv {k : PhasePair G p → m.Index → ℝ}
    (h : ∀ s, Light (fun z => k z s)) (s) :
    Light (fun z => (tune m (k z)).curv s) :=
  (pi h).map (fun x => (tune m x).curv s)
    ((continuous_apply s).comp
      (Curve.continuous_curv (tune m).toLinearMap.continuous_of_finiteDimensional))

end Light

namespace Nib

variable (d e : Nib B) (z : PhasePair G p) (s : ℝ)

lemma light [SecondCountableTopology G] {s : ℝ} (hs : 0 ≤ s) :
    Light (fun z : PhasePair G p => d.foot z s) := by
  obtain ⟨C,h⟩ := B.bounded_foot (p := p) hs d.compact
  exact Light.of_compact _ isCompact_Icc (fun z => abs_le.mp (h z)) (B.aemeasurable_foot s d.compact)

@[simp] lemma zero : Nib.foot (0 : Nib B) z s = 0 := B.foot_zero z s

lemma add : foot (d+e) z s = d.foot z s + e.foot z s :=
  B.foot_add z s d.compact e.compact

lemma sub : foot (d-e) z s = d.foot z s - e.foot z s :=
  B.foot_sub z s d.compact e.compact

lemma smul (c : ℝ) : foot (c • d) z s = c * d.foot z s :=
  B.foot_smul z s c d.val

lemma mono {s} (hs : 0 ≤ s) {d e : Nib B} (l : d ≤ e) : d.foot z s ≤ e.foot z s := by
  rw [← sub_nonneg, ← sub]
  exact B.foot_nonneg z hs (show (0 : Nib B) ≤ e-d from sub_nonneg.mpr l)

end Nib

end OAI.NumberTheory.Langlands.BlochKato.Sheets

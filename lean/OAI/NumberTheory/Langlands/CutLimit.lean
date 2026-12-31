module

public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutLift
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Cut lattice topology and spans
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter
open scoped Topology
variable {S : RankPP Mat}

namespace Cut

instance : OrderClosedTopology (Cut S) := RankMetric.orderClosedTopology _
instance : TopologicalLattice (Cut S) := RankMetric.topologicalLattice _

theorem dist_eq (X Y : Cut S) : dist X Y = (X ⊔ Y).rk - (X ⊓ Y).rk := rdist_eq X Y

theorem dist_eq_gap (X Y : Cut S) : dist X Y = X.gap Y + Y.gap X := rfl

theorem dist_of_le {X Y : Cut S} (h : X ≤ Y) : dist X Y = Y.rk - X.rk := rdist_of_le h

theorem gap_le_dist (X Y : Cut S) : X.gap Y ≤ dist X Y := gap_le_rdist X Y

theorem abs_rk_sub_le_dist (X Y : Cut S) : |X.rk - Y.rk| ≤ dist X Y :=
  abs_rk_sub_le_rdist X Y

protected theorem continuous_rk : Continuous (Cut.rk (S := S)) := Langlands.continuous_rk

protected theorem continuous_gap : Continuous (fun p : Cut S × Cut S => p.1.gap p.2) :=
  Langlands.continuous_gap

variable {a : Mat}

@[simp] theorem dist_place (e : Frame a) (p q : S.pred a) :
    dist (place e p) (place e q) = dist p q := by
  rw [dist_eq, ← place_sup, ← place_inf, rk_place, rk_place, S.dist_eq]
  rfl

theorem isometry_place (e : Frame a) : Isometry (place (S := S.toPP) e) :=
  Isometry.of_dist_eq (dist_place e)


section
variable [S.Complete]

instance : RankCC (Cut S) := by
  apply RankMetric.rankCC
  intro X Y
  obtain ⟨a, e, p, rfl⟩ := Y.exists_place
  have hsub : Icc X (place e p) ⊆ range (place e) := by
    intro Z hZ
    obtain ⟨q, rfl⟩ := ((place_in e p).of_le hZ.2).exists_place
    exact ⟨q, rfl⟩
  intro l hc hl
  have hc' := (isometry_place (S := S) e).isUniformInducing.isComplete_range
  obtain ⟨z, _, hz⟩ := hc' l hc (hl.trans (principal_mono.mpr hsub))
  let := hc.1
  exact ⟨z, isClosed_Icc.mem_of_tendsto (show Tendsto id l _ from hz)
    (by exact le_principal_iff.mp hl), hz⟩

instance : SupConvergenceClass (Cut S) := RankMetric.supConvergenceClass _
instance : InfConvergenceClass (Cut S) := RankMetric.infConvergenceClass _

end

section

variable {T : PP Mat} {ι : Sort*} {f : ι → Cut T} {X : Cut T}

theorem span_eq (h : IsLUB (range f) X) : span f = X := by
  classical
  have e : ∃ x, IsLUB (range f) x := ⟨X, h⟩
  rw [span, dite_eq_left e]
  exact e.choose_spec.unique h

theorem span_le (h : ∀ i, f i ≤ X) : span f ≤ X := by
  unfold span
  split
  next e => exact e.choose_spec.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  next => exact bot_le

theorem bdd_range (X : Cut T) (h : ∀ i, f i ≤ X) : BddAbove (range f) :=
  ⟨X, by rintro _ ⟨i, rfl⟩; exact h i⟩

end

variable [S.Complete]

section

variable {ι : Sort*} {f : ι → Cut S} {X : Cut S}

theorem isLUB_span (b : BddAbove (range f)) : IsLUB (range f) (span f) := by
  suffices e : ∃ x, IsLUB (range f) x by
    rw [span_eq e.choose_spec]
    exact e.choose_spec
  rcases (range f).eq_empty_or_nonempty with e|ne
  · rw [e]; exact ⟨⊥, isLUB_empty⟩
  · exact Ranked.exists_isLUB _ ne b

theorem le_span (b : BddAbove (range f)) (i : ι) : f i ≤ span f :=
  (isLUB_span b).1 (mem_range_self _)

theorem span_le_iff (b : BddAbove (range f)) : span f ≤ X ↔ ∀ i, f i ≤ X :=
  ⟨fun h i => (le_span b i).trans h, span_le⟩

theorem span_mono {g : ι → Cut S} (b : BddAbove (range g)) (h : ∀ i, f i ≤ g i) :
    span f ≤ span g :=
  span_le fun i => (h i).trans (le_span b i)

end

section

variable {ι : Type*} {f : ι → Cut S}

theorem tendsto_span (b : BddAbove (range f)) :
    Tendsto (fun s : Finset ι => s.sup f) atTop (𝓝 (span f)) := by
  apply tendsto_atTop_isLUB
  · exact fun _ _ h => Finset.sup_mono h
  constructor
  · rintro _ ⟨s, rfl⟩
    exact Finset.sup_le fun i _ => le_span b i
  · intro X h
    apply span_le
    intro i
    simpa using h (mem_range_self ({i} : Finset ι))

/-- Span induction for properties stable by limits and joins. -/
theorem span_induction (b : BddAbove (range f)) {P : Cut S → Prop} (bot : P ⊥)
    (sup : ∀ x y, P x → P y → P (x ⊔ y)) (closed : IsClosed {x | P x}) (base : ∀ i, P (f i)) :
    P (span f) := by
  classical
  refine closed.mem_of_tendsto (tendsto_span b) (.of_forall ?_)
  intro s
  change P (s.sup f)
  induction s using Finset.induction_on with
  | empty => simpa using bot
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact sup _ _ (base i) ih

theorem tendsto_span_mono [Preorder ι] (b : BddAbove (range f)) (h : Monotone f) :
    Tendsto f atTop (𝓝 (span f)) :=
  tendsto_atTop_isLUB h (isLUB_span b)

end

end Cut

variable {α : Type*} {l : Filter α} {f g : α → Cut S} {X Y : Cut S}

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.cut_rk (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => (f a).rk) l (𝓝 X.rk) :=
  (Cut.continuous_rk.tendsto _).comp h

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.cut_gap (h : Tendsto f l (𝓝 X)) (k : Tendsto g l (𝓝 Y)) :
    Tendsto (fun a => (f a).gap (g a)) l (𝓝 (X.gap Y)) := by
  have e := (Cut.continuous_gap.tendsto (X, Y)).comp (h.prodMk_nhds k)
  exact e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

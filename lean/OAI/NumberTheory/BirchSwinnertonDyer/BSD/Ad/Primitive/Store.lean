module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Energy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirMirror

/-!
# Storing primitives

Basic bounds, pullback, compactness by ultrafilters.

Work with *amounts*, i.e., pointwise ultralimits of measures on
each field and measurable piece. On closed surfaces with nice fields,
the amounts constitute a measure because paired with their mirror amounts
they sum to a finite measure.
Thus they define a primitive by `Seed`.
In general the measure of the resulting primitive on any piece is a lower
bound on amount, by superadditivity of amount and covering by closed-surface patches.
This is an equality on finite-Dirichlet pieces, again by the mirror budget.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


open W

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]

namespace Primitive

lemma balance (e : Primitive X) : Balance e.toCharge (dir X) :=
  Balance.of_plane e.mirror

lemma both (e : Primitive X) {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (f : S → X) (s) :
    e.mass f s + e.mass (f ∘ ofMirror) (ofMirror ⁻¹' s) = 2 * (dir X).mass f s :=
  e.balance.eq f s

namespace Store
section
variable {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

lemma bound (e : Primitive X) (f : S → X) (s : Set S) :
    e.mass f s ≤ 2 * (dir X).mass f s :=
  le_self_add.trans (e.both f s).le

lemma mass_const (e : Primitive X) (o : X) :
    e.mass (fun _ : S => o) = 0 := by
  ext s _
  have h := bound e (fun _ => o) s
  simpa [dir_const] using h

lemma mass_lt_top [T2Space S] (e : Primitive X) {f : S → X}
    {s : Set S} (hs : IsCompact s) (hf : ∀ z ∈ s, NiceAt f z) :
    e.mass f s < ∞ :=
  (bound ..).trans_lt (ENNReal.mul_lt_top (by norm_num) (dir_mass_lt_top hs hf))

end

section
variable {M N : Type*} [MetricSpace M] [MetricSpace N] {p : M → N}

lemma nice_iso {S : Type} [TopologicalSpace S] [Surface S]
    (hd : Isometry p) (f : S → M) (x) : NiceAt (p ∘ f) x ↔ NiceAt f x :=
  ⟨fun h => h.of_dist_le (C:=1) (Eventually.of_forall fun _ => by simp [hd.dist_eq]),
    hd.lipschitzWith.lipAt.comp_nice⟩

lemma dir_iso_plane (hd : Isometry p) (f : ℂ → M) :
    (dir N).mass (p ∘ f) = (dir M).mass f := by
  simp [dir_mass_eq,← niceAt_iff_lipAt,nice_iso hd,dirDensity,speed,hd.dist_eq]

def pullCharge (c : Charge N) (hd : Isometry p) : Charge M where
  mass f := c.mass (p ∘ f)
  off f := by simpa only [nice_iso hd] using c.off (p ∘ f)
  compat q _ _ _ hs hq h := c.compat q hs hq fun _ hx =>
    (h _ hx).mono fun _ he => congrArg p he

end

def pull (e : Primitive Y) {p : X → Y} (hp : Preserves p) (hd : Isometry p) :
    Primitive X where
  toCharge := pullCharge e.toCharge hd
  mirror f _ hs := by
    rw [← dir_iso_plane hd f]
    exact e.mirror (p ∘ f) hs
  total hf :=
    (e.total (fun _ => (nice_iso hd _ _).mpr (hf _))).trans (hp.energy_eq hd hf)

variable {ι : Type*} (q : ι → Primitive X) (l : Ultrafilter ι)

section
variable {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

def cost (f : S → X) :=
  amount l (fun i => (q i).mass f)

lemma cost_both (f : S → X) (s : Set S) :
    cost q l f s + cost q l (f ∘ ofMirror) (ofMirror ⁻¹' s) = 2 * (dir X).mass f s := by
  let n (i) : Measure S := (q i).mass (X:=Mirror S) (f ∘ ofMirror)
  exact amount_balance l (fun i => (q i).mass f) n s _ fun i => (q i).both f s

lemma law (f : S → X) (hf : (dir X).mass f univ < ∞) :
    ∃ ν : Measure S, ∀ s, MeasurableSet s → ν s = cost q l f s := by
  have : IsFiniteMeasure ((dir X).mass f) := ⟨hf⟩
  let n (i) : Measure S := (q i).mass (X:=Mirror S) (f ∘ ofMirror)
  refine (budget_amount ..).realizes (budget_amount l n)
    ((dir X).mass f + (dir X).mass f) (fun s _ => ?_)
  rw [Measure.add_apply,← two_mul]
  exact cost_both q l f s

end

lemma closed_law {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    [MeasurableSpace S] [BorelSpace S]
    (f : S → X) (hf : ∀ z, NiceAt f z) :
    ∃ ν : Measure S, ∀ s, MeasurableSet s → ν s = cost q l f s :=
  law q l f (dir_mass_lt_top isCompact_univ (fun _ _ => hf _))

lemma cost_rel {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {T : Type} [TopologicalSpace T] [Surface T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {f : S → X} {g : T → X} {p : Patch S T} {K} (hK : MeasurableSet K)
    (r : Rel p K f g) :
    cost q l f K = cost q l g (p '' K) :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_amount ..) (tendsto_amount ..)
    (Eventually.of_forall fun _ => r.mass _ hK)

def seed : Seed X where
  pay f hf := (closed_law q l f hf).choose
  rule hf hg p _ hs r := by
    rw [(closed_law q l _ hf).choose_spec _ hs,
      (closed_law q l _ hg).choose_spec _ (p.measurable_image hs r.source)]
    exact cost_rel q l hs r

lemma closed {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    [MeasurableSpace S] [BorelSpace S]
    {f : S → X} (hf : ∀ z, NiceAt f z) {s} (hs : MeasurableSet s) :
    (seed q l).charge.mass f s = cost q l f s := by
  rw [(seed q l).charge_pay hf]
  exact (closed_law q l f hf).choose_spec s hs

lemma seed_balance : Balance (seed q l).charge (dir X) := by
  refine Balance.of_torus (fun f hf s hs => ?_)
  rw [closed q l hf hs, closed q l (f:=f ∘ ofMirror)
    (fun _ => (niceAt_ofMirror ..).mpr (hf _)) (show MeasurableSet (ofMirror ⁻¹' s) from hs)]
  exact cost_both q l f s

def ul : Primitive X where
  toCharge := (seed q l).charge
  mirror f _ hs := (seed_balance q l).plane f hs
  total := by
    intro S _ _ _ _ _ _ _ f hf
    rw [measureReal_def,closed q l hf MeasurableSet.univ]
    have ha (i) : (q i).mass f univ = ENNReal.ofReal (energy f) := by
      rw [← (q i).total hf, measureReal_def,
        ENNReal.ofReal_toReal (mass_lt_top _ isCompact_univ (fun _ _ => hf _)).ne]
    have hc : cost q l f univ = ENNReal.ofReal (energy f) :=
      tendsto_nhds_unique (tendsto_amount ..) (tendsto_const_nhds.congr fun i => (ha i).symm)
    rw [hc, ENNReal.toReal_ofReal (energy_nonneg hf)]

lemma ul_le {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (f : S → X) {s} (hs : MeasurableSet s) :
    (ul q l).mass f s ≤ cost q l f s := by
  have hb : Budget (cost q l f) := budget_amount ..
  rw [← measure_inter_conull ((ul q l).off f)]
  have hs' := hs.inter (isOpen_niceAt (f:=f)).measurableSet
  refine le_trans ?_ (hb.mono hs' hs inter_subset_left)
  refine measurable_local hs' (fun s => (ul q l).mass f s ≤ cost q l f s) (by simp) ?_ ?_
  · intro u hu hd he h
    rw [← he,measure_iUnion hd hu]
    exact (ENNReal.tsum_le_tsum h).trans (hb.tsum_le hu hd)
  · intro x hx
    obtain ⟨p,_,hg,_,hn,r⟩ := germ_torus hx.2
    refine ⟨_,hn,fun _ ht _ ht' => ?_⟩
    rw [(r.mono ht').mass _ ht, cost_rel q l ht (r.mono ht')]
    exact (closed q l hg (p.measurable_image ht (r.mono ht').source)).le

lemma converges_ul : Converges q l (ul q l) := by
  constructor
  intro S _ _ _ _ _ f s hs hf
  have he : (ul q l).mass f s = cost q l f s := by
    have ht : (ul q l).mass (f ∘ ofMirror) (ofMirror ⁻¹' s) < ∞ :=
      le_add_self.trans_lt (((ul q l).both f s).trans_lt (ENNReal.mul_lt_top (by norm_num) hf))
    refine le_antisymm (ul_le q l f hs) ((ENNReal.add_le_add_iff_right ht.ne).mp ?_)
    rw [(ul q l).both, ← cost_both q l]
    exact add_le_add le_rfl (ul_le q l _ hs)
  rw [he]
  exact tendsto_amount ..

end Store
end Primitive
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

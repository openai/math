module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# Sorting degrees on nonempty regular domains

Variants of `Good` not requiring validity/normalization at the bottom.
Useful with interval restrictions, keeping the absolute ambient degree.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology

/-- The rank pseudometric. -/
class DistRank (L : Type*) [ValLat L] [PseudoMetricSpace L] : Prop where
  eq (x y : L) : dist x y = d1 x y

instance {L : Type*} [RankLat L] : DistRank L := ⟨dist_eq_d1⟩
instance {C : Sheet} [C.Length] : DistRank C.Cut := ⟨Sheet.Cut.dist_eq⟩

namespace DistRank

section
variable {L : Type*} [ValLat L] [PseudoMetricSpace L] [DistRank L]

lemma tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → L} {x : L} :
    Tendsto f l (𝓝 x) ↔ Tendsto (fun i ↦ d1 (f i) x) l (𝓝 0) := by
  simp only [← DistRank.eq]
  exact tendsto_iff_dist_tendsto_zero

lemma len_lipschitz : LipschitzWith 1 (len : L → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, DistRank.eq] using abs_sub_le_d1 x y

scoped instance (priority := low) : ContinuousLen L := ⟨len_lipschitz.continuous⟩

scoped instance (priority := low) : TopologicalLattice L where
  continuous_inf := by
    apply LipschitzWith.continuous (K := 1 + 1)
    apply LipschitzWith.uncurry
    · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
        simpa [DistRank.eq] using d1_inf_right_le x y z
    · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
        simpa [DistRank.eq] using d1_inf_left_le z x y
  continuous_sup := by
    apply LipschitzWith.continuous (K := 1 + 1)
    apply LipschitzWith.uncurry
    · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
        simpa [DistRank.eq] using d1_sup_right_le x y z
    · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
        simpa [DistRank.eq] using d1_sup_left_le z x y

end

variable {L : Type*} [ValLat L] [MetricSpace L] [DistRank L]

scoped instance (priority := low) : SortMetric L := rankSortMetric L DistRank.eq
scoped instance (priority := low) : OrderClosedTopology L := SortMetric.closed
scoped instance (priority := low) : Strict L := ⟨fun {x y} h ↦ by
  rw [← sub_pos, ← d1_of_le h.le, ← DistRank.eq]
  exact dist_pos.mpr h.ne⟩

end DistRank

namespace Deg

variable {L : Type*}

section
variable [Lattice L]

/-- Supermodular and feasible. -/
structure Sortable (D : Deg L ℝ) : Prop extends D.Feasible where
  sup {x y} : D.Reg x → D.Reg y → D.Reg (x ⊔ y)
  inf {x y} : D.Reg x → D.Reg y → D.Reg (x ⊓ y)
  supermod {x y} : D.Reg x → D.Reg y →
    D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y)

variable [TopologicalSpace L]

/-- Variant of `Good`: no condition at the bottom. -/
structure ClosedLaw (D : Deg L ℝ) : Prop extends D.Sortable where
  usc : D.Usc

/-- Variant requiring upper semicontinuity only on the regular locus itself. -/
structure RelativeLaw (D : Deg L ℝ) : Prop extends D.Sortable where
  usc : UpperSemicontinuousOn D.deg {x | D.Reg x}

variable {D : Deg L ℝ}

lemma Good.sortable [OrderBot L] (h : D.Good) : D.Sortable where
  toFeasible := h.feasible
  sup := h.sup
  inf := h.inf
  supermod := h.supermod

lemma Good.closedLaw [OrderBot L] (h : D.Good) : D.ClosedLaw :=
  ⟨h.sortable, h.usc⟩

lemma ClosedLaw.relativeLaw (h : D.ClosedLaw) : D.RelativeLaw where
  toSortable := h.toSortable
  usc _ _ _ hc := eventually_nhdsWithin_iff.mpr (h.usc.eventually fun _ ↦ hc)

lemma Good.relativeLaw [OrderBot L] (h : D.Good) : D.RelativeLaw :=
  h.closedLaw.relativeLaw

end

variable {D E : Deg L ℝ}

section Algebra
variable [Lattice L] {a b : L}

lemma Sortable.restrict (h : D.Sortable) {r : L → Prop}
    (ne : ∃ x, D.Reg x ∧ r x)
    (sup : ∀ x y, r x → r y → r (x ⊔ y))
    (inf : ∀ x y, r x → r y → r (x ⊓ y)) :
    (D.restrict r).Sortable where
  nonempty := ne
  bdd := h.bdd.imp fun _ hc _ hx ↦ hc hx.1
  host := h.host.imp fun _ hu _ hx ↦ hu hx.1
  sup hx hy := ⟨h.sup hx.1 hy.1, sup _ _ hx.2 hy.2⟩
  inf hx hy := ⟨h.inf hx.1 hy.1, inf _ _ hx.2 hy.2⟩
  supermod hx hy := h.supermod hx.1 hy.1

lemma Sortable.restrict_le (h : D.Sortable) (ne : ∃ x, D.Reg x ∧ x ≤ b) :
    (D.restrict (· ≤ b)).Sortable :=
  h.restrict ne (fun _ _ ↦ sup_le) (fun _ _ hx _ ↦ inf_le_left.trans hx)

lemma Sortable.restrict_ge (h : D.Sortable) (ne : ∃ x, D.Reg x ∧ a ≤ x) :
    (D.restrict (a ≤ ·)).Sortable :=
  h.restrict ne (fun _ _ hx _ ↦ hx.trans le_sup_left) (fun _ _ ↦ le_inf)

lemma Sortable.restrict_Icc (h : D.Sortable) (ne : ∃ x, D.Reg x ∧ x ∈ Icc a b) :
    (D.restrict (· ∈ Icc a b)).Sortable :=
  h.restrict ne (fun _ _ hx hy ↦ ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩)
    (fun _ _ hx hy ↦ ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩)

lemma Sortable.plus (h : D.Sortable) (f : L → ℝ)
    (supermod : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y))
    (bdd : ∃ c, ∀ x, D.Reg x → f x ≤ c) :
    (D.plus f).Sortable where
  nonempty := h.nonempty
  bdd := by
    obtain ⟨u,hu⟩ := h.bdd
    obtain ⟨c,hc⟩ := bdd
    exact ⟨u+c, fun _ hx ↦ add_le_add (hu hx) (hc _ hx)⟩
  host := h.host
  sup := h.sup
  inf := h.inf
  supermod {x y} hx hy := by
    simp only [deg_plus]
    linear_combination h.supermod hx hy + supermod x y

lemma Sortable.smul (h : D.Sortable) {c : ℝ} (hc : 0 ≤ c) :
    (c • D).Sortable where
  nonempty := h.nonempty
  bdd := by
    obtain ⟨u,hu⟩ := h.bdd
    exact ⟨c*u, fun _ hx ↦ mul_le_mul_of_nonneg_left (hu hx) hc⟩
  host := h.host
  sup := h.sup
  inf := h.inf
  supermod hx hy := by
    simp only [deg_smul, smul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.supermod hx hy) hc

variable [TopologicalSpace L]

lemma ClosedLaw.restrict (h : D.ClosedLaw) {r : L → Prop}
    (ne : ∃ x, D.Reg x ∧ r x)
    (sup : ∀ x y, r x → r y → r (x ⊔ y))
    (inf : ∀ x y, r x → r y → r (x ⊓ y))
    (hc : IsClosed {x | r x}) :
    (D.restrict r).ClosedLaw :=
  ⟨h.toSortable.restrict ne sup inf, h.usc.restrict hc⟩

lemma ClosedLaw.restrict_le [OrderClosedTopology L] (h : D.ClosedLaw)
    (ne : ∃ x, D.Reg x ∧ x ≤ b) :
    (D.restrict (· ≤ b)).ClosedLaw :=
  ⟨h.toSortable.restrict_le ne, h.usc.restrict isClosed_Iic⟩

lemma ClosedLaw.restrict_ge [OrderClosedTopology L] (h : D.ClosedLaw)
    (ne : ∃ x, D.Reg x ∧ a ≤ x) :
    (D.restrict (a ≤ ·)).ClosedLaw :=
  ⟨h.toSortable.restrict_ge ne, h.usc.restrict isClosed_Ici⟩

lemma ClosedLaw.restrict_Icc [OrderClosedTopology L] (h : D.ClosedLaw)
    (ne : ∃ x, D.Reg x ∧ x ∈ Icc a b) :
    (D.restrict (· ∈ Icc a b)).ClosedLaw :=
  ⟨h.toSortable.restrict_Icc ne, h.usc.restrict isClosed_Icc⟩

lemma ClosedLaw.plus (h : D.ClosedLaw) (f : L → ℝ)
    (supermod : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y))
    (cont : Continuous f)
    (bdd : ∃ c, ∀ x, D.Reg x → f x ≤ c) :
    (D.plus f).ClosedLaw :=
  ⟨h.toSortable.plus f supermod bdd, h.usc.plus cont⟩

lemma ClosedLaw.smul (h : D.ClosedLaw) {c : ℝ} (hc : 0 < c) :
    (c • D).ClosedLaw := ⟨h.toSortable.smul hc.le, h.usc.smul hc⟩

lemma RelativeLaw.restrict (h : D.RelativeLaw) {r : L → Prop}
    (ne : ∃ x, D.Reg x ∧ r x)
    (sup : ∀ x y, r x → r y → r (x ⊔ y))
    (inf : ∀ x y, r x → r y → r (x ⊓ y)) :
    (D.restrict r).RelativeLaw :=
  ⟨h.toSortable.restrict ne sup inf, h.usc.mono fun _ hx ↦ hx.1⟩

lemma RelativeLaw.restrict_le (h : D.RelativeLaw)
    (ne : ∃ x, D.Reg x ∧ x ≤ b) :
    (D.restrict (· ≤ b)).RelativeLaw :=
  ⟨h.toSortable.restrict_le ne, h.usc.mono fun _ hx ↦ hx.1⟩

lemma RelativeLaw.restrict_ge (h : D.RelativeLaw)
    (ne : ∃ x, D.Reg x ∧ a ≤ x) :
    (D.restrict (a ≤ ·)).RelativeLaw :=
  ⟨h.toSortable.restrict_ge ne, h.usc.mono fun _ hx ↦ hx.1⟩

lemma RelativeLaw.restrict_Icc (h : D.RelativeLaw)
    (ne : ∃ x, D.Reg x ∧ x ∈ Icc a b) :
    (D.restrict (· ∈ Icc a b)).RelativeLaw :=
  ⟨h.toSortable.restrict_Icc ne, h.usc.mono fun _ hx ↦ hx.1⟩

lemma RelativeLaw.plus (h : D.RelativeLaw) (f : L → ℝ)
    (supermod : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y))
    (cont : Continuous f)
    (bdd : ∃ c, ∀ x, D.Reg x → f x ≤ c) :
    (D.plus f).RelativeLaw :=
  ⟨h.toSortable.plus f supermod bdd, h.usc.add cont.continuousOn.upperSemicontinuousOn⟩

lemma RelativeLaw.smul (h : D.RelativeLaw) {c : ℝ} (hc : 0 ≤ c) :
    (c • D).RelativeLaw := by
  refine ⟨h.toSortable.smul hc, fun x hx v hv ↦ ?_⟩
  change c * D.deg x < v at hv
  rcases hc.eq_or_lt with he | hp
  · subst c
    exact Eventually.of_forall fun _ ↦ by simpa using hv
  exact (h.usc x hx _ ((lt_div_iff₀' hp).mpr hv)).mono fun _ hy ↦ (lt_div_iff₀' hp).mp hy

end Algebra

variable [ValLat L] [OrderBot L] [LenZero L]

lemma Sortable.shift (h : D.Sortable) (c : ℝ) :
    (D.shift c).Sortable where
  toFeasible := h.toFeasible.shift c
  sup := h.sup
  inf := h.inf
  supermod {x y} hx hy := by
    simp only [deg_shift]
    linear_combination h.supermod hx hy - c * len_val x y

section
variable [TopologicalSpace L] [ContinuousLen L]

lemma ClosedLaw.shift (h : D.ClosedLaw) (c : ℝ) : (D.shift c).ClosedLaw :=
  ⟨h.toSortable.shift c, h.usc.plus (continuous_const.mul continuous_len)⟩

lemma RelativeLaw.shift (h : D.RelativeLaw) (c : ℝ) : (D.shift c).RelativeLaw :=
  ⟨h.toSortable.shift c, h.usc.add
    (continuous_const.mul continuous_len).continuousOn.upperSemicontinuousOn⟩

end

variable {x y : L} {s t : ℝ}

namespace Feasible
variable (h : D.Feasible)
include h

lemma score_le_of_opt (hx : D.Opt t x) (hy : D.Reg y) :
    D.score t y ≤ D.score t x := hx.2 ▸ h.score_le_H t hy

lemma tangent_at (hx : D.Reg x) (t s : ℝ) :
    D.score t x + (t-s) * len x ≤ D.H s := by
  simpa [score, sub_mul] using h.score_le_H s hx

lemma tangent_of_opt (hx : D.Opt t x) (s : ℝ) :
    D.H t + (t-s) * len x ≤ D.H s := hx.2 ▸ h.tangent_at hx.1 t s

end Feasible

namespace Sortable
variable (h : D.Sortable)
include h

omit [OrderBot L] [LenZero L] in
lemma sort (hx : D.Reg x) (hy : D.Reg y) (s t : ℝ) :
    D.score s x + D.score t y + (t-s) * gap y x ≤
      D.score s (x ⊔ y) + D.score t (x ⊓ y) := by
  rw [gap, inf_comm y x]
  unfold score
  linear_combination h.supermod hx hy + s * len_val x y

omit [OrderBot L] [LenZero L] in
lemma score_supermod (hx : D.Reg x) (hy : D.Reg y) (t : ℝ) :
    D.score t x + D.score t y ≤ D.score t (x ⊔ y) + D.score t (x ⊓ y) := by
  simpa using h.sort hx hy t t

lemma gap_le (hx : D.Reg x) (hy : D.Reg y) (s t : ℝ) :
    (t-s) * gap y x ≤ D.H s - D.score s x + (D.H t - D.score t y) := by
  linear_combination h.sort hx hy s t + h.score_le_H s (h.sup hx hy) + h.score_le_H t (h.inf hx hy)

lemma d1_le (hx : D.Reg x) (hy : D.Reg y) (t a : ℝ) :
    a * d1 x y ≤ D.H (t+a) + D.H (t-a) - (D.score t x + D.score t y) := by
  rw [d1_eq_sub]
  linear_combination h.score_supermod hx hy t + h.tangent_at (h.sup hx hy) t (t-a)
    + h.tangent_at (h.inf hx hy) t (t+a)

lemma opt_sup_inf (hx : D.Opt t x) (hy : D.Opt t y) :
    D.Opt t (x ⊔ y) ∧ D.Opt t (x ⊓ y) := by
  have hs := h.sup hx.1 hy.1
  have hi := h.inf hx.1 hy.1
  have s := h.score_le_H t hs
  have i := h.score_le_H t hi
  have k := h.score_supermod hx.1 hy.1 t
  rw [hx.2, hy.2] at k
  refine ⟨⟨hs, s.antisymm ?_⟩, ⟨hi, i.antisymm ?_⟩⟩
  · linear_combination k + i
  · linear_combination k + s

lemma opt_sup (hx : D.Opt t x) (hy : D.Opt t y) : D.Opt t (x ⊔ y) :=
  (h.opt_sup_inf hx hy).1

lemma opt_inf (hx : D.Opt t x) (hy : D.Opt t y) : D.Opt t (x ⊓ y) :=
  (h.opt_sup_inf hx hy).2

lemma opt_le [Strict L] (hx : D.Opt s x) (hy : D.Opt t y) (hst : s < t) : y ≤ x := by
  have g := h.gap_le hx.1 hy.1 s t
  rw [hx.2, hy.2, sub_self, sub_self, zero_add] at g
  exact gap_eq_zero.mp ((nonpos_of_mul_nonpos_right g (sub_pos.mpr hst)).antisymm (gap_nonneg ..))

end Sortable

namespace ClosedLaw
variable [TopologicalSpace L] [ContinuousLen L] (h : D.ClosedLaw)
include h

lemma isClosed_opt : IsClosed {p : ℝ × L | D.Opt p.1 p.2} := by
  have c : Continuous (fun p : ℝ × L ↦ (p.2, D.H p.1 + p.1 * len p.2)) :=
    continuous_snd.prodMk ((h.continuous_H.comp continuous_fst).add
      (continuous_fst.mul continuous_snd.len))
  convert h.usc.preimage c using 1
  ext p
  change _ ∧ _ ↔ _ ∧ _
  exact and_congr_right fun hx ↦ (h.score_le_H p.1 hx).ge_iff_eq.symm.trans le_sub_iff_add_le

variable {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → L} {z v : ι → ℝ} {c : ℝ}

omit [OrderBot L] [LenZero L] in
lemma usc_score (tp : Tendsto p l (𝓝 x)) (tz : Tendsto z l (𝓝 t))
    (tv : Tendsto v l (𝓝 c))
    (hp : ∀ᶠ i in l, D.Reg (p i) ∧ v i ≤ D.score (z i) (p i)) :
    D.Reg x ∧ c ≤ D.score t x := by
  simp only [score, le_sub_iff_add_le] at hp ⊢
  exact h.usc.mem_of_tendsto (tp.prodMk_nhds (tv.add (tz.mul tp.len))) hp

lemma opt_limit (tp : Tendsto p l (𝓝 x)) (tz : Tendsto z l (𝓝 t))
    (reg : ∀ᶠ i in l, D.Reg (p i))
    (top : Tendsto (fun i ↦ D.score (z i) (p i)) l (𝓝 (D.H t))) :
    D.Opt t x :=
  let ⟨a,b⟩ := h.usc_score tp tz top (reg.mono fun _ r ↦ ⟨r, le_rfl⟩)
  ⟨a, (h.score_le_H t a).antisymm b⟩

end ClosedLaw
end Deg

/-- Completeness on bounded-above intervals. -/
class IicComplete (L : Type*) [Preorder L] [UniformSpace L] : Prop where
  complete (u : L) : IsComplete (Iic u)

instance {L : Type*} [RankLat L] : IicComplete L :=
  ⟨fun _ ↦ isClosed_Iic.isComplete⟩

instance {C : Sheet} [C.Length] [C.Complete] : IicComplete C.Cut :=
  ⟨Sheet.Cut.isComplete_Iic⟩

namespace IicComplete
variable {L ι : Type*}

lemma cauchy_tendsto [Preorder L] [UniformSpace L] [IicComplete L]
    {l : Filter ι} {f : ι → L} (h : Cauchy (map f l)) {u : L} (hb : ∀ᶠ i in l, f i ≤ u) :
    ∃ x, Tendsto f l (𝓝 x) :=
  let ⟨x, _, t⟩ := complete u _ h (le_principal_iff.mpr (mem_map.mpr hb))
  ⟨x, t⟩

variable [Lattice L] [MetricSpace L] [IicComplete L] [SortMetric L]
variable [Preorder ι] {f : ι → L}

lemma monotone [NeBot (atTop : Filter ι)]
    (h : Monotone f) (hb : BddAbove (range f)) :
    ∃ x, Tendsto f atTop (𝓝 x) :=
  let ⟨u, hu⟩ := hb
  cauchy_tendsto (SortMetric.cauchy h ⟨u, hu⟩)
    (Eventually.of_forall fun _ ↦ hu (mem_range_self _))

lemma antitone [OrderBot L] [NeBot (atTop : Filter ι)] (h : Antitone f) :
    ∃ x, Tendsto f atTop (𝓝 x) := by
  obtain ⟨i⟩ := nonempty_of_neBot (atTop : Filter ι)
  have hc : CauchySeq f := SortMetric.cauchy (L := Lᵒᵈ) h (OrderTop.bddAbove _)
  exact cauchy_tendsto hc ((eventually_ge_atTop i).mono fun _ hij ↦ h hij)

end IicComplete
end OAI.NumberTheory.BSD.RADCOM

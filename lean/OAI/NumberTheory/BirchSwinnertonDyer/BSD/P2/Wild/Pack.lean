module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Geometry


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild

open Set Real

/-- Cost estimate for intervals away from time zero. `ν l u` is the cost
of `[l,u]` with the relevant colors. -/
structure Rate (ν : ℝ → ℝ → ℝ) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  bound (τ : ℝ) : 0 < τ → ∃ C : ℝ,
    (∀ l u, τ ≤ l → l ≤ u → ν l u ≤ ρ * (u - l) + C) ∧
    (∀ l u, l ≤ u → u ≤ -τ → ν l u ≤ C)

/-- A bounded regular profile supported in one strip. -/
structure Slot (F : Level) where
  p : Profile
  h : ℝ
  reg : p.Regular F
  bound (y : F.Time) : p.down F y ≤ h
  X : Strip F
  support {y : F.Time} : p.down F y ≠ 0 → y ∈ X.set

variable {F : Level}

namespace Slot
variable (s : Slot F)

lemma bound' (y) : s.p y ≤ s.h := by
  rw [← s.reg.atLevel.down_resTime]
  apply s.bound

lemma nonneg : 0 ≤ s.p := s.reg.nonneg
lemma h_nonneg : 0 ≤ s.h := le_trans (s.nonneg 1) (s.bound' 1)

lemma support' {y} (hy : s.p y ≠ 0) : F.resTime y ∈ s.X.set :=
  s.support ((s.reg.atLevel.down_resTime y).trans_ne hy)

/-- Relative obstruction coefficient. -/
def coeff (t : Slot F) : ℝ := (s.h + t.h) * exp s.X.len

lemma coeff_nonneg (t) : 0 ≤ s.coeff t :=
  mul_nonneg (add_nonneg s.h_nonneg t.h_nonneg) (exp_pos _).le

end Slot

structure Pack (F : Level) where
  n : ℕ
  slot : Fin n → Slot F
  disjoint {i j} : i ≠ j → Disjoint (slot i).X.set (slot j).X.set

namespace Pack
variable (P : Pack F)

def p : Profile := ∑ i, (P.slot i).p

lemma reg : P.p.Regular F := .sum fun i _ => (P.slot i).reg
lemma nonneg : 0 ≤ P.p := P.reg.nonneg

lemma slot_le (i) : (P.slot i).p ≤ P.p :=
  Finset.single_le_sum (fun j _ => (P.slot j).nonneg) (Finset.mem_univ i)

def erase (i : Fin P.n) : Profile := ∑ j ∈ Finset.univ.erase i, (P.slot j).p

lemma reg_erase (i) : (P.erase i).Regular F := .sum fun j _ => (P.slot j).reg

lemma add_erase (i) : (P.slot i).p + P.erase i = P.p :=
  Finset.add_sum_erase _ (fun j => (P.slot j).p) (Finset.mem_univ i)


lemma mu_p : P.p.mu = ∑ i, (P.slot i).p.mu := Profile.mu_sum ..

lemma support {y} (h : P.p.down F y ≠ 0) : ∃ i, y ∈ (P.slot i).X.set := by
  rw [p, Profile.down_sum] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,(P.slot i).support hi⟩

lemma support_erase (i) {y} (h : (P.erase i).down F y ≠ 0) :
    ∃ j ≠ i, y ∈ (P.slot j).X.set := by
  rw [erase, Profile.down_sum] at h
  obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨j,(Finset.mem_erase.mp hj).1,(P.slot j).support hj'⟩

lemma erase_down {i y} (hy : y ∈ (P.slot i).X.set) : (P.erase i).down F y = 0 := by
  by_contra h
  obtain ⟨j,hj,h'⟩ := P.support_erase i h
  exact Set.disjoint_left.mp (P.disjoint hj) h' hy

lemma p_down {i y} (hy : y ∈ (P.slot i).X.set) : P.p.down F y = (P.slot i).p.down F y := by
  rw [← P.add_erase i, Profile.down_add, P.erase_down hy, add_zero]

end Pack


lemma Pack.slot_inf_of_ne (P : Pack F) {i j} (h : i ≠ j) :
    (P.slot i).p ⊓ (P.slot j).p = 0 := by
  apply le_antisymm _ (le_inf (P.slot i).nonneg (P.slot j).nonneg)
  intro y
  by_contra! hy
  obtain ⟨hi,hj⟩ := lt_min_iff.mp hy
  exact Set.disjoint_left.mp (P.disjoint h) ((P.slot i).support' hi.ne') ((P.slot j).support' hj.ne')

lemma Pack.slot_inf_erase (P : Pack F) (i) : (P.slot i).p ⊓ P.erase i = 0 := by
  apply le_antisymm _ (le_inf (P.slot i).nonneg (P.reg_erase i).nonneg)
  intro y
  by_contra! hy
  obtain ⟨hi,he⟩ := lt_min_iff.mp hy
  rw [← (P.reg_erase i).atLevel.down_resTime,
    P.erase_down ((P.slot i).support' hi.ne')] at he
  exact lt_irrefl _ he


open scoped Pointwise

def dyes (B : Set F.G) (l u : ℝ) : Set F.Time :=
  {x | x.t ∈ Set.Icc l u ∧ x.g ∈ B}

def hue (F : Level) : Set F.Time := dyes ({1}ᶜ) (-1) 1

lemma dyes_compact (B : Set F.G) (l u : ℝ) : IsCompact (dyes B l u) :=
  (TimeType.isCompact_preimage_t isCompact_Icc).inter_right
    ((Set.toFinite B).isClosed.preimage TimeType.continuous_g)

open MeasureTheory
open scoped ENNReal

namespace Pack

variable (P : Pack F)

def offset (i j : Fin P.n) : Set F.Time :=
  ((P.slot i).X⁻¹ * (P.slot j).X).set

open scoped Classical in
def line (i j : Fin P.n) : F.Time → ℝ :=
  if i = j then 0 else (P.offset i j).indicator (fun _ => (P.slot i).coeff (P.slot j))

/-- Isolation bill relative to exp(left endpoint). -/
def bill (i : Fin P.n) (x : F.Time) : ℝ :=
  Finset.univ.sup' (⟨i,Finset.mem_univ _⟩) (fun j => P.line i j x)

def tracks (i : Fin P.n) : Set F.Time :=
  ⋃ j, ⋃ (_ : i ≠ j), P.offset i j

/-- A bound for all measures with the interval budget indicated, with
coefficients for a local cost (hue) and the interval multiplier. -/
def Tax (ν : ℝ → ℝ → ℝ) (B : Set F.G) (α β : ℝ) : Prop :=
  ∀ i (μ : Measure F.Time) (c : ℝ),
    (∀ K, IsCompact K → 1 ∉ K → μ K ≠ ∞) → 0 ≤ c →
    (∀ l u, l ≤ u → 0 ∉ Icc l u → μ.real (dyes (B⁻¹ * B) l u) ≤ ν l u * c) →
    ∫ x, P.bill i x ∂μ ≤ α * μ.real (hue F) + β * c

/-- Uniform bound on orbit contribution. -/
def OrbitTax (w : FPlace F) (p : ℝ) : Prop :=
  ∀ x : F.Time, ∑' y : Guard.orbit w x, ENNReal.ofReal
    (Guard.period w / Guard.index w * P.p.down F y) ≤ ENNReal.ofReal p

/-- Harmonic slot conditions, at colors `B`, total target mass `b * #B / degree`,
after time `A`, with mesh and error budget `ε`. -/
structure Harmonic (P : Pack F) (ν : ℝ → ℝ → ℝ) (ρ : ℝ) (B : Set F.G) (b A ε : ℝ) : Prop where
  color (i) : (P.slot i).X.g ∈ B
  after (i) : A ≤ (P.slot i).X.a
  len (i) : (P.slot i).X.len ≤ ε
  height (i) : (P.slot i).h ≤ ε
  pos (i) : 0 < (P.slot i).p.mu
  lower : b * B.ncard / F.degree - ε ≤ P.p.mu
  upper : P.p.mu ≤ b * B.ncard / F.degree
  tax : P.Tax ν B ε (ρ * b + ε)

namespace Harmonic
variable {P : Pack F} {ν : ℝ → ℝ → ℝ} {ρ : ℝ} {B : Set F.G} {b A ε : ℝ}
  (h : P.Harmonic ν ρ B b A ε)
include h

lemma support {y} (hy : P.p.down F y ≠ 0) : A ≤ y.t ∧ y.g ∈ B := by
  obtain ⟨i,hi⟩ := P.support hy
  exact ⟨(h.after i).trans hi.1.1, by rw [hi.2]; exact h.color i⟩

lemma ε_nonneg : 0 ≤ ε := by linarith [h.lower, h.upper]

lemma bound (y) : P.p.down F y ≤ ε := by
  by_cases hy : P.p.down F y = 0
  · exact hy.le.trans h.ε_nonneg
  obtain ⟨i,hi⟩ := P.support hy
  rw [P.p_down hi]
  exact ((P.slot i).bound y).trans (h.height i)

end Harmonic


lemma offset_compact (i j) : IsCompact (P.offset i j) := Strip.compact _

lemma tracks_compact (i) : IsCompact (P.tracks i) :=
  isCompact_iUnion (fun j => isCompact_iUnion (fun _ => P.offset_compact i j))

lemma tracks_avoid (i) : (1 : F.Time) ∉ P.tracks i := by
  intro h
  obtain ⟨j,h⟩ := mem_iUnion.mp h
  obtain ⟨hne,h⟩ := mem_iUnion.mp h
  exact (Strip.one_notMem_inv_mul ..).mpr (P.disjoint hne) h

lemma line_le_bill (i j x) : P.line i j x ≤ P.bill i x :=
  Finset.le_sup' (f := fun j => P.line i j x) (Finset.mem_univ j)

lemma bill_nonneg (i x) : 0 ≤ P.bill i x := by simpa [line] using P.line_le_bill i i x

lemma bill_cases (i x) : P.bill i x = 0 ∨
    ∃ j, i ≠ j ∧ x ∈ P.offset i j ∧ P.bill i x = (P.slot i).coeff (P.slot j) := by
  obtain ⟨j,_,e⟩ := Finset.exists_mem_eq_sup' ⟨i,Finset.mem_univ _⟩ (fun j => P.line i j x)
  change P.bill i x = P.line i j x at e
  by_cases hl : i = j
  · left; simpa [line,hl] using e
  by_cases hx : x ∈ P.offset i j
  · right; exact ⟨j,hl,hx,by simpa [line,hl,hx] using e⟩
  · left; simpa [line,hl,hx] using e

lemma bill_support (i) : Function.support (P.bill i) ⊆ P.tracks i := by
  intro x hx
  obtain ⟨j,hj,hm,_⟩ := (P.bill_cases i x).resolve_left hx
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hm⟩⟩

lemma line_usc (i j) : UpperSemicontinuous (P.line i j) := by
  unfold line; split
  · exact continuous_const.upperSemicontinuous
  · exact (P.offset_compact i j).isClosed.upperSemicontinuous_indicator (Slot.coeff_nonneg _ _)

open Filter Topology

lemma bill_usc (i) : UpperSemicontinuous (P.bill i) := by
  intro x a ha
  have h : ∀ᶠ y in 𝓝 x, ∀ j, P.line i j y < a :=
    eventually_all.mpr fun j => P.line_usc i j x _ ((P.line_le_bill i j x).trans_lt ha)
  filter_upwards [h] with y hy
  exact (Finset.sup'_lt_iff _).mpr fun j _ => hy j

lemma bill_bound (i) : ∃ C, ∀ x, P.bill i x ≤ C := by
  let c j := (P.slot i).coeff (P.slot j)
  let C := Finset.univ.sup' (⟨i,Finset.mem_univ _⟩) c
  have h (j) : c j ≤ C := Finset.le_sup' c (Finset.mem_univ j)
  refine ⟨C,fun x => ?_⟩
  rcases P.bill_cases i x with he | ⟨j,_,_,he⟩
  · exact he.trans_le ((Slot.coeff_nonneg _ _).trans (h i))
  · exact he.trans_le (h j)


lemma bill_integrable (i) (μ : Measure F.Time)
    (hμ : ∀ K, IsCompact K → 1 ∉ K → μ K ≠ ∞) :
    Integrable (P.bill i) μ := by
  obtain ⟨C,hC⟩ := P.bill_bound i
  have hi : Integrable ((P.tracks i).indicator (fun _ => C)) μ :=
    (integrable_indicator_iff (P.tracks_compact i).measurableSet).mpr
      (integrableOn_const (hμ _ (P.tracks_compact i) (P.tracks_avoid i)))
  refine hi.mono' (P.bill_usc i).measurable.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (P.bill_nonneg i x)]
  by_cases hx : x ∈ P.tracks i
  · simpa [hx] using hC x
  · have he : P.bill i x = 0 := by
      by_contra h
      exact hx (P.bill_support i h)
    simp [hx,he]

end Pack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild

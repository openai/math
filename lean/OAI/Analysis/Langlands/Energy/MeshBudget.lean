module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Mesh energy budgets

Given a mesh (a labeling of points of a time group), this is an energy estimate on
profiles supported in a short band, trimmed and partitioned by location at will
according to

* position of time relative to some finite list of cuts;
* label.

Allow high slots (thickness decaying exponentially in time) or low (constant).
For a finite family with disjoint supports we estimate the sum of costs.
Also a modulus for how much energy can **decrease** upon arbitrary edits of
small mass.
-/

@[expose] public section

open OAI.NumberTheory.Langlands

namespace OAI.Analysis.Langlands.Energy

open _root_.MeasureTheory
open scoped ENNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
variable {α : Type*}

/-- Profile of amplitude ≤ `a`, supported in a band. -/
def InBand (x ℓ a : ℝ) (f : Profile G) : Prop :=
  (∀ z, f z ≤ a) ∧ (∀ z, f z ≠ 0 → z.1.toAdd ∈ Set.Icc x (x + ℓ))

/-- A profile carried by this mesh in a band. -/
structure Piece (label : TimeGroup G → α) (t : Finset ℝ) (x ℓ a : ℝ) (f : Profile G) :
    Prop where
  band : InBand x ℓ a f
  /-- Within an open piece of the band the thickness is constant or exponential. -/
  step (z w : TimeGroup G) (he : label z = label w)
    (h₁ : x < z.1.toAdd) (hle : z.1.toAdd ≤ w.1.toAdd) (h₂ : w.1.toAdd < x + ℓ)
    (hcut : ∀ s ∈ t, s ∉ Set.Icc z.1.toAdd w.1.toAdd) :
    f z = f w ∨ f z * Real.exp z.1.toAdd = f w * Real.exp w.1.toAdd

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Mesh budget for `label`, charging `L` for its internal complexity
and allowing bound constant `C`. -/
structure MeshBudget (E : Profile G → ℝ≥0∞) (label : TimeGroup G → α) (L C : ℝ) : Prop where
  L_nonneg : 0 ≤ L
  C_nonneg : 0 ≤ C
  jordan {t x ℓ a f} : Piece label t x ℓ a f → ℓ ≤ 1 → f.Jordan
  finite {t x ℓ a f} : Piece label t x ℓ a f → ℓ ≤ 1 → E f ≠ ⊤
  /-- Sum bound, charging a volume budget `v`. -/
  payVol {ι : Type} [Fintype ι] {t x ℓ a n v} {f : ι → Profile G}
    (ha : 0 ≤ a) (hf : ∀ i, Piece label t x ℓ a (f i))
    (hd : ∀ i j, i ≠ j → ∀ z, f i z ≠ 0 → f j z = 0)
    (hℓ : ℓ ≤ 1) (hn : 1 ≤ n) (ht : t.card ≤ Real.exp n)
    (hv : Real.exp (-n) ≤ v) (hs : ∑ i, (f i).mass ≤ a * v) :
    ∑ i, (E (f i)).toReal ≤ C * (L + n) * Real.exp x * a ^ 2 * v
  /-- Energy decrease upon arbitrary edits of small L¹ mass. -/
  decrease {t x ℓ a n v f g}
    (ha : 0 ≤ a) (hf : Piece label t x ℓ a f)
    (hg : InBand x ℓ a g) (he : E g ≠ ⊤)
    (hℓ : ℓ ≤ 1) (hn : 1 ≤ n) (ht : t.card ≤ Real.exp n)
    (hv : Real.exp (-n) ≤ v) (hm : dist f g ≤ a * v) :
    (E f).toReal ≤ (E g).toReal + C * (L + n) * Real.exp x * a ^ 2 * v

end OAI.Analysis.Langlands.Energy

/-! ## Closed bands -/

namespace OAI.Analysis.Langlands.Energy

open Set _root_.MeasureTheory TimeGroup

variable {G : Type*}

/-- Closed band from `x` to `x+ℓ`. -/
def band (x ℓ : ℝ) : Set (TimeGroup G) :=
  {z | z.1.toAdd ∈ Icc x (x + ℓ)}

lemma band_prod (x ℓ : ℝ) :
    (band x ℓ : Set (TimeGroup G)) =
      (Multiplicative.toAdd ⁻¹' Icc x (x + ℓ)) ×ˢ univ :=
  Set.ext fun _ => (and_iff_left (mem_univ _)).symm

lemma compact_band [TopologicalSpace G] [CompactSpace G] (x ℓ : ℝ) :
    IsCompact (band (G := G) x ℓ) := by
  rw [band_prod]
  exact IsCompact.prod (isCompact_Icc (a := x) (b := x + ℓ)) isCompact_univ

lemma measurableSet_band [MeasurableSpace G] (x ℓ : ℝ) :
    MeasurableSet (band (G := G) x ℓ) := by
  rw [band_prod]
  exact (measurableSet_Icc.preimage preserving_toAdd.measurable).prod MeasurableSet.univ

variable (G) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
         [MeasurableSpace G] [BorelSpace G]

lemma kappa_band (x ℓ : ℝ) : kappa G (band x ℓ) = ENNReal.ofReal ℓ := by
  rw [band_prod, kappa, Measure.prod_prod, measure_univ, mul_one,
    preserving_toAdd.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc, add_sub_cancel_left]

end OAI.Analysis.Langlands.Energy

/-! ## Pay and refinements -/

namespace OAI.Analysis.Langlands.Energy

open Set _root_.MeasureTheory TimeGroup
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
         [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable {α : Type*} {E : Profile G → ℝ≥0∞} {label : TimeGroup G → α} {L C : ℝ}

lemma sum_mass_le {ι : Type*} [Fintype ι] {x ℓ a} {f : ι → Profile G}
    (ha : 0 ≤ a) (hf : ∀ i, InBand x ℓ a (f i))
    (hd : ∀ i j, i ≠ j → ∀ z, f i z ≠ 0 → f j z = 0)
    (hℓ : 0 ≤ ℓ) :
    ∑ i, (f i).mass ≤ a * ℓ := by
  let s := band (G := G) x ℓ
  calc
    _ = ∫ z, ∑ i, f i z ∂kappa G := (integral_finsetSum _ fun i _ => (f i).integrable).symm
    _ ≤ ∫ z, s.indicator (fun _ => a) z ∂kappa G := by
      apply integral_mono (integrable_finsetSum _ fun i _ => (f i).integrable)
      · rw [integrable_indicator_iff (measurableSet_band ..)]
        exact integrableOn_const (compact_band x ℓ).measure_lt_top.ne
      · intro z
        change ∑ i, f i z ≤ s.indicator _ z
        by_cases h : ∃ i, f i z ≠ 0
        · obtain ⟨i, hi⟩ := h
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
            (fun j _ hji => hd i j hji.symm z hi)]
          rw [indicator_of_mem (show z ∈ s from (hf i).2 z hi)]
          exact (hf i).1 z
        · push Not at h
          rw [Finset.sum_eq_zero (fun i _ => h i)]
          exact indicator_nonneg (fun _ _ => ha) _
    _ = _ := by
      rw [integral_indicator (measurableSet_band ..), setIntegral_const,
        measureReal_def, kappa_band, ENNReal.toReal_ofReal hℓ, smul_eq_mul, mul_comm]

/-- Simpler pay estimate, charging the band length. -/
lemma MeshBudget.pay (h : MeshBudget E label L C)
    {ι : Type} [Fintype ι] {t x ℓ a n} {f : ι → Profile G}
    (ha : 0 ≤ a) (hf : ∀ i, Piece label t x ℓ a (f i))
    (hd : ∀ i j, i ≠ j → ∀ z, f i z ≠ 0 → f j z = 0)
    (hℓ : ℓ ≤ 1) (hn : 1 ≤ n) (ht : t.card ≤ Real.exp n)
    (hlo : Real.exp (-n) ≤ ℓ) :
    ∑ i, (E (f i)).toReal ≤ C * (L + n) * Real.exp x * a ^ 2 * ℓ :=
  h.payVol ha hf hd hℓ hn ht hlo
    (sum_mass_le ha (fun i => (hf i).band) hd ((Real.exp_pos _).le.trans hlo))

lemma MeshBudget.pay_one (h : MeshBudget E label L C)
    {t x ℓ a n} {f : Profile G}
    (ha : 0 ≤ a) (hf : Piece label t x ℓ a f)
    (hℓ : ℓ ≤ 1) (hn : 1 ≤ n) (ht : t.card ≤ Real.exp n)
    (hlo : Real.exp (-n) ≤ ℓ) :
    (E f).toReal ≤ C * (L + n) * Real.exp x * a ^ 2 * ℓ := by
  simpa using h.pay (f := fun _ : Unit => f) ha (fun _ => hf)
    (fun _ _ hij => (hij rfl).elim) hℓ hn ht hlo

lemma MeshBudget.mono {L' C'} (h : MeshBudget E label L C)
    (hL : L ≤ L') (hC : C ≤ C') : MeshBudget E label L' C' := by
  have hmono (n x a v : ℝ) (hn : 1 ≤ n) (hv : Real.exp (-n) ≤ v) :
      C * (L + n) * Real.exp x * a ^ 2 * v ≤ C' * (L' + n) * Real.exp x * a ^ 2 * v := by
    have hv' := (Real.exp_pos _).le.trans hv
    have h₁ := h.L_nonneg
    have h₂ := h.C_nonneg
    have h₃ := h₂.trans hC
    gcongr
  exact
    { L_nonneg := h.L_nonneg.trans hL
      C_nonneg := h.C_nonneg.trans hC
      jordan := h.jordan
      finite := h.finite
      payVol := fun ha hf hd hℓ hn ht hv hs =>
        (h.payVol ha hf hd hℓ hn ht hv hs).trans (hmono _ _ _ _ hn hv)
      decrease := fun ha hf hg he hℓ hn ht hv hm =>
        (h.decrease ha hf hg he hℓ hn ht hv hm).trans
          (add_le_add le_rfl (hmono _ _ _ _ hn hv)) }

variable {β : Type*} {label' : TimeGroup G → β}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma Piece.refine {t x ℓ a} {f : Profile G}
    (hf : Piece label' t x ℓ a f) (hr : ∀ z w, label z = label w → label' z = label' w) :
    Piece label t x ℓ a f :=
  ⟨hf.band, fun z w he => hf.step z w (hr z w he)⟩

lemma MeshBudget.coarsen (h : MeshBudget E label L C)
    (hr : ∀ z w, label z = label w → label' z = label' w) : MeshBudget E label' L C where
  L_nonneg := h.L_nonneg
  C_nonneg := h.C_nonneg
  jordan hf := h.jordan (hf.refine hr)
  finite hf := h.finite (hf.refine hr)
  payVol ha hf := h.payVol ha (fun i => (hf i).refine hr)
  decrease ha hf := h.decrease ha (hf.refine hr)

end OAI.Analysis.Langlands.Energy

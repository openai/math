module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassGauge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

-- internal

/-!
# Symbol estimates under sums and integrals

Pass uniform symbol estimates through integrals by combining the two
ingredients `IntJet` (differentiating through the integral)
and `MassDom` (absolute estimate); similarly for sums.
Includes compact-support variants.

`sym_finsetSum_*`: wrappers around the API for hyperfinite sums (here via an absolute sum bound, or just an argument
order convenient for some callers).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

variable {G : Gauge} {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞} {x : ℋ E} {c : ℋ (ι → ℝ)} {m : Mask ι} {r : ℋ ℝ}

section
variable {α : Type*} [MeasurableSpace α] {μ : ℋ (Measure α)} {f : ℋ (E → α → F)}

/-- Estimate for the integral via a majorant for slice estimates; `p` specifies
a full-measure set and we only require estimates on those slices. -/
theorem sym_integral_of_jet_on (hj : ∀ n : ℕ, n ≤ k → Ev (IntJet n μ f x))
    {p : ℋ (α → Prop)} (hp : Ev (∀ᵐ y ∂μ, p y))
    {a : ℋ (α → ℝ)} (ha : G.MassDom μ a r)
    (h : ∀ y : ℋ α, Ev (p y) → G.Sym k (fun x => f x y) x c (a y) m) :
    G.Sym k (fun x => ∫ y, f x y ∂μ) x c r m := /-impl-/ by
  refine ⟨fun n hn => ?_, fun w hw hm => ?_⟩
  · evt [hj n hn] with hj; exact hj.reg
  · let g : ℋ (α → F) := fun y => pds w (fun x => f x y) x
    have hme : Ev (AEStronglyMeasurable g μ) := by
      evt [hj _ hw] with hj; exact (hj.int w le_rfl).1
    have hm' := ha.scale_on (w.map c).prod hme hp (fun y hy =>
      ((h y hy).bound w hw hm).mono (by evt []; simp))
    apply hm'.dom.congr
    evt [hj _ hw] with hj
    exact (hj.pds w le_rfl).symm

theorem sym_integral_of_jet (hj : ∀ n : ℕ, n ≤ k → Ev (IntJet n μ f x))
    {a : ℋ (α → ℝ)} (ha : G.MassDom μ a r)
    (h : ∀ y : ℋ α, G.Sym k (fun x => f x y) x c (a y) m) :
    G.Sym k (fun x => ∫ y, f x y ∂μ) x c r m := /-impl-/
  sym_integral_of_jet_on hj (p := fun _ => True) (by evt []; simp) ha (fun y _ => h y)

end

section
variable [Finite ι] [CompleteSpace F]

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {f : ℋ (E → Y → F)} {μ : ℋ (Measure Y)} {s : ℋ (Set Y)}

theorem sym_integral_compact_measure (hs : Ev (IsCompact s))
    (hμ : Ev (IsFiniteMeasure μ)) (hsupp : Ev (∀ᵐ y ∂μ, y ∈ s))
    (hr : ∀ y : ℋ Y, Ev (y ∈ s) → UCAt k (Function.uncurry f) (x, y))
    (h : ∀ y : ℋ Y, Ev (y ∈ s) → G.Sym k (fun x => f x y) x c r m) :
    G.Sym k (fun x => ∫ y, f x y ∂μ) x c (μ.real Set.univ * r) m := /-impl-/ by
  have ha : G.MassDom μ (fun _ => r) (μ.real Set.univ * r) :=
    MassDom.finite hμ (by evt []; exact aestronglyMeasurable_const) (fun _ => Dom.refl)
  apply sym_integral_of_jet_on _ (p := fun y => y ∈ s) hsupp ha h
  intro n hn
  have hall : Ev (∀ y ∈ s, CAt n (Function.uncurry f) (x, y)) :=
    Ev.forall_imp.mpr fun y hy => hr y hy _ hn
  evt [hs, hμ, hsupp, hall]
  exact intJet_compact_measure hs hsupp hall

variable [∀ [Cur], IsFiniteMeasureOnCompacts μ]

theorem sym_integral_compact (hs : Ev (IsCompact s))
    (hr : ∀ y : ℋ Y, Ev (y ∈ s) → UCAt k (Function.uncurry f) (x, y))
    (h : ∀ y : ℋ Y, Ev (y ∈ s) → G.Sym k (fun x => f x y) x c r m) :
    G.Sym k (fun x => ∫ y in s, f x y ∂μ) x c (μ.real s * r) m := /-impl-/ by
  have hμ : Ev (IsFiniteMeasure (μ.restrict s)) := by
    evt [hs]
    exact isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  have hsupp : Ev (∀ᵐ y ∂μ.restrict s, y ∈ s) := by
    evt [hs]; exact ae_restrict_mem hs.measurableSet
  simpa using sym_integral_compact_measure hs hμ hsupp hr h

theorem sym_integral_compact_support (hs : Ev (IsCompact s))
    (hc : Ev (∀ᶠ z in 𝓝 x, Function.support (f z) ⊆ s))
    (hr : ∀ y : ℋ Y, Ev (y ∈ s) → UCAt k (Function.uncurry f) (x, y))
    (h : ∀ y : ℋ Y, Ev (y ∈ s) → G.Sym k (fun x => f x y) x c r m) :
    G.Sym k (fun x => ∫ y, f x y ∂μ) x c (μ.real s * r) m := /-impl-/ by
  apply (sym_integral_compact hs hr h (μ := μ)).congr
  evt [hc]
  exact hc.mono fun z hz => (setIntegral_eq_integral_of_forall_compl_eq_zero
    fun _ hy => Function.notMem_support.mp (Set.notMem_subset hz hy)).symm

end

theorem sym_intervalIntegral {a b : ℋ ℝ} {f : ℋ (E → ℝ → F)}
    (hr : ∀ y : ℋ ℝ, Ev (y ∈ Set.uIcc a b) → UCAt k (Function.uncurry f) (x, y))
    (h : ∀ y : ℋ ℝ, Ev (y ∈ Set.uIcc a b) → G.Sym k (fun x => f x y) x c r m) :
    G.Sym k (fun x => ∫ y in a..b, f x y) x c ((b-a)*r) m := /-impl-/ by
  have hs : Ev (IsCompact (Set.uIcc a b)) := by evt []; exact isCompact_uIcc
  have H : G.Sym k (fun x => ∫ y in Set.uIcc a b, f x y) x c ((b-a)*r) m := by
    apply (sym_integral_compact hs hr h (μ := volume)).mono
    exact Dom.mul_right (Dom.of_le (by evt []; simp [measureReal_def])) _
  have : Ev (a ≤ b) ∨ Ev (b ≤ a) := by rw [← Ev.or_iff]; evt []; exact le_total _ _
  rcases this with e | e
  · apply H.congr
    evt [e]
    exact .of_forall fun _ => by
      simp only [intervalIntegral.integral_of_le e, Set.uIcc_of_le e, integral_Icc_eq_integral_Ioc]
  · apply H.neg.congr
    evt [e]
    exact .of_forall fun _ => by
      simp only [intervalIntegral.integral_of_ge e, Set.uIcc_of_ge e, integral_Icc_eq_integral_Ioc]

end

section
variable {α : Type*} {f : ℋ (E → α → F)}

theorem sym_tsum_of_jet (hj : ∀ n : ℕ, n ≤ k → Ev (SumJet n f x))
    {a : ℋ (α → ℝ)} (ha : G.SumDom a r)
    (h : ∀ i : ℋ α, G.Sym k (fun x => f x i) x c (a i) m) :
    G.Sym k (fun x => ∑' i, f x i) x c r m := /-impl-/ by
  refine ⟨fun n hn => ?_, fun w hw hm => ?_⟩
  · evt [hj n hn] with hj; exact hj.reg
  · have hm' := ha.scale (g := fun i => pds w (fun x => f x i) x)
      (w.map c).prod (fun i => ((h i).bound w hw hm).mono (by evt []; simp))
    apply hm'.dom.congr
    evt [hj _ hw] with hj
    exact (hj.pds w le_rfl).symm

end

variable {α : Type} {f : ℋ (E → α → F)}

theorem sym_finsetSum_of_sumDom (t : ℋ (Finset α))
    {a : ℋ (α → ℝ)} (ha : G.SumDom a r)
    (h : ∀ i : ℋ α, Ev (i ∈ t) → G.Sym k (fun x => f x i) x c (a i) m) :
    G.Sym k (fun x => ∑ i ∈ t, f x i) x c r m := /-impl-/
  (Sym.hsum (f := fun i x => f x i) h).mono (ha.norm.sum _)

theorem sym_finsetSum_card (t : ℋ (Finset α))
    (h : ∀ i : ℋ α, Ev (i ∈ t) → G.Sym k (fun x => f x i) x c r m) :
    G.Sym k (fun x => ∑ i ∈ t, f x i) x c ((t.card : ℝ)*r) m := /-impl-/
  Sym.hsum_card (f := fun i x => f x i) h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Focus
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

/-! Convergence in the focusing regime. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}
variable {ι κ : Type*} {k : KernelSource R G} {l : Filter ι} {v : ι → ℝ} {F : ι → Profile G}
variable {w : ℝ} {z : TimeGroup G}

/-- Focusing profiles in a filter (possibly varying width). -/
def Aims (k : KernelSource R G) (l : Filter ι) (v : ι → ℝ) (z : TimeGroup G)
    (F : ι → Profile G) : Prop :=
  ∀ U ∈ 𝓝 z, ∀ c > 0, ∀ᶠ i in l, k.Focus (v i) U c (F i)

lemma aims_const :
    k.Aims l (fun _ => w) z F ↔ Tendsto F l (k.focusing w z) := by
  constructor
  · intro h S hS
    obtain ⟨U,hU,c,hc,hS⟩ := eventually_focusing.mp hS
    exact (h U hU c hc).mono fun i => hS (F i)
  · intro h U hU c hc
    exact h.eventually (k.eventually_focus w hU hc)

lemma aims_focusing (k : KernelSource R G) (w : ℝ) (z : TimeGroup G) :
    k.Aims (k.focusing w z) (fun _ => w) z id :=
  aims_const.mpr tendsto_id

namespace Aims

variable (h : k.Aims l v z F)
include h

lemma comp {m : Filter κ} {g : κ → ι} (hg : Tendsto g m l) :
    k.Aims m (v ∘ g) z (F ∘ g) :=
  fun U hU c hc => hg.eventually (h U hU c hc)

lemma mass_pos : ∀ᶠ i in l, 0 < (F i).mass :=
  (h _ univ_mem 1 zero_lt_one).mono fun _ hi => hi.mass_pos

lemma lsc : ∀ᶠ i in l, LowerSemicontinuous (F i) :=
  (h _ univ_mem 1 zero_lt_one).mono fun _ hi => hi.lsc

lemma support {U} (hU : U ∈ 𝓝 z) : ∀ᶠ i in l, Function.support (F i) ⊆ U :=
  (h U hU 1 zero_lt_one).mono fun _ hi => hi.support

lemma le {c} (hc : 0 < c) : ∀ᶠ i in l, ∀ y, F i y ≤ c :=
  (h _ univ_mem c hc).mono fun _ hi => hi.le

lemma cheap {c} (hc : 0 < c) :
    ∀ᶠ i in l, k.height (v i) (F i) ≤ ENNReal.ofReal (v i * (F i).moment + c * (F i).mass) :=
  (h _ univ_mem c hc).mono fun _ hi => hi.cheap

lemma height_ne_top : ∀ᶠ i in l, k.height (v i) (F i) ≠ ⊤ :=
  (h.cheap zero_lt_one).mono fun _ hi => (hi.trans_lt ENNReal.ofReal_lt_top).ne

variable [T2Space G] [SecondCountableTopology G]

lemma mass : Tendsto (fun i => (F i).mass) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => h.mass_pos.mono fun _ hi => ha.trans hi, fun b hb => ?_⟩
  obtain ⟨U,hz,ho,_,hsize⟩ := Profile.Cell.exists_mem (z := z) univ_mem
  obtain ⟨c,hc,hcb⟩ := exists_between (div_pos hb hsize)
  filter_upwards [h U (ho.mem_nhds hz) c hc] with i hi
  have hl : F i ≤ U.layer c := by
    intro y
    by_cases hy : F i y = 0
    · exact hy.trans_le ((U.layer c).nonneg _)
    · rw [Profile.Cell.layer_mem' (hi.support hy) hc.le]
      exact hi.le y
  apply (Profile.mass_le_mass hl).trans_lt
  rwa [U.mass_layer hc.le, ← lt_div_iff₀' hsize]

lemma tendsto_zero : Tendsto F l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [ Profile.dist_zero_right] using h.mass

omit [T2Space G] [SecondCountableTopology G] in
lemma moment_div_mass : Tendsto (fun i => (F i).moment / (F i).mass) l (𝓝 (scale z)) := by
  have hint (f : Profile G) : Integrable (fun y => scale y * f y) (kappa G) := by
    have he : (f.weight 1).toFun = (fun y => scale y * f y) := by
      funext y; rw [Profile.weight_apply, one_mul]; rfl
    rw [← he]
    exact Profile.integrable _
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    filter_upwards [h.support ((continuous_scale.tendsto z) (lt_mem_nhds hb)), h.mass_pos]
      with i hi hp
    refine hab.trans_le ((le_div_iff₀ hp).mpr ?_)
    rw [Profile.mass, ← integral_const_mul]
    apply integral_mono ((F i).integrable.const_mul b) (hint _)
    intro y
    by_cases hy : F i y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_right (show b < scale y from hi hy).le ((F i).nonneg _)
  · intro b hb
    obtain ⟨a,ha,hab⟩ := exists_between hb
    filter_upwards [h.support ((continuous_scale.tendsto z) (gt_mem_nhds ha)), h.mass_pos]
      with i hi hp
    refine lt_of_le_of_lt ((div_le_iff₀ hp).mpr ?_) hab
    rw [Profile.mass, ← integral_const_mul]
    apply integral_mono (hint _) ((F i).integrable.const_mul a)
    intro y
    by_cases hy : F i y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_right (show scale y < a from hi hy).le ((F i).nonneg _)

lemma moment : Tendsto (fun i => (F i).moment) l (𝓝 0) := by
  have ht := h.moment_div_mass.mul h.mass
  rw [mul_zero] at ht
  exact ht.congr' (h.mass_pos.mono fun _ hp => div_mul_cancel₀ _ hp.ne')

omit [T2Space G] [SecondCountableTopology G] in
lemma moment_pos : ∀ᶠ i in l, 0 < (F i).moment := by
  filter_upwards [h.moment_div_mass.eventually (lt_mem_nhds (scale_pos z)), h.mass_pos]
    with i hi hp
  exact (div_pos_iff_of_pos_right hp).mp hi

lemma mass_lt (hv : Tendsto v l (𝓝 w)) (hw : 0 < w) :
    ∀ᶠ i in l, (F i).mass < v i :=
  h.mass.eventually_lt hv hw

end Aims
end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Config
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.HarmonicBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip

/-! # Paint: scalar harmonic field for prescribed hole constants
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

namespace Config

variable {X : Type} [MetricSpace X] [Surface X]
    [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι]
    (H : Config X ι) (d e : ι → ℝ)


structure IsPaint (u : X → ℝ) : Prop where
  continuous : Continuous u
  harm : HarmOn u H.free
  disk (i) (x) : x ∈ (H.hole i).disk → u x = d i

def paint : X → ℝ := Classical.epsilon (H.IsPaint d)

/-- Slope of the angular mean with respect to cylinder length `t`,
oriented out of the disk. -/
def slope (i : ι) : ℝ :=
  limUnder (𝓝[>] (0:ℝ)) fun t ↦
    (Real.circleAverage (H.paint d ∘ (H.hole i).map) 0 (Real.exp t) - d i) / t

/-- Paint energy. See `P_eq_dir`. -/
def P : ℝ := -π * ∑ᶠ i, d i * H.slope d i

variable {f g : X → ℝ}

lemma exterior_max (hc : ContinuousOn f H.outside) (hf : SubOn f H.free)
    (h : ∀ i, ∀ x ∈ (H.hole i).edge, f x ≤ 0) :
    ∀ x ∈ H.outside, f x ≤ 0 := by
  rw [← H.interior_outside] at hf
  apply hf.le_of_frontier hc H.compact_outside H.outside_ne_univ
  rw [H.frontier_outside]
  rintro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact h i x hi

lemma exterior_max' (hc : Continuous f) (hf : SubOn f H.free)
    (h : ∀ i, ∀ x ∈ (H.hole i).disk, f x ≤ 0) :
    ∀ x, f x ≤ 0 := by
  intro x
  by_cases hx : x ∈ H.outside
  · exact H.exterior_max hc.continuousOn hf
      (fun i _ hi ↦ h i _ ((H.hole i).edge_subset hi)) x hx
  · rw [H.mem_outside] at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact h i x ((H.hole i).inside_subset hi)

variable {H d}

lemma IsPaint.compare (hg : H.IsPaint d g)
    (hc : Continuous f) (hf : SubOn f H.free)
    (h : ∀ i, ∀ x ∈ (H.hole i).disk, f x ≤ d i) :
    f ≤ g :=
  fun x ↦ sub_nonpos.mp (H.exterior_max' (hc.sub hg.continuous) (hf.sub hg.harm)
    (fun i x hi ↦ sub_nonpos.mpr ((h i x hi).trans (hg.disk i x hi).ge)) x)

end Config

/-! ## Transferring compact modifications across patches -/

namespace Patch

variable {X Y : Type} [TopologicalSpace X] [Surface X] [TopologicalSpace Y] [Surface Y]
    {M : Type*}
    (p : Patch X Y) (f : X → M) (g : Y → M)

open Classical in
/-- Transfer f across p, using background g outside. -/
def paste (y : Y) : M := if y ∈ p.target then f (p.symm y) else g y

lemma paste_target : EqOn (p.paste f g) (f ∘ p.symm) p.target :=
  fun _ hy ↦ _root_.ite_eq_left hy

lemma paste_eventually {y : Y} (hy : y ∈ p.target) :
    p.paste f g =ᶠ[𝓝 y] f ∘ p.symm :=
  (p.paste_target ..).eventuallyEq_of_mem (p.target_mem_nhds hy)

lemma paste_comp : EqOn (p.paste f g ∘ p) f p.source := by
  intro x hx
  rw [Function.comp_apply,p.paste_target _ _ (p.map_source hx),Function.comp_apply,
    p.left_inv hx]

lemma paste_apply {x : X} (hx : x ∈ p.source) : p.paste f g (p x) = f x :=
  p.paste_comp f g hx

lemma paste_comp_eventually {x : X} (hx : x ∈ p.source) :
    p.paste f g ∘ p =ᶠ[𝓝 x] f :=
  (p.paste_comp ..).eventuallyEq_of_mem (p.source_mem_nhds hx)

/-- Certificate that the modification is confined to K. -/
structure Confined (K : Set X) : Prop where
  source : K ⊆ p.source
  compact : IsCompact K
  off : EqOn f (g ∘ p) (p.source \ K)

variable {p f g} {K : Set X}
namespace Confined

lemma image (h : p.Confined f g K) : IsCompact (p '' K) :=
  h.compact.image_of_continuousOn (p.continuousOn.mono h.source)

lemma eq (h : p.Confined f g K) : EqOn (p.paste f g) g (p '' K)ᶜ := by
  intro y hy
  by_cases hy' : y ∈ p.target
  · have hx : p.symm y ∈ p.source \ K :=
      ⟨p.map_target hy', fun hf ↦ hy ⟨_,hf,p.right_inv hy'⟩⟩
    rw [p.paste_target _ _ hy', Function.comp_apply,h.off hx, Function.comp_apply,
      p.right_inv hy']
  · exact _root_.ite_eq_right hy'

variable [T2Space Y]

lemma eventually (h : p.Confined f g K) {y : Y} (hy : y ∉ p '' K) :
    p.paste f g =ᶠ[𝓝 y] g :=
  h.eq.eventuallyEq_of_mem (h.image.isClosed.isOpen_compl.mem_nhds hy)

lemma continuous [TopologicalSpace M] (h : p.Confined f g K)
    (hf : ∀ x ∈ K, ContinuousAt f x) (hg : Continuous g) :
    Continuous (p.paste f g) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ p '' K
  · obtain ⟨x,hx,rfl⟩ := hy
    exact (((by rw [p.left_inv (h.source hx)]; exact hf x hx :
      ContinuousAt f (p.symm (p x))).comp (p.symm.continuousAt (p.map_source
      (h.source hx))))).congr (p.paste_eventually f g (p.map_source (h.source hx))).symm
  · exact hg.continuousAt.congr (h.eventually hy).symm

lemma nice [PseudoMetricSpace M] (h : p.Confined f g K)
    (hf : ∀ x ∈ K, NiceAt f x) (hg : ∀ y, NiceAt g y) :
    ∀ y, NiceAt (p.paste f g) y := by
  intro y
  by_cases hy : y ∈ p '' K
  · obtain ⟨x,hx,rfl⟩ := hy
    rw [← (p.étAt (h.source hx)).niceAt_comp_iff]
    exact (hf x hx).congr (p.paste_comp_eventually f g (h.source hx)).symm
  · exact (hg y).congr (h.eventually hy).symm

end Confined
end Patch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

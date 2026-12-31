module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

/-! Focusing profiles for a single width as in `transfer:focus`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {k : KernelSource R G} {w c d : ℝ} {U V : Set (TimeGroup G)}
  {z : TimeGroup G} {f : Profile G}

/-- A positive-mass, lower semicontinuous, thin profile focused in `U` with precision `c`. -/
structure Focus (k : KernelSource R G) (w : ℝ) (U : Set (TimeGroup G)) (c : ℝ) (f : Profile G) :
    Prop where
  mass_pos : 0 < f.mass
  lsc : LowerSemicontinuous f
  support : Function.support f ⊆ U
  le (z : TimeGroup G) : f z ≤ c
  cheap : k.height w f ≤ ENNReal.ofReal (w * f.moment + c * f.mass)

lemma Focus.mono (hf : k.Focus w U c f) (h : U ⊆ V) (hcd : c ≤ d) : k.Focus w V d f :=
  { mass_pos := hf.mass_pos
    lsc := hf.lsc
    support := hf.support.trans h
    le := fun z => (hf.le z).trans hcd
    cheap := hf.cheap.trans (ENNReal.ofReal_le_ofReal
      (by gcongr; exact hf.mass_pos.le)) }

/-- Focusing regime at point `z`. -/
def focusing (k : KernelSource R G) (w : ℝ) (z : TimeGroup G) : Filter (Profile G) where
  sets := {p | ∃ U ∈ 𝓝 z, ∃ c > 0, ∀ f, k.Focus w U c f → f ∈ p}
  univ_sets := ⟨_, univ_mem, 1, zero_lt_one, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨U, hU, c, hc, h⟩ hsub
    exact ⟨U, hU, c, hc, fun f hf => hsub (h f hf)⟩
  inter_sets := by
    rintro _ _ ⟨U, hU, c, hc, h⟩ ⟨V, hV, d, hd, h'⟩
    exact ⟨_, inter_mem hU hV, min c d, lt_min hc hd, fun f hf =>
      ⟨h f (hf.mono Set.inter_subset_left (min_le_left ..)),
       h' f (hf.mono Set.inter_subset_right (min_le_right ..))⟩⟩

lemma eventually_focusing {p : Profile G → Prop} :
    (∀ᶠ f in k.focusing w z, p f) ↔ ∃ U ∈ 𝓝 z, ∃ c > 0, ∀ f, k.Focus w U c f → p f :=
  Iff.rfl

lemma eventually_focus (k : KernelSource R G) (w : ℝ) (hU : U ∈ 𝓝 z) (hc : 0 < c) :
    ∀ᶠ f in k.focusing w z, k.Focus w U c f :=
  eventually_focusing.2 ⟨U, hU, c, hc, fun _ => id⟩

/-- Focusing existence required in `KernelSource.Good`: for each positive width separately.
No global regularity condition on the profiles. -/
def CanFocus (k : KernelSource R G) : Prop :=
  ∀ {w : ℝ}, 0 < w → ∀ (z : TimeGroup G), ∀ U ∈ 𝓝 z, ∀ c > 0, ∃ f, k.Focus w U c f

lemma CanFocus.neBot (h : k.CanFocus) (hw : 0 < w) (z : TimeGroup G) :
    (k.focusing w z).NeBot := by
  constructor
  intro hb
  have : ∀ᶠ _f in k.focusing w z, False := by simp [hb]
  obtain ⟨U, hU, c, hc, hall⟩ := eventually_focusing.1 this
  obtain ⟨f, hf⟩ := h hw z U hU c hc
  exact hall f hf

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marks

/-!
# Filling from a dense set

Metric-valued uniform extensions on a pool, with unchanged modulus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Pool

open Filter Set
open scoped Topology

variable {p : ℕ} [Fact p.Prime]
  {P : Pool p} {x y : P.Space} {δ : ℝ}

lemma fromBlue_mem : ∀ᶠ z in P.fromBlue x, z ∈ P.blue :=
  mem_inf_of_left (mem_principal_self _)

lemma fromBlue_close (hδ : 0 < δ) : ∀ᶠ z in P.fromBlue x, P.sep z x ≤ δ :=
  mem_inf_of_right (mem_comap.mpr ⟨Iic δ, Iic_mem_nhds hδ, subset_rfl⟩)

lemma fromBlue_both (hδ : 0 < δ) :
    ∀ᶠ z in P.fromBlue x, z ∈ P.blue ∧ P.sep z x ≤ δ :=
  fromBlue_mem.and (fromBlue_close hδ)

variable (P)

def UniformBlue {Y : Type} [PseudoMetricSpace Y] (f : P.Space → Y) : Prop :=
  ∀ ε, 0 < ε → ∃ δ > 0, ∀ x ∈ P.blue, ∀ y ∈ P.blue,
    P.sep x y ≤ δ → dist (f x) (f y) ≤ ε

/-- Extension realized by limits from blue. -/
def Fills {Y : Type} [TopologicalSpace Y] (f g : P.Space → Y) : Prop :=
  ∀ x ∈ P.valid, Tendsto f (P.fromBlue x) (𝓝 (g x))

namespace Clear

variable {P} (h : P.Clear)
include h

lemma nonneg (x y) : 0 ≤ P.sep x y := by
  simpa [h.self, h.symm y x] using h.triangle x y x

lemma neBot (hx : x ∈ P.valid) : (P.fromBlue x).NeBot := by
  rw [fromBlue, inf_comm, inf_principal_neBot_iff]
  rintro s ⟨t, ht, sub⟩
  obtain ⟨ε, hε, i⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  obtain ⟨y, hy, d⟩ := h.dense hx ε hε
  refine ⟨y, sub (i ?_), hy⟩
  rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (h.nonneg y x)]

lemma pure_le (hx : x ∈ P.blue) : pure x ≤ P.fromBlue x :=
  le_inf (le_principal_iff.mpr (by simpa)) (map_le_iff_le_comap.mp (by simp [h.self]))

lemma close (hδ : 0 < δ) (e : P.sep x y ≤ δ) :
    ∀ᶠ z in (P.fromBlue x) ×ˢ (P.fromBlue y),
      z.1 ∈ P.blue ∧ z.2 ∈ P.blue ∧ P.sep z.1 z.2 ≤ δ := by
  filter_upwards [tendsto_fst.eventually (fromBlue_both hδ),
    tendsto_snd.eventually (fromBlue_both hδ)] with z hx hy
  exact ⟨hx.1, hy.1, (h.triangle ..).trans (max_le hx.2
    ((h.triangle ..).trans (max_le e ((h.symm ..).trans_le hy.2))))⟩

variable {Y : Type} [PseudoMetricSpace Y] {f : P.Space → Y}

lemma cauchy (hf : P.UniformBlue f) (hx : x ∈ P.valid) :
    Cauchy (map f (P.fromBlue x)) := by
  rw [cauchy_map_iff]
  refine ⟨h.neBot hx, Metric.uniformity_basis_dist.tendsto_right_iff.mpr fun ε hε => ?_⟩
  obtain ⟨δ, hδ, b⟩ := hf _ (half_pos hε)
  filter_upwards [h.close hδ ((h.self x).trans_le hδ.le)] with z hz
  exact (b _ hz.1 _ hz.2.1 hz.2.2).trans_lt (half_lt_self hε)

lemma fills_fill [Zero Y] {s : Set Y} (hf : P.UniformBlue f)
    (i : MapsTo f P.blue s) (c : IsComplete s) :
    P.Fills f (fill P f) := by
  intro x hx
  have mem : s ∈ map f (P.fromBlue x) := fromBlue_mem.mono (fun _ t => i t)
  obtain ⟨y, _, hy⟩ := c _ (h.cauchy hf hx) (le_principal_iff.mpr mem)
  exact tendsto_nhds_limUnder ⟨y, hy⟩

end Clear

namespace Fills

variable {P}

lemma eq {Y : Type} [TopologicalSpace Y] [T2Space Y] {f g : P.Space → Y}
    (k : P.Fills f g) (h : P.Clear) (hx : x ∈ P.blue) : g x = f x :=
  tendsto_nhds_unique ((k x (h.subset hx)).mono_left (h.pure_le hx)) (by simp [Tendsto])

lemma mem {Y : Type} [TopologicalSpace Y] {f g : P.Space → Y}
    (k : P.Fills f g) (h : P.Clear) {s : Set Y} (hs : IsClosed s)
    (i : MapsTo f P.blue s) (hx : x ∈ P.valid) : g x ∈ s :=
  haveI := h.neBot hx
  hs.mem_of_tendsto (k x hx) (fromBlue_mem.mono (fun _ t => i t))

lemma modulus {Y : Type} [PseudoMetricSpace Y] {f g : P.Space → Y} {ε}
    (k : P.Fills f g) (h : P.Clear) (hδ : 0 < δ)
    (b : ∀ x ∈ P.blue, ∀ y ∈ P.blue, P.sep x y ≤ δ → dist (f x) (f y) ≤ ε) :
    ∀ x ∈ P.valid, ∀ y ∈ P.valid, P.sep x y ≤ δ → dist (g x) (g y) ≤ ε := by
  intro x hx y hy e
  have := h.neBot hx
  have := h.neBot hy
  refine le_of_tendsto
    (((k x hx).comp tendsto_fst).dist ((k y hy).comp tendsto_snd)) ?_
  exact (h.close hδ e).mono fun _ hz => b _ hz.1 _ hz.2.1 hz.2.2

end Fills
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Pool

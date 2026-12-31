module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Room
public import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# One-sided triangle criterion

The relation `Room.Covers` says the primal cut contains enough rectangles to estimate
from below the cost of the specified triangle.
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [MeasurableSpace G] [BorelSpace G]

scoped notation "Shape(" G ")" => TimeGroup G × TimeGroup G → ℝ

/-- Inflated slice at passive position `y`, height `t`, using ceiling `c`.
Clip to `c`, both to bound the slice on all reals `t` and to localize any inflation. -/
def slice (c : Profile G) (h : Shape(G)) (i : Axis)
    (y : TimeGroup G) (t δ : ℝ) : Profile G :=
  Classical.epsilon fun a : Profile G =>
    ∀ x, a x = min (c x) (max ((h (i.pair x y) - scale y*t + δ) / scale x) 0)

@[fun_prop] theorem Axis.continuous_pair {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f g : β → α} (i : Axis) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => i.pair (f x) (g x)) := by
  cases i
  · exact hf.prodMk hg
  · exact hg.prodMk hf

variable {c : Profile G} {h k : Shape(G)}

theorem slice_apply (hh : Continuous h) (i : Axis) (y : TimeGroup G) (t δ : ℝ) (x) :
    slice c h i y t δ x = min (c x) (max ((h (i.pair x y) - scale y*t + δ)/scale x) 0) := by
  let f (x) := max ((h (i.pair x y) - scale y*t + δ)/scale x) 0
  have hf : Continuous f := by unfold f; fun_prop (disch := exact scale_ne_zero)
  have hn : ∀ x, 0 ≤ min (c x) (f x) := fun x => le_min (c.nonneg x) (le_max_right ..)
  have ex : ∃ a : Profile G, ∀ x, a x = min (c x) (f x) := by
    refine ⟨⟨_, c.isSignal.of_norm_le_norm (c.measurable.min hf.measurable) ?_, hn⟩, fun _ => rfl⟩
    intro x
    rw [Real.norm_of_nonneg (hn x), Profile.norm_apply]
    exact min_le_left ..
  exact Classical.epsilon_spec ex x

theorem slice_le (hh : Continuous h) (i y t δ) : slice c h i y t δ ≤ c :=
  fun _ => by rw [slice_apply hh]; exact min_le_left ..

omit [Group G] [TopologicalSpace G] [IsMatrixLie G] [MeasurableSpace G] [BorelSpace G] in
private theorem slice_mono {a b u t δ : ℝ} {z : TimeGroup G} (h : a ≤ b) :
    min u (max ((a - t + δ) / scale z) 0) ≤ min u (max ((b - t + δ) / scale z) 0) := by
  gcongr
  exact (scale_pos _).le

theorem slice_sup (hh : Continuous h) (hk : Continuous k) (i y t δ) :
    slice c (h ⊔ k) i y t δ = slice c h i y t δ ⊔ slice c k i y t δ := by
  ext x
  rw [slice_apply (h := h ⊔ k) (hh.max hk), Profile.sup_apply, slice_apply hh, slice_apply hk, Pi.sup_apply]
  exact Monotone.map_max (fun _ _ h => slice_mono h)

theorem slice_inf (hh : Continuous h) (hk : Continuous k) (i y t δ) :
    slice c (h ⊓ k) i y t δ = slice c h i y t δ ⊓ slice c k i y t δ := by
  ext x
  rw [slice_apply (h := h ⊓ k) (hh.min hk), Profile.inf_apply, slice_apply hh, slice_apply hk, Pi.inf_apply]
  exact Monotone.map_min (fun _ _ h => slice_mono h)

namespace Room
variable [CompactSpace G]

variable {E : Profile G → ℝ≥0∞} {w : ℝ} {S : Room E w}

/-- One-sided criterion. For each slice we ask that any slight inflation can be used
as active profile of some rectangle whose passive profile claims no more height than
that of the slice throughout a neighborhood. This gives rectangles simultaneously
for nearby passive grades. -/
structure Covers (S : Room E w) (c : Profile G) (h : Shape(G)) (X : S.Cut) : Prop where
  high (i) : S.rect i 0 c X
  at_slice (i y) {t δ : ℝ} : 0 ≤ t → 0 < δ →
    ∃ b : Profile G, b ≤ c ∧ S.rect i (slice c h i y t δ) b X ∧
      ∀ᶠ z : TimeGroup G × ℝ in 𝓝 (y, t), b z.1 ≤ max z.2 0

variable {X Y : S.Cut}

theorem Covers.sup (hX : S.Covers c h X) (hY : S.Covers c k Y)
    (hh : Continuous h) (hk : Continuous k) :
    S.Covers c (h ⊔ k) (X ⊓ Y) where
  high i := S.inf (hX.high i) (hY.high i)
  at_slice i y _ _ ht hδ := by
    obtain ⟨p,hp,hpx,hp'⟩ := hX.at_slice i y ht hδ
    obtain ⟨q,hq,hqy,hq'⟩ := hY.at_slice i y ht hδ

    rw [slice_sup hh hk]
    exact ⟨p ⊔ q, sup_le hp hq, S.inf (S.mono hpx le_sup_left le_sup_left le_rfl)
      (S.mono hqy le_sup_right le_sup_right le_rfl), hp'.mp (hq'.mono fun _ b a => sup_le a b)⟩

theorem Covers.inf (hX : S.Covers c h X) (hY : S.Covers c k Y)
    (hh : Continuous h) (hk : Continuous k) (hc : c.mass < w) :
    S.Covers c (h ⊓ k) (X ⊔ Y) where
  high i := S.mono (hX.high i) le_rfl le_rfl le_sup_left
  at_slice i y _ _ ht hδ := by
    obtain ⟨p,hp,hpx,hp'⟩ := hX.at_slice i y ht hδ
    obtain ⟨q,hq,hqy,hq'⟩ := hY.at_slice i y ht hδ
    rw [slice_inf hh hk]
    refine ⟨p ⊔ q, sup_le hp hq, S.paste (S.mono hpx le_rfl le_sup_left le_sup_left)
      (S.mono hqy le_rfl le_sup_right le_sup_right) ?_, hp'.mp (hq'.mono fun _ b a => sup_le a b)⟩
    exact lt_of_le_of_lt (Profile.mass_le_mass (sup_le (slice_le hh _ _ _ _) (slice_le hk _ _ _ _))) hc

end Room
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

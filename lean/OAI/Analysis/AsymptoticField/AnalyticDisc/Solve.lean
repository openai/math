module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.AsymptoticField.Signature.Sig.DiscPanel


open OAI.Analysis.AsymptoticField.Signature
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace AnalyticDisc
open Set Filter Topology
open scoped Pointwise

section
variable [Scale]
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y]
  [CompleteSpace Y]

/-! ## Schwarz lemma for disks -/

-- Target needn't be bounded/saturated. Use a bounded plot by shrinking.
open Sig.Panel in
theorem Disc.schwarz {f : 𝓡 → Y} (hf : Disc f)
    {b : Set Y} (hb : IsDisk b) (hc : IsClosed b)
    (hm : ∀ z, ‖z‖ < 1 → f z ∈ b)
    {z : 𝓡} (hz : ‖z‖ < 1) {θ : 𝓡} (hθ : ‖z‖ < ‖θ‖) : f z - f 0 ∈ θ • b := by
  have hp := (norm_nonneg _).trans_lt hθ
  obtain ⟨r, hr, hi⟩ := exists_between (max_lt hz ((div_lt_one hp).mpr hθ))
  obtain ⟨hz', hθ'⟩ := max_lt_iff.mp hr
  have hr0 := (norm_nonneg _).trans_lt hz'
  obtain ⟨t, rfl⟩ := NormSurj.exists_eq (K := 𝓡) hr0
  obtain ⟨A, hd⟩ := hf.local_bound hi
  have box := box_single ((IsBox.closedBall hd.nonneg).inter_closed hb hc)
  have hs := (single_plot.mpr hd.disc).schwarz box (fun u hu => box.within
    ⟨mem_closedBall_zero_iff.mpr (hd.norm_le hu), hm _ (BDisc.norm_rescale hi hu.le)⟩)
    (z := z / t) (by rwa [norm_div, div_lt_one hr0])
  rw [one_mul, norm_div, mul_div_cancel₀ _ (norm_pos_iff.mp hr0), mul_zero] at hs
  rw [mem_smul_set_iff_inv_smul_mem₀ (norm_pos_iff.mp hp)]
  exact (hs.scale ((div_lt_iff₀' hr0).mpr ((div_lt_iff₀ hp).mp hθ'))).2

theorem RigOn.schwarz_of_domain {f : X → Y} {a : Set X} (hf : RigOn f a)
    {b : Set Y} (hb : IsDisk b) (hc : IsClosed b)
    (hm : MapsTo f a b)
    {δ θ : 𝓡} (hδ : ‖δ‖ < 1) (hθ : ‖δ‖ < ‖θ‖)
    {x y v : X} (ha : ∀ z : 𝓡, ‖z‖ < 1 → y + z • v ∈ a)
    (h : δ • v = x - y) :
    f x - f y ∈ θ • b := by
  simpa [h] using (hf (.line y v) ha).schwarz hb hc (fun _ hz => hm (ha _ hz)) hδ hθ

/-- Schwarz lemma for a regular function on a disk. Strict slack in the contraction
factor suffices; this avoids having to assume the target disk is an intersection of
closed balls. -/
theorem RigOn.schwarz {f : X → Y} {a : Set X} (hf : RigOn f a) (ha : IsDisk a)
    {b : Set Y} (hb : IsDisk b) (hc : IsClosed b)
    (hm : MapsTo f a b)
    {δ θ : 𝓡} (hδ : ‖δ‖ < 1) (hθ : ‖δ‖ < ‖θ‖)
    {x y : X} (hy : y ∈ a) (h : x - y ∈ δ • a) :
    f x - f y ∈ θ • b := by
  obtain ⟨v, hv, e : δ • _ = _⟩ := h
  exact hf.schwarz_of_domain hb hc hm hδ hθ (fun _ hz => ha.add hy (ha.smul hz.le hv)) e

/-! ## Fixed points -/

variable {b : Set Y}

open Sig.Panel in
/-- Fixed point theorem with an offset. `hm` and `hc` say the range is contained
in a strictly smaller translate of `b`. -/
theorem IsBox.fixed (hb : IsBox b) {F : Y → Y} (hf : RigOn F b)
    {θ : 𝓡} (hθ : ‖θ‖ < 1)
    (hm : MapsTo F b b)
    (hc : ∀ y ∈ b, F y - F 0 ∈ θ • b) :
    ∃ g ∈ b, F g = g ∧ ∀ y ∈ b, Tendsto (fun n => F^[n] y) atTop (𝓝 g) := by
  have s := strict_single hb hf hθ hm hc
  exact ⟨_, s.fp_mem, (single_same.mp s.fp_eq).symm,
    fun _ hy => single_unif.mp (s.unif_of_mem hy)⟩

/-- Fixed point in the case of strict inclusion, no translation. -/
theorem IsBox.fixed_strict (hb : IsBox b) {F : Y → Y} (hf : RigOn F b)
    {θ : 𝓡} (hθ : ‖θ‖ < 1) (hm : MapsTo F b (θ • b)) :
    ∃ g ∈ b, F g = g ∧ ∀ y ∈ b, Tendsto (fun n => F^[n] y) atTop (𝓝 g) :=
  hb.fixed hf hθ (fun _ hx => hb.smul_subset hθ.le (hm hx))
    (fun _ hx => (hb.scale θ).sub (hm hx) (hm hb.zero))

/-- Canonical solution operator by iteration from zero. Use via `IsBox.boxLimit_spec`
or the existential variant `IsBox.solve`. -/
noncomputable def boxLimit (f : Y → Y) : Y := limUnder atTop (fun n => f^[n] 0)

variable {s : Set X}

theorem IsBox.boxLimit_general (hb : IsBox b)
    (F : X → Y → Y) (hr : RigOn (Function.uncurry F) (s ×ˢ b))
    {θ : 𝓡} (hθ : ‖θ‖ < 1)
    (hm : ∀ x ∈ s, MapsTo (F x) b b)
    (hc : ∀ x ∈ s, ∀ y ∈ b, F x y - F x 0 ∈ θ • b) :
    RigOn (fun x => boxLimit (F x)) s ∧
    ∀ x ∈ s, boxLimit (F x) ∈ b ∧
      F x (boxLimit (F x)) = boxLimit (F x) ∧
      ∀ y ∈ b, Tendsto (fun n => (F x)^[n] y) atTop (𝓝 (boxLimit (F x))) := by
  refine and_iff_right_of_imp ?_ |>.mpr ?_
  · intro H
    refine RigOn.of_tendsto (f := fun n x => (F x)^[n] 0) ?_
      (fun x hx => (H x hx).2.2 0 hb.zero)
    intro n
    induction n with
    | zero => exact RigOn.const _
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact hr.comp (RigOn.id.prodMk ih) (fun x hx => ⟨hx, (hm x hx).iterate n hb.zero⟩)
  · intro x hx
    have hr' : RigOn (F x) b :=
      hr.comp ((RigOn.const x).prodMk RigOn.id) (fun _ hy => ⟨hx, hy⟩)
    obtain ⟨g, hg, hf, ht⟩ := hb.fixed hr' hθ (hm x hx) (hc x hx)
    rw [show boxLimit (F x) = g from (ht 0 hb.zero).limUnder_eq]
    exact ⟨hg, hf, ht⟩

theorem IsBox.boxLimit_spec (hb : IsBox b)
    (F : X → Y → Y) (hr : RigOn (Function.uncurry F) (s ×ˢ b))
    {θ : 𝓡} (hθ : ‖θ‖ < 1) (hm : ∀ x ∈ s, ∀ y ∈ b, F x y ∈ θ • b) :
    RigOn (fun x => boxLimit (F x)) s ∧
    ∀ x ∈ s, boxLimit (F x) ∈ θ • b ∧
      F x (boxLimit (F x)) = boxLimit (F x) ∧
      ∀ y ∈ b, Tendsto (fun n => (F x)^[n] y) atTop (𝓝 (boxLimit (F x))) := by
  obtain ⟨hr', h⟩ := hb.boxLimit_general F hr hθ
    (fun x hx y hy => hb.smul_subset hθ.le (hm x hx y hy))
    (fun x hx y hy => (hb.scale θ).sub (hm x hx y hy) (hm x hx 0 hb.zero))
  refine ⟨hr', fun x hx => ?_⟩
  obtain ⟨hg, he, ht⟩ := h x hx
  exact ⟨he ▸ hm x hx _ hg, he, ht⟩

theorem IsBox.solve' (hb : IsBox b)
    (F : X → Y → Y) (hr : RigOn (Function.uncurry F) (s ×ˢ b))
    {θ : 𝓡} (hθ : ‖θ‖ < 1) (hm : ∀ x ∈ s, ∀ y ∈ b, F x y ∈ θ • b) :
    ∃ G, RigOn G s ∧ ∀ x ∈ s, G x ∈ θ • b ∧ F x (G x) = G x ∧
      ∀ y ∈ b, Tendsto (fun n => (F x)^[n] y) atTop (𝓝 (G x)) :=
  ⟨_, hb.boxLimit_spec F hr hθ hm⟩

/-- Solve a family of regular maps on a box by iteration. See also `IsBox.solve'`
(convergence from every starting point, hence uniqueness) and `IsBox.boxLimit_general`
(only differences need land in strictly smaller box). -/
theorem IsBox.solve (hb : IsBox b)
    (F : X → Y → Y) (hr : RigOn (Function.uncurry F) (s ×ˢ b))
    {θ : 𝓡} (hθ : ‖θ‖ < 1) (hm : ∀ x ∈ s, ∀ y ∈ b, F x y ∈ θ • b) :
    ∃ G, RigOn G s ∧ MapsTo G s b ∧ ∀ x ∈ s, F x (G x) = G x := by
  obtain ⟨G, hg, h⟩ := hb.solve' F hr hθ hm
  exact ⟨G, hg, fun _ hx => hb.smul_subset hθ.le (h _ hx).1, fun _ hx => (h _ hx).2.1⟩

end

/-!
## Schwarz estimates in saturated disks

A way to promote *open* radial estimates to *closed* ones. The scalar image
of a disk is again a disk; the Schwarz estimate has strict slack in its
factor, but on a radially saturated disk the slack can be removed.
Heuristically, such disks are intersections of closed balls, not open balls.

Careful that this notion of saturation is distinct from topological
closedness (e.g., the open unit ball is topologically closed). We typically
also have topological closedness in applications.
-/

variable [Scale]

/-- Contains a vector as soon as all its strict contractions are in the set. -/
@[expose]
def Saturated {E : Type*} [SMul 𝓡 E] (s : Set E) : Prop :=
  ∀ x, (∀ a : 𝓡, ‖a‖ < 1 → a • x ∈ s) → x ∈ s

namespace Saturated

theorem inter {E : Type*} [SMul 𝓡 E] {s t : Set E}
    (hs : Saturated s) (ht : Saturated t) : Saturated (s ∩ t) :=
  fun _ h => ⟨hs _ fun _ ha => (h _ ha).1, ht _ fun _ ha => (h _ ha).2⟩

theorem pi {ι : Type*} {E : ι → Type*} [∀ i, SMul 𝓡 (E i)] {s : Set ι}
    {u : ∀ i, Set (E i)} (hu : ∀ i ∈ s, Saturated (u i)) : Saturated (s.pi u) :=
  fun _ h i hi => hu i hi _ fun _ ha => h _ ha _ hi

theorem of_smul {E : Type*} [MulAction 𝓡 E] {s : Set E}
    (h : ∀ a : 𝓡, a ≠ 0 → ∀ x ∈ s, a • x ∈ s) : Saturated s := by
  obtain ⟨a, ha₁, ha₀, _⟩ := BDisc.exists_larger (x := (0 : 𝓡)) (by simp)
  intro x hx
  simpa only [inv_smul_smul₀ ha₀] using h _ (inv_ne_zero ha₀) _ (hx a ha₁)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

theorem preimage {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    {u : Set F} (hu : Saturated u) (f : E →L[𝓡] F) : Saturated (f ⁻¹' u) :=
  fun _ h => hu _ fun _ ha => f.map_smul _ _ ▸ h _ ha

theorem norm_le (r : ℝ) : Saturated {x : E | ‖x‖ ≤ r} := by
  intro x hx
  change ‖x‖ ≤ r
  have hr : 0 ≤ r := le_trans (norm_nonneg _) (hx 0 (by simp))
  by_contra! hrx
  have hp := hr.trans_lt hrx
  obtain ⟨q, hq, hq'⟩ := exists_between ((div_lt_one hp).mpr hrx)
  obtain ⟨a, rfl⟩ := NormSurj.exists_eq (K := 𝓡) ((div_nonneg hr hp.le).trans_lt hq)
  exact ((div_lt_iff₀ hp).mp hq).not_ge (by rw [← norm_smul]; exact hx _ hq')

private theorem divide {b : Set E} (hs : Saturated b) (hb : IsDisk b)
    {x : E} {z : 𝓡} (h : ∀ θ : 𝓡, ‖z‖ < ‖θ‖ → x ∈ θ • b) :
    z⁻¹ • x ∈ b := by
  rcases eq_or_ne z 0 with rfl | hz'
  · simpa using hb.zero
  refine hs _ fun a ha => ?_
  rcases eq_or_ne a 0 with rfl | ha'
  · simpa using hb.zero
  have hθ : ‖z‖ < ‖z / a‖ := by
    rw [norm_div, lt_div_iff₀ (norm_pos_iff.mpr ha')]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hz') ha
  rw [smul_smul, ← div_eq_mul_inv, ← inv_div]
  exact (mem_smul_set_iff_inv_smul_mem₀ (div_ne_zero hz' ha') _ _).mp (h _ hθ)

end Saturated

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [IsUltrametricDist Y] [CompleteSpace Y]
  {b : Set Y}

/-- Sharp Schwarz inequality on saturated targets. -/
theorem Disc.schwarz_exact {f : 𝓡 → Y} (hf : Disc f)
    (hb : IsDisk b) (hc : IsClosed b) (hs : Saturated b)
    (hm : ∀ z, ‖z‖ < 1 → f z ∈ b)
    {z : 𝓡} (hz : ‖z‖ < 1) :
    f z - f 0 ∈ z • b := by
  have hzero : 0 ∈ z • b := (hb.scale z).zero
  rcases eq_or_ne z 0 with rfl | hz'
  · rwa [sub_self]
  rw [mem_smul_set_iff_inv_smul_mem₀ hz']
  exact hs.divide hb (fun _ h => hf.schwarz hb hc hm hz h)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a : Set X} {f : X → Y}

theorem RigOn.inv_smul_sub_mem (hf : RigOn f a) (ha : IsDisk a)
    (hb : IsDisk b) (hc : IsClosed b) (hs : Saturated b)
    (hm : MapsTo f a b)
    {δ : 𝓡} (hδ : ‖δ‖ < 1)
    {x y : X} (hy : y ∈ a) (h : δ⁻¹ • (x - y) ∈ a) :
    δ⁻¹ • (f x - f y) ∈ b := by
  rcases eq_or_ne δ 0 with rfl | hn
  · rw [inv_zero, zero_smul]
    exact hb.zero
  rw [← mem_smul_set_iff_inv_smul_mem₀ hn] at h
  exact hs.divide hb (fun _ hθ => hf.schwarz ha hb hc hm hδ hθ hy h)

end

variable
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y] [CompleteSpace Y]

/-- Schwarz estimate along a ray. -/
theorem RigOn.norm_sub_le {s : Set X} {f : X → Y} (hf : RigOn f s)
    {M : ℝ} (hm : ∀ x ∈ s, ‖f x‖ ≤ M)
    {r : ℝ} (hp : 0 < r) (hr : r < 1)
    {x y : X} (h : ∀ t : 𝓡, ‖t‖ ≤ r⁻¹ → t • (x - y) + y ∈ s) :
    ‖f x - f y‖ ≤ r * M := by
  obtain ⟨a, rfl⟩ := NormSurj.exists_eq (K := 𝓡) hp
  have m (z : 𝓡) (hz : ‖z‖ < 1) : y + z • a⁻¹ • (x - y) ∈ s := by
    rw [add_comm, smul_smul]
    refine h _ ?_
    rw [norm_mul, norm_inv]
    exact mul_le_of_le_one_left (by positivity) hz.le
  simpa [smul_inv_smul₀ (norm_pos_iff.mp hp)] using
    (hf (.line _ _) m).norm_sub_zero_le (fun _ hz => hm _ (m _ hz)) hr

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField

module

public import OAI.NumberTheory.Langlands.DSeries.DSeriesDef
public import OAI.NumberTheory.Langlands.DelayedPrice.Delay

/-!
# Numerical ultralimits and closure properties
-/

public section

namespace OAI.NumberTheory.Langlands.DSeries

open CategoryTheory Limits Filter Topology

variable {I : Type*} {U : UFrame I} {C : I → TriCat.{0}} (s : DSeries U C)
  {A X B Y : ∀ i, C i}

lemma bulk_isZero (h : ∀ᶠ i in U.f, IsZero (X i)) : s.Bulk X :=
  ⟨⟨0, 0, h.mono fun i hi => ⟨(s.d i).base.high_zero _ hi, (s.d i).base.low_zero _ hi⟩⟩,
    ⟨0, h.mono fun i hi => ((s.d i).mass_of_isZero hi).le⟩⟩

lemma neg_isZero (h : ∀ᶠ i in U.f, IsZero (X i)) : s.Neg X :=
  tendsto_const_nhds.congr' (h.mono fun i hi => ((s.d i).mass_of_isZero hi).symm)

lemma bulk_susp_iff (h : ∀ᶠ i in U.f, (C i).susp (X i) (Y i)) : s.Bulk Y ↔ s.Bulk X := by
  constructor
  · rintro ⟨⟨a, b, hab⟩, k, hk⟩
    refine ⟨⟨a - 1, b - 1, ?_⟩, k, ?_⟩
    · filter_upwards [h, hab] with i hi hbi
      refine ⟨((s.d i).base.high_susp hi).mp ?_, ((s.d i).base.low_susp hi).mp ?_⟩
      · simpa using hbi.1
      · simpa using hbi.2
    · filter_upwards [h, hk] with i hi hki
      exact ((s.d i).mass_susp hi).ge.trans hki
  · rintro ⟨⟨a, b, hab⟩, k, hk⟩
    refine ⟨⟨a + 1, b + 1, ?_⟩, k, ?_⟩
    · filter_upwards [h, hab] with i hi hbi
      exact ⟨((s.d i).base.high_susp hi).mpr hbi.1, ((s.d i).base.low_susp hi).mpr hbi.2⟩
    · filter_upwards [h, hk] with i hi hki
      exact ((s.d i).mass_susp hi).le.trans hki

lemma neg_susp_iff (h : ∀ᶠ i in U.f, (C i).susp (X i) (Y i)) : s.Neg Y ↔ s.Neg X :=
  tendsto_congr' (h.mono fun i hi => (s.d i).mass_susp hi)

lemma bulk_ext (t : ∀ᶠ i in U.f, (C i).ext (A i) (X i) (B i))
    (ha : s.Bulk A) (hb : s.Bulk B) : s.Bulk X := by
  obtain ⟨⟨a, b, hab⟩, k, hk⟩ := ha
  obtain ⟨⟨c, d, hcd⟩, l, hl⟩ := hb
  refine ⟨⟨min a c, max b d, ?_⟩, k + l, ?_⟩
  · filter_upwards [t, hab, hcd] with i ti ai bi
    have a' := ai.mono (min_le_left a c) (le_max_left b d)
    have b' := bi.mono (min_le_right a c) (le_max_right b d)
    exact ⟨(s.d i).base.high_ext ti a'.1 b'.1, (s.d i).base.low_ext ti a'.2 b'.2⟩
  · filter_upwards [t, hk, hl] with i ti ki li
    exact ((s.d i).mass_triangle ti).trans (add_le_add ki li)

lemma neg_ext (t : ∀ᶠ i in U.f, (C i).ext (A i) (X i) (B i))
    (ha : s.Neg A) (hb : s.Neg B) : s.Neg X := by
  unfold Neg at ha hb ⊢
  exact squeeze_zero' (Eventually.of_forall fun i => (s.d i).mass_nonneg _)
    (t.mono fun i ti => (s.d i).mass_triangle ti)
    (by simpa using ha.add hb)

lemma bulk_left (t : ∀ᶠ i in U.f, (C i).ext (A i) (X i) (B i))
    (hx : s.Bulk X) (hb : s.Bulk B) : s.Bulk A := by
  choose L h using fun i => (C i).exists_loop (B i)
  exact s.bulk_ext (t.mono fun i ti => ti.rot' (h i))
    ((s.bulk_susp_iff (Eventually.of_forall h)).mp hb) hx

lemma bulk_right (t : ∀ᶠ i in U.f, (C i).ext (A i) (X i) (B i))
    (ha : s.Bulk A) (hx : s.Bulk X) : s.Bulk B := by
  choose S h using fun i => (C i).exists_susp (A i)
  exact s.bulk_ext (t.mono fun i ti => ti.rot (h i))
    hx ((s.bulk_susp_iff (Eventually.of_forall h)).mpr ha)

lemma tendsto_compact {E : Type*} [TopologicalSpace E] [Nonempty E]
    {f : I → E} {K : Set E} (hc : IsCompact K) (h : ∀ᶠ i in U.f, f i ∈ K) :
    Tendsto f U.f (𝓝 (limUnder U.f f)) := by
  obtain ⟨x, _, hx⟩ := hc.ultrafilter_le_nhds' (U.ultra.map f) h
  exact tendsto_nhds_limUnder ⟨x, hx⟩

namespace Bulk

variable {s}

lemma tendsto_mass (hx : s.Bulk X) : Tendsto (fun i => (s.d i).mass (X i)) U.f (𝓝 (s.mass X)) :=
  let ⟨_, hk⟩ := hx.mass
  tendsto_compact isCompact_Icc (hk.mono fun i hi => ⟨(s.d i).mass_nonneg _, hi⟩)

lemma tendsto_r (hx : s.Bulk X) (p : ℝ) :
    Tendsto (fun i => (s.d i).r p (X i)) U.f (𝓝 (s.r p X)) := by
  obtain ⟨k, hk⟩ := hx.mass
  exact tendsto_compact isCompact_Icc (hk.mono fun i hi =>
    ⟨(s.d i).r_nonneg p _, ((s.d i).r_le_mass p _).trans hi⟩)

lemma tendsto_Z (hx : s.Bulk X) : Tendsto (fun i => (s.d i).Z (X i)) U.f (𝓝 (s.Z X)) := by
  obtain ⟨k, hk⟩ := hx.mass
  apply tendsto_compact (isCompact_closedBall 0 k)
  filter_upwards [hk] with i hi
  exact mem_closedBall_zero_iff.mpr (((s.d i).norm_Z_le_mass _).trans hi)

lemma neg_iff (hx : s.Bulk X) : s.Neg X ↔ s.mass X = 0 :=
  ⟨tendsto_nhds_unique hx.tendsto_mass, fun h => by simpa [Neg, h] using hx.tendsto_mass⟩

end Bulk

lemma add (t : ∀ᶠ i in U.f, (C i).ext (A i) (X i) (B i))
    (ha : s.Bulk A) (hb : s.Bulk B) : s.Z X = s.Z A + s.Z B :=
  tendsto_nhds_unique_of_eventuallyEq (s.bulk_ext t ha hb).tendsto_Z
    (ha.tendsto_Z.add hb.tendsto_Z) (t.mono fun i ti => (s.d i).add ti)

lemma r_susp (h : ∀ᶠ i in U.f, (C i).susp (X i) (Y i)) (hx : s.Bulk X) (p : ℝ) :
    s.r (p + 1) Y = s.r p X :=
  tendsto_nhds_unique_of_eventuallyEq (((s.bulk_susp_iff h).mpr hx).tendsto_r _) (hx.tendsto_r _)
    (h.mono fun i hi => (s.d i).r_susp hi p)

lemma r_of_neg (t : ∀ᶠ i in U.f, (C i).ext (A i) (X i) (B i))
    (ha : s.Bulk A) (hx : s.Bulk X) (hn : s.Neg B) (p : ℝ) :
    s.r p X = s.r p A :=
  sub_eq_zero.mp (abs_nonpos_iff.mp <| le_of_tendsto_of_tendsto
    ((hx.tendsto_r p).sub (ha.tendsto_r p)).abs hn
    (t.mono fun i ti => (s.d i).abs_r_sub_left p ti))

end OAI.NumberTheory.Langlands.DSeries

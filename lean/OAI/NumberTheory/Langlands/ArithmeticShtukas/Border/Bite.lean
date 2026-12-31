module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.Profile.Cell
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# A bite of tape near a subgroup

Common angular geometry for the diagonal and punctured disk.
Single piece; angle schedule with extra tests. Dates constant on each bite,
box lower frequency exactly 1.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Border

open Set Filter TimeGroup _root_.MeasureTheory ArithmeticIntersections
open scoped Topology Pointwise

-- Abstract aperture. Later we take opens followed by a subgroup.
structure Bite (K : Type) [TopologicalSpace K] where
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1/50
  S : Set K
  opens : IsOpen S
  live : S.Nonempty

namespace Bite

open MeasureTheory.Langlands

variable {K : Type} [TopologicalSpace K] (b : Bite K)

def band : FBand (1/50) := ⟨0,b.δ,b.pos,by simpa using b.small⟩

lemma lower : b.band.lower = 1 := Real.exp_zero

def box {a : ℝ} (ha : 0 < a) : Box (1/50) := ⟨b.band,a,ha⟩

variable [MeasurableSpace K] [BorelSpace K]
lemma meas : MeasurableSet b.S := b.opens.measurableSet

variable [CompactSpace K]

def cell : Profile.Cell K :=
  ⟨rect 0 b.δ b.S,measurableSet_rect b.meas,isCompact_closure_rect⟩

lemma mem {z} : z ∈ b.cell ↔ z.1.toAdd ∈ Ioc 0 b.δ ∧ z.2 ∈ b.S := Iff.rfl

abbrev layer (a : ℝ) := b.cell.layer a

lemma inside {a} (ha : 0 ≤ a) {z} (hz : z ∈ b.cell) : b.layer a z = a := by
  rw [layer, Profile.Cell.coe_layer, indicator_of_mem hz,max_eq_left ha]

lemma outside {z} (hz : z ∉ b.cell) (a) : b.layer a z = 0 := by
  rw [layer, Profile.Cell.coe_layer, indicator_of_notMem hz]

lemma layer_mono : Monotone b.layer := by
  intro a c h z
  rw [layer,layer,Profile.Cell.coe_layer,Profile.Cell.coe_layer]
  by_cases hz : z ∈ b.cell
  · rw [indicator_of_mem hz, indicator_of_mem hz]; gcongr
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

lemma bar {a} (ha : 0 < a) : (b.box ha).bar b.meas = b.layer a := rfl

lemma layer_le_profile {a} (ha : 0 < a) : b.layer a ≤ (b.box ha).profile := by
  intro z
  by_cases hz : z ∈ b.cell
  · rw [b.inside ha.le hz]
    change _ ≤ Profile.bar 0 b.δ .univ a z
    rw [Profile.bar_mem _ _ (mem_rect.mpr ⟨(b.mem.mp hz).1,Set.mem_univ _⟩)]
    exact le_max_left _ _
  · rw [b.outside hz]
    exact Profile.nonneg ..

variable [Group K] [IsTopologicalGroup K]

def mass : ℝ := (kappa K).real b.cell

lemma mass_eq : b.mass = b.δ * (haarProb K).real b.S := by
  change (kappa K).real (rect 0 b.δ b.S) = _
  rw [kappa_real_rect, sub_zero, max_eq_left b.pos.le]

lemma mass_pos : 0 < b.mass := by
  rw [mass_eq]
  refine mul_pos b.pos ?_
  exact ENNReal.toReal_pos (b.opens.measure_pos _ b.live).ne' (measure_ne_top _ _)

lemma layer_mass (a) : (b.layer a).mass = max 0 a * b.mass := by
  change (Profile.bar 0 b.δ b.meas a).mass = _
  rw [Profile.mass_bar,b.mass_eq, sub_zero,max_eq_left b.pos.le,max_comm a,mul_comm]


def Stable (H : Subgroup K) : Prop :=
  ∀ h ∈ H, ∀ g, g*h ∈ b.S ↔ g ∈ b.S

lemma Stable.right {b : Bite K} {H} (hb : b.Stable H) {h} (hh : h ∈ H) (a : ℝ) :
    (b.layer a).right (1,h) = b.layer a := by
  ext z
  change b.layer a (z * (1,h)⁻¹) = b.layer a z
  rw [layer, Profile.Cell.coe_layer]
  have hm : z * (1,h)⁻¹ ∈ b.cell ↔ z ∈ b.cell := by
    rw [mem,mem]
    change (z.1 * (1 : Multiplicative ℝ)⁻¹).toAdd ∈ _ ∧ z.2 * h⁻¹ ∈ b.S ↔ _
    rw [inv_one, mul_one, hb _ (H.inv_mem hh)]
  by_cases hz : z ∈ b.cell
  · rw [indicator_of_mem (hm.mpr hz), indicator_of_mem hz]
  · rw [indicator_of_notMem (hm.not.mpr hz), indicator_of_notMem hz]

end Bite

variable {K : Type} [TopologicalSpace K] [Group K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {I : Type}

structure Focus (H : Subgroup K) (U : UFrame I) (b : I → Bite K) : Prop where
  stable (i) : (b i).Stable H
  tendsto : Tendsto (fun i => (b i).δ) U.f (𝓝 0)
  near {S : Set (TimeGroup K)} (hs : S ∈ 𝓝 1) :
    ∀ᶠ i in U.f, ∀ z ∈ (b i).cell, ∃ u ∈ S, ∃ h ∈ H, z = u * (1,h)

variable [IsTopologicalGroup K]

theorem chooseFocus [SecondCountableTopology K] (H : Subgroup K)
    (M : Type) {d : ℝ} (hd : 0 < d) :
    ∃ (I : Type) (U : UFrame I), U.CI ∧
      (∃ b : I → Bite K, Focus H U b ∧ ∀ i, (b i).δ < d) ∧
      (∃ v : I → Finset M, ∀ m, ∀ᶠ i in U.f, m ∈ v i) := by
  classical
  obtain ⟨Z,hZ,basis⟩ := (nhds_basis_opens (1 : K)).exists_antitone_subbasis
  let I := ℕ × Finset M
  let U : UFrame I := ⟨Ultrafilter.of atTop⟩
  have high (t : I) : ∀ᶠ i in U.f, t ≤ i :=
    (eventually_ge_atTop t).filter_mono (Ultrafilter.of_le atTop)
  have grow : Tendsto (fun i => i.1) U.f atTop :=
    tendsto_atTop.2 fun n => (high (n,∅)).mono fun _ h => h.1
  refine ⟨I,U,⟨_,grow⟩,?_,fun i => i.2,fun m => (high (0,{m})).mono
    fun i h => (show {m} ⊆ i.2 from h.2) (Finset.mem_singleton_self m)⟩
  let b (i : I) : Bite K := {
    δ := min (1/(i.1+1:ℝ)) (min (d/2) (1/50))
    pos := by positivity
    small := min_le_of_right_le (min_le_right ..)
    S := Z i.1 * (H : Set K)
    opens := (hZ _).2.mul_right
    live := ⟨_,(mul_mem_mul (hZ i.1).1 (show (1:K) ∈ (H : Set K) from H.one_mem))⟩ }
  have shrink : Tendsto (fun i => (b i).δ) U.f (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp grow)
      (fun i => (b i).pos.le) (fun i => min_le_left ..)
  refine ⟨b,⟨?_,shrink,?_⟩,fun i => lt_of_le_of_lt
    (min_le_of_right_le (min_le_left ..)) (half_lt_self hd)⟩
  · intro i
    have f {h g} (hh : h ∈ H) (hg : g ∈ (b i).S) : g*h ∈ (b i).S := by
      obtain ⟨u,hu,a,ha,rfl⟩ := hg
      exact ⟨u,hu,a*h,H.mul_mem ha hh,(mul_assoc ..).symm⟩
    intro h hh g
    exact ⟨fun h' => (mul_inv_cancel_right g h) ▸ f (H.inv_mem hh) h', f hh⟩
  · intro S hs
    change S ∈ 𝓝 ((1 : Multiplicative ℝ),(1 : K)) at hs
    rw [nhds_prod_eq] at hs
    obtain ⟨A,hA,B,hB,h⟩ := mem_prod_iff.mp hs
    obtain ⟨n,hn⟩ := basis.mem_iff.mp hB
    obtain ⟨l,r,⟨hl,hr⟩,hA'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (show (Multiplicative.ofAdd ⁻¹' A) ∈ 𝓝 (0:ℝ) from hA)
    filter_upwards [grow.eventually (eventually_ge_atTop n),
      shrink.eventually (gt_mem_nhds hr)] with i hi hi' z hz
    obtain ⟨⟨hz₁,hz₂⟩,u,hu,g,hg,e⟩ := (b i).mem.mp hz
    refine ⟨(z.1,u),h ⟨?_, hn (basis.antitone hi hu)⟩,g,hg,Prod.ext (mul_one _).symm e.symm⟩
    exact hA' ⟨hl.trans hz₁,hz₂.trans_lt hi'⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Border

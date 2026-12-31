module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxLower

/-!
# Integrating band estimates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Rows

structure Rates (J : TimeGroup G → ℝ≥0∞) (H : ℝ → Profile G → ℝ) : Prop where
  nonneg {a} (ha : 0 ≤ a) (k) : 0 ≤ H a k
  mono {a b} (ha : 0 ≤ a) (hb : a ≤ b) (k) : H a k ≤ H b k
  mono_right {a} (ha : 0 ≤ a) : Monotone (H a)
  add {a} (ha : 0 ≤ a) {u v : Profile G} (hu : u.Jordan) (hv : v.Jordan)
    (hd : Disjoint (support u) (support v)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in 𝓝[>] 0,
      H a (t • u) + H a (t • v) ≤ H a (t • (u+v)) + ε*t
  thin (z : TimeGroup G) {r : ℝ} (hr : ENNReal.ofReal r < J z) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ s in Packet.thin z, r*s.mass ≤ H a s.profile

variable {J : TimeGroup G → ℝ≥0∞} {H : ℝ → Profile G → ℝ}

def Paid (H : ℝ → Profile G → ℝ) (u : Profile G) (r : ℝ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ b < r, ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, b*t ≤ H a (t • u)

namespace Rates
variable (w : Rates J H)
include w

lemma paid_add {u v : Profile G} {r s : ℝ} (hu : u.Jordan) (hv : v.Jordan)
    (hd : Disjoint (support u) (support v))
    (h : Paid H u r) (h' : Paid H v s) :
    Paid H (u+v) (r+s) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, h'⟩ := h'
  have hm := ha.trans (le_max_left a b)
  refine ⟨_, hm, ?_⟩
  intro q hq
  let ε := (r+s-q)/3
  have he : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [h _ (sub_lt_self _ he), h' _ (sub_lt_self _ he), w.add hm hu hv hd he]
    with t ht ht' hu
  rw [show q = (r-ε)+(s-ε)-ε by dsimp [ε]; ring]
  linarith [w.mono ha (le_max_left a b) (t • u), w.mono hb (le_max_right a b) (t • v)]

lemma paid_sum {ι : Type} (u : ι → Profile G) (r : ι → ℝ)
    (hu : ∀ i, (u i).Jordan) (hd : Pairwise fun i j => Disjoint (support (u i)) (support (u j)))
    (h : ∀ i, Paid H (u i) (r i)) (s : Finset ι) :
    Paid H (∑ i ∈ s, u i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨0, le_rfl, fun b hb => Eventually.of_forall fun t =>
      (mul_nonpos_of_nonpos_of_nonneg hb.le t.coe_nonneg).trans (w.nonneg le_rfl _)⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine w.paid_add (hu _) (Profile.Jordan.sum fun j _ => hu j) ?_ (h i) ih
    rw [Set.disjoint_left]
    intro x hx hs
    apply hs
    rw [Profile.sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    exact notMem_support.mp (Set.disjoint_left.mp
      (hd (show i ≠ j from fun e => hi (e ▸ hj))) hx)

lemma paid_near (z : TimeGroup G) {r : ℝ} (hr : ENNReal.ofReal r < J z) :
    ∀ᶠ c in Cell.near z, ∀ (v : ℝ), 0 < v →
      Paid H (c.strip v) (r*(c.strip v).mass) := by
  obtain ⟨a, ha, hs⟩ := w.thin z hr
  filter_upwards [eventually_thin.mp hs] with c hc
  obtain ⟨δ, hδ, hb⟩ := Cell.eventually_tiny.mp hc
  intro v hv
  refine ⟨a, ha, ?_⟩
  intro b hb'
  have ht : ContinuousAt (fun t : ℝ≥0 => t.val * v) 0 := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (ht (gt_mem_nhds (show (0 : ℝ≥0).val * v < δ by simpa))),
    self_mem_nhdsWithin] with t ht ht'
  have hp : 0 < (t : ℝ) * v := mul_pos ht' hv
  have he : (Strip.mk c _ hp).profile = t • c.strip v := by
    ext x
    change c.strip _ x = _
    rw [Profile.smul_apply, Cell.strip_apply, Cell.strip_apply, max_eq_left hp.le,
      max_eq_left hv.le]
    by_cases hx : x ∈ c.set <;> simp [hx]
  have hi := hb _ hp ht
  rw [Strip.mass, he, Profile.mass_smul, mul_comm (t : ℝ), ← mul_assoc] at hi
  exact (mul_le_mul_of_nonneg_right hb'.le t.coe_nonneg).trans hi

variable [T2Space G] [SecondCountableTopology G]

lemma paid_minorant {k : Profile G} (hk : k.Jordan) (p : Profile G)
    (hp : ∀ z, ENNReal.ofReal (p z) ≤ J z * ENNReal.ofReal (k z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, p.mass - ε < r ∧ Paid H k r := by
  let P (c : Cell G) (d : ℝ) := ∃ v : ℝ, 0 < v ∧ (∀ z ∈ c.set, v ≤ k z) ∧
    Paid H (c.strip v) (c.strip d).mass
  have h : ∀ᵐ z ∂kappa G, ∀ d, 0 < d → d < p z → ∀ᶠ c in Cell.near z, P c d := by
    filter_upwards [hk] with z hz
    intro d hd hd'
    have hb := ((ENNReal.ofReal_lt_ofReal_iff (hd.trans hd')).mpr hd').trans_le (hp z)
    have hkz : 0 < k z := by
      by_contra! hi
      rw [ENNReal.ofReal_of_nonpos hi, mul_zero] at hb
      exact not_lt_of_ge bot_le hb
    have hq : ENNReal.ofReal (d / k z) < J z := by
      by_contra! hi
      apply hb.not_ge
      calc
        _ ≤ ENNReal.ofReal (d / k z) * ENNReal.ofReal (k z) := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul (div_pos hd hkz).le, div_mul_cancel₀ _ hkz.ne']
    obtain ⟨r, hr, hr'⟩ := exists_between hq
    have hr'' := ENNReal.ofReal_toReal (hr'.trans_le le_top).ne
    rw [← hr''] at hr hr'
    have hr := (show Monotone ENNReal.ofReal from fun _ _ => ENNReal.ofReal_le_ofReal).reflect_lt hr
    have hr₀ := (div_pos hd hkz).trans hr
    let v := d/r.toReal
    have hv : 0 < v := div_pos hd hr₀
    have hv' : v < k z := (div_lt_iff₀ hr₀).mpr ((div_lt_iff₀' hkz).mp hr)
    filter_upwards [Cell.eventually_closure_subset (hz (lt_mem_nhds hv')),
      w.paid_near z hr'] with c hc hc'
    refine ⟨v, hv, fun z' hz' => (hc (subset_closure hz')).le, ?_⟩
    have he : (c.strip d).mass = r.toReal*(c.strip v).mass := by
      rw [c.mass_strip, c.mass_strip, max_eq_left hd.le, max_eq_left hv.le]
      dsimp only [v]
      field_simp
    rw [he]
    exact hc' _ hv
  obtain ⟨B, hB, hB'⟩ := StripPack.exists_lower_sum p P h hε
  refine ⟨_, hB', ?_⟩
  choose v hv hv' hvp using hB
  let C : StripPack G := { B with
    strip := fun i => ⟨(B.strip i).cell, v i, hv i⟩
    disjoint := B.disjoint }
  have hle := C.profile_le (f := k) hv'
  have hdis : Pairwise fun i j =>
      Disjoint (support (C.strip i).profile) (support (C.strip j).profile) := by
    simp only [Strip.support_profile]
    exact C.disjoint
  have hh : Paid H C.profile B.profile.mass := by
    rw [B.mass_profile]
    exact w.paid_sum _ _ (fun i => (C.strip i).jordan_profile) hdis hvp _
  obtain ⟨a, ha, hh⟩ := hh
  refine ⟨a, ha, fun b hb => (hh b hb).mono fun t ht => ht.trans (w.mono_right ha ?_)⟩
  intro z
  rw [Profile.smul_apply, Profile.smul_apply]
  exact mul_le_mul_of_nonneg_left (hle z) t.coe_nonneg

/-- Integrate the thin-band lower bounds, without any uniformity in z. -/
lemma exists_le {k : Profile G} (hk : k.Jordan) {b : ℝ}
    (hb : ENNReal.ofReal b < ∫⁻ z, J z * ENNReal.ofReal (k z) ∂kappa G) :
    ∃ a, 0 ≤ a ∧ ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, b*t ≤ H a (t • k) := by
  rw [lintegral_eq_nnreal, lt_iSup_iff] at hb
  obtain ⟨s, hs⟩ := hb
  obtain ⟨hs, hs'⟩ := lt_iSup_iff.mp hs
  have hsupp : support (fun z => (s z : ℝ)) ⊆ support k := by
    intro z hz hne
    have h := hs z
    rw [hne, ENNReal.ofReal_zero, mul_zero, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at h
    exact hz (by simp [h])
  obtain ⟨C, hC⟩ := s.finite_range.bddAbove
  let p : Profile G := ⟨fun z => s z, ⟨s.measurable.coe_nnreal_real,
    k.hasCompactSupport.of_isClosed_subset isClosed_closure (closure_mono hsupp),
    C, by
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (s z).coe_nonneg]
      exact hC (mem_range_self z)⟩, fun z => (s z).coe_nonneg⟩
  have hp (z) : ENNReal.ofReal (p z) = (s z : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hbp : ENNReal.ofReal b < ENNReal.ofReal p.mass := by
    rw [Profile.mass, ofReal_integral_eq_lintegral_ofReal p.integrable
      (Eventually.of_forall p.nonneg)]
    simp only [hp]
    rwa [← SimpleFunc.lintegral_eq_lintegral] at hs'
  have he := (show Monotone ENNReal.ofReal from fun _ _ =>
    ENNReal.ofReal_le_ofReal).reflect_lt hbp
  obtain ⟨r, hr, a, ha, h⟩ := w.paid_minorant hk p (by simpa only [hp] using hs)
    (sub_pos.mpr he)
  exact ⟨a, ha, h _ (by linarith)⟩

end Rates
end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

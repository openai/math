module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Wrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Wrap the cap on an A-branch

Bend the optical marker through the chamber layer. Reset to a cap
on the fold. Then widen it again for attachment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set Quiet Host
open scoped _root_.ContDiff Topology

/-! ## Optical facts -/

namespace Bend
open Bichar Eikonal
open scoped _root_.Matrix Matrix.Norms.Elementwise

section

variable {g : Met} {u : V 4 → ℝ} {p : V 4}

lemma optical_iff (hs : Sliced (g p)) :
    Optical g (-u) p ↔
      let v := Coord.gradUp g u p
      0 < v 0 ∧ bil (g p) v v = 0 := by
  have hg : grad (-u) p = -grad u p := funext fun _ => pd_neg
  change _ ↔ 0 < ((g p)⁻¹ *ᵥ grad u p) 0 ∧
    bil (g p) ((g p)⁻¹ *ᵥ grad u p) ((g p)⁻¹ *ᵥ grad u p) = 0
  rw [Optical, hg, bil_neg_neg, Matrix.mulVec_neg, Pi.neg_apply, neg_lt_zero,
    bil_raise hs.isSymm hs.det_ne, and_comm]

lemma spatial (hs : Sliced (g p)) (ho : Optical g u p) :
    sp (grad u p) ≠ 0 := by
  apply hs.sp_ne_zero_of_null ho.1
  intro h
  have := ho.2
  rw [h, Matrix.mulVec_zero] at this
  exact lt_irrefl _ this

lemma advances (hs : Sliced (g p)) (ho : Optical g u p) {b}
    (ht : (Cone.ofSlice (g p)).temporal (grad b p)) :
    0 < fderiv ℝ b p (direction g u p) := by
  have h0 : direction g u p 0 = 1 := inv_mul_cancel₀ ho.2.ne
  have hc : (Cone.ofSlice (g p)).causal (direction g u p) := by
    rw [hs.causal_iff, h0]
    refine ⟨?_, zero_le_one⟩
    unfold direction
    simp only [bil_smul_left, bil_smul_right, bil_raise hs.isSymm hs.det_ne, ho.1,
      mul_zero, le_refl]
  rw [fderiv_apply_eq_sum_pd]
  change 0 < direction g u p ⬝ᵥ grad b p
  rw [dotProduct_comm]
  exact ht _ hc (ne_of_apply_ne (fun v => v 0) (h0 ▸ one_ne_zero))

lemma optical_congr {v} (he : u =ᶠ[𝓝 p] v) (ho : Optical g v p) :
    Optical g u p := by
  have : grad u p = grad v p := by
    funext i
    change pd i u p = pd i v p
    rw [pd, pd, he.fderiv_eq]
  rw [Optical, this]
  exact ho

end

lemma sign_prop {a b : ℝ} (h : Sign a b) : ∃ c : ℝ, 0 < c ∧ a = c * b := by
  rcases lt_trichotomy b 0 with hn|rfl|hp
  · exact ⟨_, div_pos_of_neg_of_neg (h.2.mpr hn) hn, (div_mul_cancel₀ a hn.ne).symm⟩
  · exact ⟨1, one_pos, by rw [h.zero.mpr rfl, mul_zero]⟩
  · exact ⟨_, div_pos (h.1.mpr hp) hp, (div_mul_cancel₀ a hp.ne').symm⟩

/-! ## Preparing the layer -/

def face (L : Layer) : Set (V 4) := {p | p ∈ L.U ∧ L.χ p = 0}

/-- A layer reaches from its bottom to the seam with the quiet leg. -/
structure Joint (L : Layer) (k : ℕ) (m R : ℝ) (d e : Data)
    (c : Cartan.Cap) (K : Set (V 4)) (h : V 4 → ℝ) (α : V 3 → ℝ) : Prop where
  order : 2 ≤ k
  layer : L.Fine (k + 10) R d e
  side : L.Horizon (k + 10) α
  leg : Future (k + 10 : ℕ) m R d α 0 c K h
  seam : L.Meets c K

namespace Joint

variable {L : Layer} {k : ℕ} {m R : ℝ} {d e : Data}
  {c : Cartan.Cap} {K : Set (V 4)} {h : V 4 → ℝ} {α : V 3 → ℝ}
  (j : Joint L k m R d e c K h α) {p : V 4} {y : V 3}

include j

lemma compact : IsCompact (face L) := by
  refine j.layer.compact.of_isClosed_subset
    (isClosed_iff_frequently.mpr fun p hp => ?_) (fun _ h => h.1)
  have hu := j.layer.compact.isClosed.mem_of_frequently_of_tendsto
    (hp.mono fun _ h => h.1) tendsto_id
  refine ⟨hu, hu.2.eq_or_lt.resolve_right ?_ |>.symm⟩
  intro hpos
  obtain ⟨_, hq, hh⟩ := (hp.and_eventually (j.layer.positive hu.1 hpos)).exists
  exact hh.ne hq.2.symm

lemma exterior (hy : L.D ≤ rad y) : 0 < α y := by
  obtain ⟨hb, -, hχ⟩ := (j.layer.outside hy).self_of_nhds
  rw [Layer.base, hb] at hχ
  exact (j.side.sign y).1.mp hχ

lemma inside (hp : p ∈ face L) : rad (sp p) < L.D := by
  refine lt_of_not_ge fun hb => ?_
  obtain ⟨hb, -, hχ⟩ := (j.layer.outside hb).self_of_nhds
  have ht := hp.1.1.2
  have he : L.b (sp p) = p 0 :=
    le_antisymm ht.1 (le_trans ht.2 hb.ge)
  rw [Layer.base, he, tx_sp, hp.2] at hχ
  exact lt_irrefl _ hχ

lemma at_zero (hy : α y = 0) : tx 0 y ∈ face L := by
  have hD : rad y < L.D := lt_of_not_ge fun h => (j.exterior h).ne' hy
  have hz := (j.side.sign y).zero.mpr hy
  exact ⟨⟨j.layer.seam_slab hD.le, hz.ge⟩, hz⟩

lemma joint (hy : tx 0 y ∈ L.U) : tx 0 y ∈ K := by
  have hD := hy.1.1
  rw [sp_tx] at hD
  exact j.leg.bottom.mpr
    ⟨by linarith only [j.layer.small, hD, rad_nonneg y],
      (j.side.sign y).nonneg.mp hy.2⟩

lemma optL (p) (hp : p ∈ face L) :
    ∀ᶠ q in 𝓝 p, (-L.χ) q = 0 → Optical L.g (-L.χ) q := by
  filter_upwards [j.layer.vacuum hp.1, j.side.sheet hp.1 hp.2]
    with q hg hs hz
  exact (optical_iff hg.2.1).mpr (hs.2 (neg_eq_zero.mp hz))

lemma optK (hy : tx 0 y ∈ face L) :
    Solution L.g (-h) (tx 0 y) ∧ ContDiffAt ℝ (k + 2) (-h) (tx 0 y) := by
  have hv := j.layer.vacuum hy.1
  have hk := j.joint hy.1
  have he := (j.side.sign y).zero.mp hy.2
  have ho := j.leg.optical hk ((j.leg.band he.ge he.le).self_of_nhds.trans he).le
  have hD := hy.1.1.1
  rw [sp_tx] at hD
  have h2 : (2 : ℕ∞ω) ≤ ((k + 10 : ℕ) : ℕ∞ω) := by
    exact_mod_cast (by omega : 2 ≤ k + 10)
  have hr : Regular L.g (tx 0 y) :=
    ⟨hv.self_of_nhds.1.of_le h2, hv.mono fun _ h => h.2.1⟩
  have hc := ho.self_of_nhds.1.neg
  refine ⟨⟨hr, hc.of_le h2, ?_⟩, hc.of_le (by exact_mod_cast (by omega : k + 2 ≤ k + 10))⟩
  filter_upwards [ho, hr.sliced_near, (j.seam y hD hk).2] with q hout hs he
  apply (optical_iff hs).mpr
  unfold Coord.gradUp
  rw [← he.1]
  exact hout.2

lemma slice (y) (hy : tx 0 y ∈ face L) :
    let A := (-h) ∘ tx 0
    ContDiffAt ℝ (k + 2) A y ∧ grad A y ≠ 0 ∧
      ∀ᶠ x in 𝓝 y, ∃ c : ℝ, 0 < c ∧ A x = c * (-L.χ) (tx 0 x) := by
  obtain ⟨ho, hc⟩ := j.optK hy
  refine ⟨hc.comp _ (contDiffAt_const.tx contDiffAt_id), ?_, ?_⟩
  · have he : grad ((-h) ∘ tx 0) y = sp (grad (-h) (tx 0 y)) :=
      funext fun _ => pd_tx_right (ho.cd.differentiableAt (by norm_num)) _
    rw [he]
    exact spatial ho.regular.sliced ho.optical_near.self_of_nhds
  · have hz := (j.side.sign y).zero.mp hy.2
    filter_upwards [j.leg.band hz.ge hz.le] with x hx
    apply sign_prop
    rw [Function.comp_apply, Pi.neg_apply, hx]
    exact (j.side.sign x).symm.neg

omit j in
lemma from_below {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) (hn : 0 ≤ f t)
    (hp : f t = 0 → 0 < d) : ∀ᶠ s in 𝓝 t, t ≤ s → 0 ≤ f s := by
  rcases hn.eq_or_lt with he|hl
  · filter_upwards [eventually_nhdsWithin_iff.mp
      (hf.tendsto_slope.eventually (lt_mem_nhds (hp he.symm)))] with s hs h
    rcases h.eq_or_lt with rfl|hlt
    · exact hn
    specialize hs hlt.ne'
    rw [slope_def_field, ← he, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hs
    exact hs.le
  · exact (hf.continuousAt.eventually (lt_mem_nhds hl)).mono fun _ h _ => h.le

/-- Stay on the closed layer while following a sheet generator.
At the bottom the generator moves in strictly. -/
lemma stay (p) (hp : p ∈ face L) (_ : p 0 ≠ 0) (f : ℝ → V 4) (he : f (p 0) = p)
    (hf : HasDerivAt f (direction L.g (-L.χ) p) (p 0)) :
    ∀ᶠ t in 𝓝 (p 0), t ∈ uIcc 0 (p 0) → f t 0 = t →
      (-L.χ) (f t) = 0 → f t ∈ face L := by
  have h1 : ((k + 10 : ℕ) : ℕ∞ω) ≠ 0 := by
    exact_mod_cast (by omega : k + 10 ≠ 0)
  have hb : DifferentiableAt ℝ L.floorTime p :=
    (differentiableAt_apply _ _).sub
      ((j.layer.cd.differentiable h1 _).comp p
        (contDiff_sp.differentiable h1 p))
  have hd := HasFDerivAt.comp_hasDerivAt _ (l := L.floorTime)
    (l' := fderiv ℝ L.floorTime p) (by rw [he]; exact hb.hasFDerivAt) hf
  have inside : Tendsto f (𝓝 (p 0)) (𝓝 p) := by
    simpa only [ContinuousAt, he] using hf.continuousAt
  have hbpos : ∀ᶠ t in 𝓝 (p 0), p 0 ≤ t → 0 ≤ L.floorTime (f t) := by
    apply from_below hd
    · rw [Function.comp_apply, he]
      exact sub_nonneg.mpr hp.1.1.2.1
    · rw [Function.comp_apply, he, Layer.floorTime, sub_eq_zero]
      intro heq
      have hs := (j.layer.vacuum hp.1).self_of_nhds.2.1
      have ho := (j.optL p hp).self_of_nhds (neg_eq_zero.mpr hp.2)
      apply advances hs ho
      have ee : L.base (sp p) = p := by rw [Layer.base, ← heq, tx_sp]
      have ht := j.layer.temporal (y := sp p)
      rw [ee] at ht
      exact ht hp.1
  have hd : ∀ᶠ t in 𝓝 (p 0), rad (sp (f t)) < L.D := inside.eventually
    ((continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds (j.inside hp)))
  filter_upwards [hbpos, hd] with t hb hD ht het hz
  rw [uIcc_of_ge hp.1.1.2.2] at ht
  have h0 : L.χ (f t) = 0 := neg_eq_zero.mp hz
  exact ⟨⟨⟨hD.le, sub_nonneg.mp (hb ht.1), het.le.trans ht.2⟩, h0.ge⟩, h0⟩

/-! ## Solving through the layer -/

structure Lower (k : ℕ) (L : Layer) (f h : V 4 → ℝ) : Prop where
  inside (p : V 4) : rad (sp p) ≤ L.D → Sign (f p) (L.χ p)
  outside (p : V 4) : L.D < rad (sp p) → 0 < f p
  optical {p : V 4} : p ∈ face L → ∀ᶠ q in 𝓝 p, Optical L.g (-f) q
  scale {p : V 4} : p ∈ face L → ∃ μ : V 4 → ℝ, ContDiffAt ℝ k μ p ∧ 0 < μ p ∧ f =ᶠ[𝓝 p] μ * L.χ
  agrees {y : V 3} : tx 0 y ∈ face L → f =ᶠ[𝓝 (tx 0 y)] h

lemma solve [Eikonal.API] : ∃ f, Lower k L f h := by
  have hk : (1 : ℕ∞ω) ≤ k := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) j.order)
  have hle : (k : ℕ∞ω) + 2 ≤ ((k + 10 : ℕ) : ℕ∞ω) := by
    exact_mod_cast (by omega : k + 2 ≤ k + 10)
  obtain ⟨u, μ, hu, he⟩ := API.surface (F := -L.χ) hk (WithTop.coe_le_coe.mpr le_top)
    j.compact (fun _ hp => neg_eq_zero.mpr hp.2)
    (fun _ hp => (j.layer.vacuum hp.1).self_of_nhds.1.of_le hle)
    (fun _ hp => (j.layer.vacuum hp.1).mono fun _ h => h.2.1)
    (fun _ hp => ((j.side.sheet hp.1 hp.2).self_of_nhds.1.of_le hle).neg)
    j.optL j.stay j.slice
  let f p :=
    if rad (sp p) ≤ L.D then (if 0 < μ p then μ p else 1) * L.χ p else 1
  have hf (p) (hp : p ∈ face L) : f =ᶠ[𝓝 p] μ * L.χ := by
    obtain ⟨-, -, hc, hpos, -⟩ := hu p hp
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos),
      (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds (j.inside hp))]
      with q hpos hq
    exact (ite_eq_left hq.le).trans (congrArg (· * L.χ q) (ite_eq_left hpos))
  have hfu (p) (hp : p ∈ face L) : -f =ᶠ[𝓝 p] u := by
    refine EventuallyEq.trans ?_ (hu p hp).2.2.2.2.symm
    rw [mul_neg]
    exact (hf p hp).neg
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [show f p = _ from ite_eq_left hp]
    have hpos : 0 < (if 0 < μ p then μ p else 1) := by split <;> positivity
    exact ⟨mul_pos_iff_of_pos_left hpos, by rw [← not_le, mul_nonneg_iff_of_pos_left hpos, not_le]⟩
  · exact fun p hp => (show f p = 1 from ite_eq_right hp.not_ge).symm ▸ one_pos
  · intro p hp
    filter_upwards [(hfu p hp).eventuallyEq_nhds, (hu p hp).1.optical_near]
      with _ he ho
    exact optical_congr he ho
  · exact fun hp => ⟨μ, (hu _ hp).2.2.1, (hu _ hp).2.2.2.1, hf _ hp⟩
  · intro y hy
    simpa using ((hfu _ hy).trans
      (API.unique (hu _ hy).1 (j.optK hy).1 (he y hy))).neg

/-! ## Two sides of the marker -/

variable {f : V 4 → ℝ} (hf : Lower k L f h)
include hf

lemma sign_lower (hp : p ∈ L.U) :
    ∀ᶠ q in 𝓝 p, Sign (f q) (L.χ q) := by
  rcases hp.2.eq_or_lt with hz|hz
  · have hD := j.inside ⟨hp, hz.symm⟩
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hD)]
      with q hq
    exact hf.inside q hq.le
  · filter_upwards [j.layer.positive hp.1 hz] with q hq
    rcases le_or_gt (rad (sp q)) L.D with hi|ho
    · exact hf.inside q hi
    · exact Sign.of_pos (hf.outside q ho) hq

lemma sign_seam (hy : tx 0 y ∈ K) :
    ∀ᶠ q in 𝓝 (tx 0 y), Sign (f q) (h q) := by
  rcases (j.leg.bottom.mp hy).2.eq_or_lt with hz|hz
  · filter_upwards [hf.agrees (j.at_zero hz.symm)] with _ he
    rw [he]
    exact Sign.refl _
  · have pos : ∀ᶠ q in 𝓝 (tx 0 y), 0 < f q := by
      rcases le_or_gt (rad y) L.D with hi|ho
      · have hs := j.layer.seam_slab hi
        have hp := (j.side.sign y).1.mpr hz
        filter_upwards [j.sign_lower hf ⟨hs, hp.le⟩, j.layer.positive hs hp] with q he hq
        exact he.1.mpr hq
      · have hD : L.D < rad (sp (tx 0 y)) := by rwa [sp_tx]
        filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds hD)]
          with q hq
        exact hf.outside q hq
    filter_upwards [pos, j.leg.outside hy (j.leg.off_band hy hz)] with _ h₁ h₂
    exact Sign.of_pos h₁ h₂

def patch (f h : V 4 → ℝ) (p : V 4) :=
  if p 0 ≤ 0 then f p else h p

lemma signL (hp : p ∈ L.U) :
    ∀ᶠ q in 𝓝 p, Sign (patch f h q) (L.χ q) := by
  rcases hp.1.2.2.eq_or_lt with hz|hn
  · have seam : ∀ᶠ q in 𝓝 p, Sign (f q) (h q) := by
      have he : tx 0 (sp p) = p := by rw [← hz, tx_sp]
      rw [← he]
      exact j.sign_seam hf (j.joint (he.symm ▸ hp))
    filter_upwards [seam, j.sign_lower hf hp] with q he hs
    rw [patch]
    split
    · exact hs
    · exact he.symm.trans hs
  · filter_upwards [(continuous_apply _).continuousAt.eventually (gt_mem_nhds hn),
      j.sign_lower hf hp] with q ht hs
    rwa [patch, ite_eq_left ht.le]

lemma patchK (hp : p ∈ K) :
    (∀ᶠ q in 𝓝 p, Sign (patch f h q) (h q)) ∧
      (h p = 0 → patch f h =ᶠ[𝓝 p] h) := by
  rcases ((j.leg.local_iff hp).self_of_nhds.mp hp).1.eq_or_lt with hz|ht
  · obtain ⟨y, rfl⟩ : ∃ y, p = tx 0 y := ⟨sp p, by rw [hz, tx_sp]⟩
    constructor
    · filter_upwards [j.sign_seam hf hp] with q hs
      rw [patch]
      split
      · exact hs
      · exact Sign.refl _
    · intro hh
      have hzero := (j.leg.bottom.mp hp).2.eq_or_lt.resolve_right
        (fun hpos => (j.leg.off_band hp hpos).ne' hh)
      filter_upwards [hf.agrees (j.at_zero hzero.symm)] with q he
      rw [patch, he, ite_self]
  · have he : patch f h =ᶠ[𝓝 p] h :=
      ((continuous_apply _).continuousAt.eventually (lt_mem_nhds ht)).mono
        fun _ h => ite_eq_right h.not_ge
    exact ⟨he.mono fun _ he => he.symm ▸ Sign.refl _, fun _ => he⟩

omit j in
lemma patchL (hp : p ∈ face L) : patch f h =ᶠ[𝓝 p] f := by
  rcases hp.1.1.2.2.eq_or_lt with hz|hn
  · obtain ⟨y, rfl⟩ : ∃ y, p = tx 0 y := ⟨sp p, by rw [← hz, tx_sp]⟩
    filter_upwards [hf.agrees hp] with q he
    rw [patch, ← he, ite_self]
  · filter_upwards [(continuous_apply _).continuousAt.eventually (gt_mem_nhds hn)]
      with _ ht
    exact ite_eq_left ht.le

/-! ## Reset -/

lemma reset : L.ResetMark (patch f h ∘ L.base) := by
  have hbase y : (patch f h ∘ L.base) y = f (L.base y) :=
    ite_eq_left (j.layer.nonpos y)
  have hs y : Sign ((patch f h ∘ L.base) y) (L.χ (L.base y)) := by
    rw [hbase]
    rcases le_or_gt (rad y) L.D with hi|ho
    · exact hf.inside _ (by rwa [L.sp_base])
    · exact Sign.of_pos (hf.outside _ (by rwa [L.sp_base]))
        (j.layer.outside ho.le).self_of_nhds.2.2
  refine ⟨hs, ?_⟩
  intro y he
  have hz := (hs y).zero.mp he
  have hi : rad y < L.D :=
    lt_of_not_ge fun ho => (j.layer.outside ho).self_of_nhds.2.2.ne' hz
  have hp : L.base y ∈ face L :=
    ⟨⟨j.layer.base_slab hi.le, hz.ge⟩, hz⟩
  obtain ⟨μ, hc, hpos, hμ⟩ := hf.scale hp
  have hk : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := j.order; omega)
  have hle : (k : ℕ∞ω) ≤ ((k + 10 : ℕ) : ℕ∞ω) := by
    exact_mod_cast Nat.le_add_right k 10
  have hb : ContDiffAt ℝ k L.base y :=
    (j.layer.cd.of_le hle).contDiffAt.tx contDiffAt_id
  have hm := (hc.comp y hb).differentiableAt hk
  have hg := (j.side.sheet hp.1 hp.2).self_of_nhds.1.of_le hle
  have he : patch f h ∘ L.base =ᶠ[𝓝 y] (μ ∘ L.base) * (L.χ ∘ L.base) := by
    filter_upwards [hb.continuousAt.eventually hμ] with z he
    exact (hbase z).trans he
  refine ⟨_, hpos, ?_⟩
  rw [he.fderiv_eq, fderiv_mul hm ((hg.comp y hb).differentiableAt hk),
    Function.comp_apply, Function.comp_apply, hz, zero_smul, add_zero]

omit hf in
lemma bends [Eikonal.API] : ∃ J, Bend k L K h J := by
  obtain ⟨f, hf⟩ := j.solve
  refine ⟨patch f h, j.signL hf, fun hp => (j.patchK hf hp).1,
    fun hp => (j.patchK hf hp).2, ?_, j.reset hf⟩
  intro p hp hz
  have hf' : p ∈ face L := ⟨hp, hz⟩
  obtain ⟨μ, hc, _, he⟩ := hf.scale hf'
  have hle : (k : ℕ∞ω) ≤ ((k + 10 : ℕ) : ℕ∞ω) := by
    exact_mod_cast Nat.le_add_right k 10
  have hg := (j.side.sheet hp hz).self_of_nhds.1.of_le hle
  have hj := patchL hf hf'
  have cd := (hc.mul hg).congr_of_eventuallyEq (hj.trans he)
  filter_upwards [hj.eventuallyEq_nhds, cd.eventually (by simp), j.layer.vacuum hp,
    hf.optical hf'] with _ he hc hv ho
  exact ⟨hc, (optical_iff hv.2.1).mp (optical_congr he.neg ho)⟩

end Joint

public theorem maker [Eikonal.API] : BendAPI where
  joint hk := fun hl hs hq he => Joint.bends ⟨hk, hl, hs, hq, he⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Bend.maker

end Bend

/-! ## Returning to a regular aperture marker -/

namespace Hull

section

variable {k : ℕ} {m R : ℝ} {d : Data} {c : Cartan.Cap} {K : Set (V 4)}
  {h : V 4 → ℝ} {α : V 3 → ℝ} (leg : Future k m R d α 0 c K h)

include leg

lemma regular_face {x} (hx : α x = 0) : ContDiffAt ℝ k α x := by
  obtain ⟨hp, hz⟩ := leg.mem_of_band hx.ge hx.le
  have hc := (leg.optical hp hz).self_of_nhds.1
  exact (hc.comp _ (contDiffAt_const.tx contDiffAt_id)).congr_of_eventuallyEq
    ((leg.band hx.ge hx.le).mono fun _ h => h.symm)

/-- Blend to ±1 off a compact neighborhood of the marked sheet. -/
lemma regular_marker (hoff : ∀ x, α x ≠ 0 → ∀ᶠ y in 𝓝 x, Sign (α y) (α x)) :
    ∃ β, Future k m R d β 0 c K h ∧ ContDiff ℝ k β ∧
      (∀ x, R ≤ rad x → β x = 1) ∧ (∀ x, Sign (β x) (α x)) ∧
      ∀ x, α x = 0 → β =ᶠ[𝓝 x] α := by
  have hr (x) (hx : α x = 0) : rad x < R :=
    lt_of_not_ge fun h => (leg.outer_α h).ne' hx
  have hc : IsCompact {x | α x = 0} := by
    refine (isCompact_rad_le R).of_isClosed_subset
      (isClosed_iff_frequently.mpr fun x hx => ?_) (fun x hx => (hr x hx).le)
    by_contra hn
    obtain ⟨y, hy, hs⟩ := (hx.and_eventually (hoff x hn)).exists
    exact hn (hs.zero.mp hy)
  obtain ⟨u, hu, hub, h1, h0⟩ := cutoff (P := fun x => ContDiffAt ℝ k α x ∧ rad x < R) hc
    (fun x hx => ((regular_face leg hx).eventually (by simp)).and
      (continuous_rad.continuousAt.eventually (gt_mem_nhds (hr x hx))))
  let β x := u x * α x + (1 - u x) * Real.sign (α x)
  have he x (hx : α x = 0) : β =ᶠ[𝓝 x] α := by
    filter_upwards [h1 x hx] with y hy
    simp [β, hy]
  have hs x : Sign (β x) (α x) := by
    rcases (hub x).2.eq_or_lt with eq|lt
    · simp [β, eq, Sign.refl]
    rcases lt_trichotomy (α x) 0 with hn|hz|hp
    · exact Sign.of_neg
        (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (hub x).1 hn.le)
          (mul_neg_of_pos_of_neg (sub_pos.mpr lt) ((Sign.sign_real _).2.mpr hn))) hn
    · rw [(he x hz).self_of_nhds]; exact Sign.refl _
    · exact Sign.of_pos
        (add_pos_of_nonneg_of_pos (mul_nonneg (hub x).1 hp.le)
          (mul_pos (sub_pos.mpr lt) ((Sign.sign_real _).1.mpr hp))) hp
  refine ⟨β, ?_, contDiff_iff_contDiffAt.mpr ?_, ?_, hs, he⟩
  · exact {
      leg with
      bottom := by intro x; rw [leg.bottom, (hs x).nonneg]
      band := by
        intro x lo hi
        have hx := (hs x).zero.mp (le_antisymm hi lo)
        filter_upwards [leg.band hx.ge hx.le, he x hx] with _ h h'
        exact h.trans h'.symm
      off_band := fun hx ha => leg.off_band hx ((hs _).1.mp ha)
      outer_α := fun hr => (hs _).1.mpr (leg.outer_α hr) }
  · intro x
    by_cases hx : α x = 0
    · exact (regular_face leg hx).congr_of_eventuallyEq (he x hx)
    have hc : ContDiffAt ℝ k (fun y => Real.sign (α y)) x :=
      contDiffAt_const.congr_of_eventuallyEq ((hoff x hx).mono fun _ h => Sign.iff_sign.mp h)
    rcases h0 x with ⟨ha, -⟩|hz
    · have hc' : ContDiffAt ℝ k u x := hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      exact (hc'.mul ha).add ((contDiffAt_const.sub hc').mul hc)
    · apply hc.congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      simp [β, hy]
  · intro x hx
    have hz := (h0 x).resolve_left (fun h => h.2.not_ge hx)
    simp [β, hz.self_of_nhds, Real.sign_of_pos (leg.outer_α hx)]

end

section

variable {L : Layer} {k : ℕ} {m R : ℝ} {d e : Data} {α : V 3 → ℝ}

lemma sign_base (hl : L.Fine k R d e) (x) (hx : L.χ (L.base x) ≠ 0) :
    ∀ᶠ y in 𝓝 x, Sign (L.χ (L.base y)) (L.χ (L.base x)) := by
  rcases le_total L.D (rad x) with ho|hi
  · filter_upwards [hl.outside ho] with _ hy
    exact Sign.of_pos hy.2.2 (hl.outside ho).self_of_nhds.2.2
  · have hc : ContinuousAt L.base x := hl.cd.continuous.continuousAt.tx continuousAt_id
    rcases hx.lt_or_gt with hn|hp
    · exact (hc.eventually (hl.negative (hl.base_slab hi) hn)).mono fun _ h => Sign.of_neg h hn
    · exact (hc.eventually (hl.positive (hl.base_slab hi) hp)).mono fun _ h => Sign.of_pos h hp

lemma regular_base (hl : L.Fine k R d e) (hs : L.Horizon k α)
    {x} (hx : L.χ (L.base x) = 0) :
    ContDiffAt ℝ k (L.χ ∘ L.base) x := by
  have hi : rad x < L.D :=
    lt_of_not_ge fun ho => (hl.outside ho).self_of_nhds.2.2.ne' hx
  have hc : ContDiffAt ℝ k L.base x := hl.cd.contDiffAt.tx contDiffAt_id
  exact (hs.sheet ⟨hl.base_slab hi.le, hx.ge⟩ hx).self_of_nhds.1.comp x hc

open World

/-- A quiet leg can be capped back down to the fold. The given
section through zero in fold labels must match the chamber horizon;
then the result is already wrapped for going to the middle. -/
lemma wrap [CapAPI] {c : Cartan.Cap} {K h f} {x : V 3 ≃ₜ V 3}
    (hk : 10 ≤ k) (hm : 0 < m) (hR : 1 < R)
    (hl : L.Fine (k + 100) R d e)
    (hs : L.Horizon (k + 100) α)
    (hq : Future (k + 100 : ℕ) m R d α 0 c K h)
    (ha : Aligned m R c)
    (he : L.Meets c K)
    (ht : e.StaticEnd m R)
    (hx : Marking x)
    (id : ∀ z, R ≤ rad z → ∀ᶠ w in 𝓝 z, x w = w)
    (radius : ∀ θ, rad θ = 1 → f θ ∈ Icc rim stop)
    (sign : ∀ z, Sign (L.χ (L.base (x z))) (lip f z))
    (trans : ∀ z, L.χ (L.base (x z)) = 0 →
      0 < fderiv ℝ ((L.χ ∘ L.base) ∘ x) z z) :
    ∃ β, Wrapped k m R f e x β := by
  obtain ⟨c, K, h, b, hq, ha, hr⟩ := CapAPI.future hk hl hs hq ha he
  have hoff y (hy : b y ≠ 0) : ∀ᶠ v in 𝓝 y, Sign (b v) (b y) := by
    filter_upwards [sign_base hl y ((hr.sign y).zero.not.mp hy)] with v hv
    exact (hr.sign v).trans (hv.trans (hr.sign y).symm)
  obtain ⟨β, leg, cd, outer, same, near⟩ := regular_marker hq hoff
  refine ⟨β, hx, id, hR, hm, radius,
    (fun z => ((same _).trans (hr.sign _)).trans (sign z)), ?_,
    cd, ⟨1, one_pos, fun _ hy => (outer _ hy).ge⟩, ⟨c, K, h, leg, ha⟩, ht⟩
  intro z hz
  have hb := (same _).zero.mp hz
  have hw := (hr.sign _).zero.mp hb
  have hx' := hx.cd.differentiable (by simp) z
  have hk₁ : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk₂ : ((k + 100 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨a, hpos, hd⟩ := hr.grad hb
  have hu := trans z hw
  rw [fderiv_comp z ((regular_base hl hs hw).differentiableAt hk₂) hx'] at hu
  rw [fderiv_comp z (cd.differentiable hk₁ _) hx', (near _ hb).fderiv_eq, hd]
  exact mul_pos hpos hu

end

/-! ## Widening for a deck -/

/-- In the case of an empty layer, we can use the optical label
itself. We clip to a pocket with positive-width reserves on
both sides. -/
lemma bow_ok {v : Kite} {k : ℕ} (ok : v.Ok k) (empty : v.L = Layer.empty)
    (cd : ContDiff ℝ k v.h)
    (neg : v.α (v.x 0) < 0)
    (trans : ∀ z, v.α (v.x z) ∈ Icc 0 v.a → 0 < fderiv ℝ (v.α ∘ v.x) z z) :
    (bow v.a v.h).Ok v k := by
  let G := bow v.a v.h
  have ha := ok.width.1
  have step : G.low < G.lo := by dsimp [G, bow]; linarith only [ha]
  have c : ContDiff ℝ k G.l := contDiff_const.sub cd
  have core : v.core = v.K := by rw [Kite.core, empty, Layer.empty_U, union_empty]
  have mark (z) : v.mark z = tx 0 (v.x z) := by rw [Kite.mark, empty]; rfl
  have band {p} (hp : G.low ≤ G.l p) : v.h p ≤ v.a := by
    change -2 * v.a / 5 ≤ v.a/2 - v.h p at hp
    linarith only [ha, hp]
  have mem {p} (hp : p ∈ G.pocket v) : p ∈ v.K := core ▸ hp.1
  have future := ok.future
  have optical {p} (hp : p ∈ G.pocket v) (lo : G.lo ≤ G.l p) :
      ∀ᶠ q in 𝓝 p, Outflow v.c (-G.l) q := by
    filter_upwards [future.optical (mem hp) (band (step.le.trans lo))] with q h
    have he : -G.l = fun p => v.h p - v.a / 2 := by
      funext p; exact neg_sub _ _
    rw [he, Outflow, grad_sub]
    exact h.2
  change G.Ok v _
  refine {
    order := ?_
    neg := ?_
    cont := fun _ => .of_forall fun _ => c.continuous.continuousAt
    cd := fun _ _ => c.contDiffAt
    off_layer := ?_
    off_quiet := ?_
    shelf := ?_
    scri := fun _ _ => .of_forall fun _ _ _ => .of_forall fun _ => rfl
    zero := ?_
    radial := ?_
    speed := ?_
    mask := fun _ _ => ⟨contDiffAt_const, ⟨zero_le_one, le_rfl⟩, .inr (.of_forall fun _ => rfl)⟩
    stop := fun hs => nomatch (show true = false from hs)
    optical := fun _ => ⟨fun _ => rfl, fun _ => optical⟩ }
  · dsimp [G, bow]
    refine ⟨?_, step, ?_, ?_, ?_, ?_⟩ <;> linarith only [ha]
  · intro _
    dsimp [G, bow]
    linarith only [ha]
  · rw [empty, Layer.empty_U]
    exact fun _ hn => hn.elim
  · intro p hp _
    have : v.a / 2 - v.h p ≤ 2 * v.a / 5 := hp.2
    linarith only [ha, this]
  · intro y hy hR
    exact lt_of_not_ge fun hg =>
      (future.off_band hy (future.outer_α hR)).not_ge (band hg)
  · intro hp
    have hk := mem hp
    rw [mark] at hk
    exact neg.not_ge (future.bottom.mp hk).2
  · intro z hp low
    have hk := mem hp
    have high := band low
    rw [mark] at hk high
    have hz : v.α (v.x z) ∈ Icc 0 v.a :=
      ⟨(future.bottom.mp hk).2, le_of_not_gt fun hg => (future.off_band hk hg).not_ge high⟩
    have he : G.l ∘ v.mark =ᶠ[𝓝 z] fun w => v.a / 2 - (v.α ∘ v.x) w := by
      filter_upwards [v.x.continuous.continuousAt.eventually (future.band hz.1 hz.2)]
        with w hw
      change v.a / 2 - v.h (v.mark w) = _
      rw [mark, hw]
      rfl
    rw [he.fderiv_eq, fderiv_const_sub, neg_apply, neg_lt_zero]
    exact trans z hz
  · intro p hp lo
    have hs := (future.vacuum (mem hp)).self_of_nhds.sliced.self_of_nhds
    have ho := (Bend.optical_iff hs).mpr (optical hp lo).self_of_nhds
    rw [neg_neg] at ho
    exact ⟨hs.mono_iff.mpr ⟨ho.1.le, ho.2.le⟩, Bend.spatial hs ho⟩

variable {k : ℕ} {m R : ℝ} {d : Data} {x : V 3 ≃ₜ V 3} {α f : V 3 → ℝ}

lemma span (w : Wrapped k m R f d x α) (hk : k ≠ 0) :
    ∃ ε > 0, ∀ z, |α (x z)| < ε → 0 < fderiv ℝ (α ∘ x) z z := by
  have c := w.smooth.comp (w.mark.cd.of_le (WithTop.coe_le_coe.mpr le_top))
  have cg := (c.continuous_fderiv (by exact_mod_cast hk)).clm_apply continuous_id'
  have ki := (isCompact_rad_le R).inter_right (isClosed_le cg (continuous_const (y := 0)))
  obtain ⟨a, ha, hm⟩ := ki.exists_forall_le' c.continuous.abs.continuousOn
    (fun z hz => abs_pos.mpr fun h => (w.trans z h).not_ge hz.2)
  obtain ⟨b, hb, hy⟩ := w.sep
  refine ⟨min a b, lt_min ha hb, fun z h => ?_⟩
  have hz : rad z < R := lt_of_not_ge fun ho => by
    rw [(w.identity z ho).self_of_nhds] at h
    exact (le_abs_self _).trans_lt ((lt_min_iff.mp h).2) |>.not_ge (hy z ho)
  exact lt_of_not_ge fun h' => (lt_min_iff.mp h).1.not_ge (hm z ⟨hz.le, h'⟩)

/-- Widen as little as desired. This is enough even for cases
where we will not use any of the aperture beyond the horizon in
the final spacetime. -/
public lemma widen_centered [CapAPI] [Widen] {n : ℕ}
    (w : Wrapped k m R f d x α)
    {c₀ K₀ h₀} (leg : Future k m R d α 0 c₀ K₀ h₀) (align : Aligned m R c₀)
    (hn : 10 ≤ n) (hk : n + 2 ≤ k)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a c K h, a < ε ∧
      (wrapKite m R d x α a c K h).Ok n ∧
      (bow a h).Ok (wrapKite m R d x α a c K h) n ∧
      BandCenter K₀ h₀ a K h ∧
      ∀ p ∈ K, ∀ᶠ q in 𝓝 p, c.g q = c₀.g q ∧ c.Ω q = c₀.Ω q := by
  have ct := w.smooth.continuous
  obtain ⟨δ, hd, span⟩ := span w (by omega)
  have origin : 0 < -(α (x 0)) :=
    neg_pos.mpr ((w.sign 0).2.mpr (lip_zero_neg
      (World.rim_pos.trans_le (w.radius _ (rad_angle _)).1)))
  obtain ⟨b, hb, pos⟩ := w.sep
  have wide := Widen.centered (by exact_mod_cast (show 3 ≤ k by omega)) leg
    (fun y hx => ⟨α y / 2, by linarith only [hx], ct.continuousAt.eventually
      (gt_mem_nhds (by linarith only [hx]))⟩)
    (fun _ hx => ⟨_, half_pos hx, ct.continuousAt.eventually
      (lt_mem_nhds (half_lt_self hx))⟩)
    ⟨_, half_pos hb, fun y hy => (half_lt_self hb).trans_le (pos y hy)⟩
  have small {r : ℝ} (hr : 0 < r) : ∀ᶠ a in 𝓝[>] 0, a < r :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)
  obtain ⟨a, ⟨K, h', wleg, center⟩, hε, hδ, hz, h₁, ha⟩ :=
    (wide.and ((small he).and ((small hd).and ((small origin).and
      ((small zero_lt_one).and self_mem_nhdsWithin))))).exists
  obtain ⟨h, leg, cd, agree, high⟩ := wleg.regularize (WithTop.coe_le_coe.mpr le_top)
  have start : (wrapKite m R d x α a c₀ K h).Start (n + 2) :=
    ⟨Layer.empty_fine (zero_lt_one.trans w.large), Layer.empty_meets _ _,
      leg.of_le (by exact_mod_cast hk), align, w.tail, w.mark, ⟨ha, h₁⟩, w.large,
      by change -1 ≤ R / 2; linarith only [w.large]⟩
  obtain ⟨c, ok, joint⟩ := CapAPI.finish_joint hn start
  change (wrapKite m R d x α a c K h).Ok n at ok
  have hcd : ContDiff ℝ n h := cd.of_le (by exact_mod_cast (show n ≤ k by omega))
  refine ⟨a, c, K, h, hε, ok, bow_ok ok rfl hcd ?_ ?_, ?_, joint⟩
  · change α (x 0) + a / 2 < 0
    linarith only [origin, hz]
  · rintro z ⟨lo, hi⟩
    change 0 ≤ α (x z) + a / 2 at lo
    change α (x z) + a / 2 ≤ a at hi
    change 0 < fderiv ℝ (fun z => (α ∘ x) z + a / 2) z z
    rw [fderiv_add_const]
    exact span z (abs_lt.mpr (by constructor <;> linarith only [lo, hi, hd, hδ]))
  · have haf : a/2 < a := half_lt_self ha
    constructor
    · intro p
      rw [center.mem, and_congr_right_iff]
      intro hp
      rcases le_or_gt (h' p) a with hlo | hhi
      · rw [(agree p hp hlo).self_of_nhds]
      · exact iff_of_true (haf.trans hhi).le (haf.trans (high p hhi)).le
    · intro p hp
      rw [center.label hp]
      rcases le_or_gt (h' p) a with hlo | hhi
      · rw [(agree p ((center.mem p).mp hp).1 hlo).self_of_nhds]
      · exact iff_of_false (haf.trans hhi).ne' (haf.trans (high p hhi)).ne'

public lemma widen [CapAPI] [Widen] {n : ℕ}
    (w : Wrapped k m R f d x α) (hn : 10 ≤ n) (hk : n + 2 ≤ k)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a c K h, a < ε ∧
      (wrapKite m R d x α a c K h).Ok n ∧
      (bow a h).Ok (wrapKite m R d x α a c K h) n := by
  obtain ⟨_, _, _, leg, align⟩ := w.cap
  obtain ⟨_, _, _, _, ha, ok, graft, _⟩ := widen_centered w leg align hn hk he
  exact ⟨_, _, _, _, ha, ok, graft⟩

end Hull

section Station

open Cuts World

public theorem stationWrap [CapAPI] [Target] [ECore] [Portal] [Form] [Setup] [Ship]
    [LaunchBase] [BaseStation] [RoundCase] [ShipOK] [PortalOK] [FormOK] :
    WrappedStation where
  ready := by
    have hl : Target.r + 20000 + 100 ≤ cutOrder := by unfold cutOrder; omega
    have hq := PortalOK.future
    rw [PortalOK.round.1] at hq
    have top := ShipOK.ready.top RoundCase.branch
    have hd : Target.r + 20000 + 100 ≤ doorOrder := by unfold doorOrder; omega
    refine Hull.wrap (by omega) PortalOK.common.mass PortalOK.large
      (FormOK.future_fine.of_le hl) (FormOK.horizon.of_le hl)
      (hq.of_le (by exact_mod_cast hd)) PortalOK.aligned_p FormOK.future_meets FormOK.future_end
      FormOK.futureX FormOK.future_id ?_ ?_ FormOK.transverse
    · intro θ hθ
      rw [← top θ hθ]
      exact ⟨le_trans (by norm_num [rim]) (ShipOK.ready.bound hθ).1.le,
        le_trans (ShipOK.ready.below RoundCase.branch 0 θ hθ).le (by norm_num [stop])⟩
    · intro z
      rw [lip, ← top _ (rad_angle z)]
      exact FormOK.sign z

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Attach.stationWrap

end Station

open World.Panel

/-- Aperture placement. -/
public theorem Wrapped.aperture {n k m R f d x α ε a c K h Δ T l b}
    (w : Wrapped n m R f d x α) (ha : a < ε)
    (r : Adapter.CutReport (wrapKite m R d x α a c K h) (bow a h) k Δ T l ε b) :
    b.B.Opt f ∧ ∀ z, b.B.A z < b.B.hi → -ε < α (x z) := by
  let v := wrapKite m R d x α a c K h
  let G := bow a h
  have kite := r.kite
  have graft := r.graft
  have hp : 0 < a := kite.width.1
  have last : 0 < G.last := graft.order.2.2.2.1
  have far (y) (hy : R ≤ rad y) : 0 < α y :=
    w.sep.elim fun _ hv => hv.1.trans_le (hv.2 y hy)
  refine ⟨⟨r.boot.lo.trans_lt (graft.neg rfl), last.trans_eq r.boot.last.symm, ?_, ?_⟩, ?_⟩
  · intro θ hθ
    let z := invert (f θ • θ)
    have hz : α (x z) = 0 := (w.sign z).zero.mpr (lip_edge hθ (w.radius θ hθ).1)
    have mid : v.α (x z) = a / 2 := by change α _ + _ = _; rw [hz, zero_add]
    have hl : 0 ≤ v.α (x z) := mid.ge.trans' (half_pos hp).le
    have hu : v.α (x z) ≤ a := mid.le.trans (half_lt_self hp).le
    have hx : rad (x z) < R := lt_of_not_ge fun h => (far _ h).ne' hz
    have hx' : rad (x z) ≤ 10 * R := by linarith only [hx, w.large]
    have hK : v.mark z ∈ v.K := kite.future.bottom.mpr ⟨hx', hl⟩
    have label : G.l (v.mark z) = 0 :=
      sub_eq_zero.mpr ((kite.future.band hl hu).self_of_nhds.trans mid).symm
    have lev : G.l (v.mark z) ≤ G.hi :=
      label.le.trans (last.trans graft.order.2.2.2.2.1).le
    exact (r.bottom_zero rfl).mpr ⟨⟨.inl hK, lev⟩, label⟩
  · intro p hp hz
    exact r.boot.optical rfl ⟨hp, hz.le.trans (last.trans r.hi).le⟩ hz
  · intro z hz
    rcases r.exposed hz.le with ⟨hK | hL, _⟩ | hR
    · have hx : 0 ≤ α (x z) + a / 2 := (kite.future.bottom.mp hK).2
      linarith only [hx, ha, hp]
    · change _ ∈ Layer.empty.U at hL
      rw [Layer.empty_U] at hL
      exact hL.elim
    · exact (neg_neg_of_pos (hp.trans ha)).trans (far _ hR)

/-- Apply the adapter. We get both station optical placement
and the required margin through all exposed aperture radii. -/
public theorem wrapDeck [CapAPI] [Widen] [Adapter.API] : WrapAPI where
  wrap {k m R f d x α} w {ε} he := by
    obtain ⟨a, c, K, h, ha, kite, graft⟩ := Hull.widen (n := k + 13000) w
      (by omega) (by omega) he
    obtain ⟨Δ, T, l, b, r⟩ := Adapter.API.run kite graft he
    exact ⟨a, c, K, h, ha, kite, graft, Δ, T, l, b, r, w.aperture ha r.toCutReport⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.wrapDeck

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

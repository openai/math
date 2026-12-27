module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Primitive.Store
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Transplant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Scalar

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Compare
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Compact-local energy inequalities

Locality of charges means that, on a closed surface, we can simply
concentrate the paired inequality on any compact containing the changes.
Via extensions this then applies in e.g. planar patches.
Includes sine cutoffs with control of error on the compact.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace Primitive
namespace Local
open W

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

section
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    [MeasurableSpace S] [BorelSpace S]
variable (e : Primitive X) {K : Set S} {f g : S → X}

lemma delta (hK : IsClosed K) (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    (he : EqOn f g Kᶜ) :
    (e.mass g).real K - (e.mass f).real K = energy g - energy f := by
  rw [← e.total hf,← e.total hg]
  exact (charge_delta _ hK he
    (Store.mass_lt_top e isCompact_univ (fun z _ => hf z))
    (Store.mass_lt_top e isCompact_univ (fun z _ => hg z))).symm

lemma pair_closed (hK : IsClosed K)
    (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
    {t : S → ℝ} (ht : ∀ z, NiceAt t z)
    (ht' : ∀ z, t z ∈ Icc (0:ℝ) 1) (hs : ∀ z ∉ K, t z = 0) :
    (e.mass (fun z => mix (t z) (f z) (g z))).real K +
      (e.mass (fun z => mix (t z) (g z) (f z))).real K ≤
      (e.mass f).real K + (e.mass g).real K +
        ( ((dir ℝ).mass (fun z => (1 - 2 * t z) * dist (f z) (g z))).real K -
          ((dir ℝ).mass (fun z => dist (f z) (g z))).real K ) / 2 := by
  have hd z := (hf z).dist (hg z)
  have hn z : NiceAt (fun z => (1 - 2 * t z) * dist (f z) (g z)) z :=
    (niceAt_const.sub (niceAt_const.mul (ht z))).mul (hd z)
  have ha := delta e hK hf (fun z => (ht z).mix (hf z) (hg z))
    (fun z hz => by simp [hs z hz])
  have hb := delta e hK hg (fun z => (ht z).mix (hg z) (hf z))
    (fun z hz => by simp [hs z hz])
  have hc := charge_delta (dir ℝ) hK (fun z hz => by simp [hs z hz])
    (dir_mass_lt_top isCompact_univ (fun z _ => hd z))
    (dir_mass_lt_top isCompact_univ (fun z _ => hn z))
  linarith only [ha,hb,hc,energy_pair hf hg ht ht']

end

section
variable {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S]
variable (e : Primitive X) {K : Set S} {f g : S → X}

variable {p : Patch S Torus}

lemma pair_patch (o : X) (hp : K ⊆ p.source) (hK : IsCompact K)
    (hf : ∀ z ∈ K, NiceAt f z) (hg : ∀ z ∈ K, NiceAt g z)
    {t : S → ℝ} (ht : ∀ z ∈ K, NiceAt t z)
    (ht' : ∀ z, t z ∈ Icc (0:ℝ) 1) (hs : ∀ z ∉ K, t z = 0) :
    (e.mass (fun z => mix (t z) (f z) (g z))).real K +
      (e.mass (fun z => mix (t z) (g z) (f z))).real K ≤
      (e.mass f).real K + (e.mass g).real K +
        ( ((dir ℝ).mass (fun z => (1 - 2 * t z) * dist (f z) (g z))).real K -
          ((dir ℝ).mass (fun z => dist (f z) (g z))).real K ) / 2 := by
  obtain ⟨F,hF,r⟩ := extend_one p hK hp hf o
  obtain ⟨G,hG,s⟩ := extend_one p hK hp hg o
  have u := rel_send p 0 t hp
  have hd := r.post₂ s dist
  have ma := (u.post₂ r mix).post₂ s (fun f y => f y)
  have mb := (u.post₂ s mix).post₂ r (fun f y => f y)
  have dn := u.post₂ hd (fun t d => (1 - 2*t)*d)
  have hm := hK.measurableSet
  rw [ma.real e.toCharge hm,mb.real e.toCharge hm,r.real e.toCharge hm,s.real e.toCharge hm,
    dn.real (dir ℝ) hm, hd.real (dir ℝ) hm]
  exact pair_closed e (r.compact hK).isClosed hF hG (nice_send p hK hp ht hs)
    (fun z => by unfold send; split; exact ht' _; exact left_mem_Icc.mpr zero_le_one)
    (send_off p hs)

end

/-! ## Sine swaps -/

section
variable {S : Type}

def share (θ : ℝ) := (1 - Real.cos θ)/2

def turn (θ : S → ℝ) (f g : S → X) z := mix (share (θ z)) (f z) (g z)

lemma share_mem (t) : share t ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold share; linarith [Real.cos_le_one t],
    by unfold share; linarith [Real.neg_one_le_cos t]⟩

@[simp] lemma share_zero : share 0 = 0 := by simp [share]
@[simp] lemma share_pi : share π = 1 := by norm_num [share]

variable [TopologicalSpace S] [Surface S]

lemma share_nice {θ : S → ℝ} {z} (h : NiceAt θ z) :
    NiceAt (share ∘ θ) z := by
  simp only [Function.comp_def,share,div_eq_mul_inv]
  exact (niceAt_const.sub h.cos).mul niceAt_const

end

section
variable {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S]
variable (e : Primitive X) {K : Set S} {f g : S → X}

lemma swap (o : X) {p : Patch S Torus} (hp : K ⊆ p.source)
    (hK : IsCompact K)
    (hf : ∀ z ∈ K, NiceAt f z) (hg : ∀ z ∈ K, NiceAt g z)
    {D : ℝ} (hD : ∀ z ∈ K, dist (f z) (g z) ≤ D)
    {θ : S → ℝ} (hθ : ∀ z ∈ K, NiceAt θ z)
    (hs : ∀ z ∉ K, θ z = 0) :
    (e.mass (turn θ f g)).real K + (e.mass (turn θ g f)).real K ≤
      (e.mass f).real K + (e.mass g).real K +
        (D^2 * ((dir ℝ).mass θ).real K -
          ((dir ℝ).mass (fun z => Real.sin (θ z) * dist (f z) (g z))).real K) / 2 := by
  apply (pair_patch e o hp hK hf hg (fun _ hz => share_nice (hθ _ hz))
    (fun _ => share_mem _) (fun z hz => by simp [hs z hz])).trans
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num))
  simp_rw [Function.comp_apply,show ∀ t, 1 - 2*share t = Real.cos t by
    intro; unfold share; ring]
  have hd z hz := (hf z hz).dist (hg z hz)
  have h := dir_cos_bound hK.measurableSet hd hθ (D:=D)
    (fun z hz => by rw [abs_of_nonneg dist_nonneg]; exact hD z hz)
  have nd := (dir_mass_lt_top hK hd).ne
  have n := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (dir_mass_lt_top hK hθ).ne
    (a:=ENNReal.ofReal (D^2))
  have ns := ENNReal.add_ne_top.mpr ⟨nd,n⟩
  have h' := ENNReal.toReal_mono ns h
  obtain ⟨nc,nsin⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ns h)
  rw [ENNReal.toReal_add nc nsin, ENNReal.toReal_add nd n,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h'
  rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def]
  linarith only [h']

end

/-! ## Local consequences -/

variable (e : Primitive X) {K : Set ℂ} {f g : ℂ → X}

lemma min_real (hK : IsCompact K)
    (hf : ∀ z ∈ K, NiceAt f z) (hg : ∀ z ∈ K, NiceAt g z)
    (he : EqOn f g Kᶜ) (hw : On f K) :
    (e.mass f).real K ≤ (e.mass g).real K := by
  obtain ⟨p,hp⟩ := patch_exists_compact (T:=Torus) hK
  obtain ⟨F,G,hF,hG,r,s,E⟩ := extend_pair p hK hp hf hg he (f 0)
  rw [r.real e.toCharge hK.measurableSet,s.real e.toCharge hK.measurableSet,
    ← sub_nonneg, delta e (r.compact hK).isClosed hF hG E]
  refine sub_nonneg.mpr (energy_min hF hG ?_ E)
  rintro _ ⟨z,hz,rfl⟩
  refine (.congr (.comp (hw _ ?_) (p.symm.holAt (p.map_source (hp hz))))
    (r.symm.germ _ (mem_image_of_mem _ hz)).symm)
  rwa [p.left_inv (hp hz)]

lemma pair (hK : IsCompact K)
    (hf : ∀ z ∈ K, NiceAt f z) (hg : ∀ z ∈ K, NiceAt g z)
    {t : ℂ → ℝ} (ht : ∀ z ∈ K, NiceAt t z)
    (ht' : ∀ z, t z ∈ Icc (0:ℝ) 1) (hs : ∀ z ∉ K, t z = 0) :
    (e.mass (fun z => mix (t z) (f z) (g z))).real K +
      (e.mass (fun z => mix (t z) (g z) (f z))).real K ≤
      (e.mass f).real K + (e.mass g).real K +
        ( ((dir ℝ).mass (fun z => (1 - 2 * t z) * dist (f z) (g z))).real K -
          ((dir ℝ).mass (fun z => dist (f z) (g z))).real K ) / 2 := by
  obtain ⟨p,hp⟩ := patch_exists_compact (T:=Torus) hK
  exact pair_patch e (f 0) hp hK hf hg ht ht' hs

lemma cutoff {k : Set ℂ} (hk : IsCompact k) (hK : IsCompact K) (hkK : k ⊆ K)
    (hf : ∀ z ∈ K, NiceAt f z) (hg : ∀ z ∈ K, NiceAt g z)
    {D : ℝ} (hD : ∀ z ∈ K, dist (f z) (g z) ≤ D)
    {φ : ℂ → ℝ} (hφ : ∀ z, NiceAt φ z)
    (hoff : ∀ z ∉ K, φ z = 0)
    (hon : ∀ z ∈ k, ∀ᶠ w in 𝓝 z, φ w = 1) :
    ((dir ℝ).mass (fun z => dist (f z) (g z))).real k ≤
      2 * ((e.mass f).real K + (e.mass g).real K) +
      3 * D^2 * ((dir ℝ).mass φ).real K := by
  let θ z := (π/2) * φ z
  have hθ z : NiceAt θ z := niceAt_const.mul (hφ z)
  obtain ⟨p,hp⟩ := patch_exists_compact (T:=Torus) hK
  have h := (add_nonneg measureReal_nonneg measureReal_nonneg).trans
    (swap e (f 0) hp hK hf hg hD (fun z _ => hθ z) (fun z hz => by simp [θ,hoff z hz]))
  have d : ((dir ℝ).mass θ).real K ≤ 3 * ((dir ℝ).mass φ).real K := by
    let c : ℝ≥0 := ⟨π/2,by positivity⟩
    have c2 : (c:ℝ)^2 ≤ 3 := by
      change (π/2)^2 ≤ 3
      nlinarith [Real.pi_pos,Real.pi_lt_d20]
    apply le_trans _ (mul_le_mul_of_nonneg_right c2 measureReal_nonneg)
    have hn : ((c:ℝ≥0∞)^2 * (dir ℝ).mass φ K) ≠ ∞ :=
      ENNReal.mul_ne_top (by finiteness) (dir_mass_lt_top hK (fun z _ => hφ z)).ne
    have le := ENNReal.toReal_mono hn
      (dir_le (f:=θ) hK.measurableSet (fun z _ => hφ z) (by
        intro x _ y _
        simp [θ,show (c:ℝ)=π/2 from rfl,Real.dist_eq, ← mul_sub, abs_mul,abs_of_pos (half_pos Real.pi_pos)]))
    rwa [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal] at le
  let v z := Real.sin (θ z) * dist (f z) (g z)
  apply le_trans (b:=((dir ℝ).mass v).real K)
  · have he : ((dir ℝ).mass (fun z => dist (f z) (g z))) k = (dir ℝ).mass v k :=
      (dir ℝ).congr hk.measurableSet (fun z hz => (hon z hz).mono fun w hw => by simp [v,θ,hw])
    rw [measureReal_def,he]
    exact measureReal_mono hkK (dir_mass_lt_top hK (fun z hz =>
      (hθ z).sin.mul ((hf z hz).dist (hg z hz)))).ne
  · unfold v
    linarith only [h,mul_le_mul_of_nonneg_left d (sq_nonneg D)]

end Local
end Primitive
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Scene
public import OAI.NumberTheory.Langlands.UFrame.Spot

/-!
# Glass law to scenes

Normalized mist average estimate suffices. Test spaces with other
normalizations or requiring localization (bounded pitch) will later be
conditioned to probabilities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open MeasureTheory _root_.Filter EN Lab Topology

variable {g : Ground} {I : Type} {p : Run I}
    {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)]

/-- Lives at a spot, possibly with extra randomization. -/
def Lives (p : Run I) (μ : ∀ k, Measure (Ω k)) (z : ∀ i, Ω (p.k i)) :=
  Tendsto (fun i => (⟨p.k i,z i⟩ : Sigma Ω)) p.f (home.U.tail μ)

variable {μ : ∀ k, Measure (Ω k)} {z : ∀ i, Ω (p.k i)}

lemma Lives.eventually (h : Lives p μ z) {P : (k : ℕ) → Ω k → Prop}
    (t : Tendsto (fun k => μ k {x | ¬P k x}) home.f (𝓝 0)) :
    ∀ᶠ i in p.f, P (p.k i) (z i) :=
  Filter.Tendsto.eventually (p := fun w : Sigma Ω => P w.1 w.2) h t

lemma Lives.via_tab (h : Lives p μ z) {P : (k : ℕ) → Ω k → Prop}
    (a b : ℕ → ℝ) (ha : Tendsto (fun k => a k / b k) home.f (𝓝 0))
    (t : ∀ᶠ k in home.f, 0 < b k ∧ IsFiniteMeasure (μ k) ∧
      ∃ r, Tab (μ k) (a k) r ∧ ∀ w, r w ≤ b k → P k w) :
    ∀ᶠ i in p.f, P (p.k i) (z i) := by
  apply h.eventually
  have h₀ := ENNReal.tendsto_ofReal ha
  rw [ENNReal.ofReal_zero] at h₀
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
    (.of_forall fun _ => bot_le)
  filter_upwards [t] with k ht
  obtain ⟨hb,hfin,r,hr,H⟩ := ht
  refine (measure_mono (s := {w | ¬P k w}) (t := {w | b k ≤ r w}) fun w hw => le_of_not_gt fun e => hw (H w e.le)).trans ?_
  rw [← ofReal_measureReal (μ := μ k)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hb).mpr
    ((mul_meas_ge_le_integral_of_nonneg (.of_forall hr.val) hr.integrable _).trans hr.pay))

def glassScale (k : ℕ) := (EE 0.40385 k)⁻¹

structure Glass (g : Ground) (μ : ∀ k, Measure (Ω k)) (d : ∀ k, Ω k → Fog (g.G k)) : Prop where
  quality : ∀ᶠ k in home.f, IsProbabilityMeasure (μ k) ∧ ∃ J, RotorLaw (g.D k) J ∧
    Mist (g.D k) J (EE 0.4038 k) ((EE 0.404 k)⁻¹) (glassScale k) (μ k) (d k)

private lemma ratio :
    Tendsto (fun k => 7 * glassScale k / dapple k) home.f (𝓝 0) := by
  have t : home.N 0.4035 glassScale := .inv (by norm_num) (by norm_num)
  simp only [dapple, div_inv_eq_mul]
  exact (((Run.M.const 7).mn t).nm .self).limit

private lemma bounds :
    ∀ᶠ k in home.f, 0 < glassScale k ∧ glassScale k ≤ 1 ∧ 4*EE 0.4038 k ≤ (glassScale k)⁻¹ := by
  have m := (Run.M.const (p := home) (a := 0.4038) 4).mul .self
  have t : home.N 0.4038 glassScale := .inv (by norm_num) (by norm_num)
  filter_upwards [t.limit.eventually (ge_mem_nhds zero_lt_one),
    m.ev (b := 0.40385) (by norm_num) (by norm_num)] with k hk hm
  refine ⟨inv_pos.mpr (EE_pos ..),hk,?_⟩
  rw [glassScale, inv_inv]
  exact (le_abs_self _).trans hm

variable {d w : ∀ k, Ω k → Fog (g.G k)}

lemma Glass.focus (m : Glass g μ d) (h : Lives p μ z) :
    Focus (g := g) (p := p) (fun i => d _ (z i)) where
  lon := by
    filter_upwards [p.tendsto.eventually m.quality] with i hm
    obtain ⟨_,_,_,mi⟩ := hm
    exact (mi.soft _).longitude
  sharp := by
    intro A x y hx hy
    refine h.via_tab _ _ ratio ?_ (P := fun k u =>
      dist (x k) (y k) ≤ (d k u).gap (x k) (y k) + dapple k)
    filter_upwards [m.quality,bounds,hx.band,hy.band] with k hm hb hx hy
    obtain ⟨hfin,_,_,mi⟩ := hm
    have le : glassScale k ^ 5 / 2 ≤ 7 * glassScale k := by
      have n : glassScale k ^ 5 ≤ glassScale k := pow_le_of_le_one hb.1.le hb.2.1 (by decide)
      linarith only [hb.1,n]
    exact ⟨dapple_pos k,inferInstance,_,(mi.low hx hy).weaken le,fun w hw =>
      ((d k w).dist_le ..).trans (add_le_add le_rfl hw)⟩

lemma Glass.scene (m : Glass g μ d) (n : Glass g μ w)
    (duo : ∀ᶠ k in home.f, ∀ z, Fog.Duo (d k z) (w k z)) (h : Lives p μ z) :
    Scene (g := g) (p := p) (fun i => d _ (z i)) (fun i => w _ (z i)) where
  toFocus := n.focus h
  drifts := by
    intro _ _ _ _ _ _ x y hx hy
    refine h.via_tab _ _ ratio ?_ (P := fun k z => Drifts (d k z) (dapple k) (x k) (y k))
    filter_upwards [m.quality,bounds,hx.band,hy.band] with k hm hb a b
    obtain ⟨fin,_,rot,mi⟩ := hm
    obtain ⟨r,hr,H⟩ := mi.drifts rot hb.1 hb.2.1 hb.2.2 a b
    exact ⟨dapple_pos k,inferInstance,r,hr.weaken (by linarith only [hb.1]),fun z => (H z).weaken⟩
  slides := by
    intro _ _ _ _ _ _ _ _ _ x y u hx hy ht
    refine h.via_tab _ _ ratio ?_ (P := fun k z => Slides (u k) (d k z) (w k z)
      (dapple k) (x k) (y k))
    filter_upwards [m.quality,n.quality,duo,bounds,hx.band,hy.band,ht.band,(hx.add ht).band,
      (hy.add ht).band] with k hm hn d hb a b c a' b'
    obtain ⟨fin,_,_,mi⟩ := hm
    obtain ⟨_,_,rot,ni⟩ := hn
    obtain ⟨r,hr,H⟩ := mi.slides ni d rot hb.1 hb.2.1 hb.2.2 a b c a' b'
    exact ⟨dapple_pos k,inferInstance,r,hr,fun z => (H z).weaken⟩


end OAI.NumberTheory.Langlands.BlochKato.Cal

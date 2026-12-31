module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Arcade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy

/-!
# Angular resolution for glider edits

Price Lorentz algebra behind the `AGap` criterion of `Arcade`.
If a leg has one principal glider direction plus an error, smallness
of that error *to first order* in the angular resolution suffices:
orthogonality gains the second order when testing at approximately
null momenta close to the glider direction.

This lets us pay for probes following the glider instead of using tiny
position and momentum widths in every optical coefficient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-! ## Healthy angular estimates -/

namespace Healthy

variable {g : KMat 4 4} (h : Healthy g)
variable {p q : K4} {e f r : ℝ}

private theorem dot_price (hp : Price e p) (hq : Price f q) :
    Price (e+f) (p ⬝ᵥ q) := Price.sum fun i _ => (hp.apply i).mul (hq.apply i)

private theorem quad_smul (p : K4) (a : K) :
    quadForm g (a • p) = a * (a * quadForm g p) := by
  rw [quadForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  rfl

include h

private theorem quad_sub (p q : K4) :
    quadForm g (p - q) =
      quadForm g p + quadForm g q - ((p ⬝ᵥ (g⁻¹ *ᵥ q)) + (p ⬝ᵥ (g⁻¹ *ᵥ q))) := by
  rw [quadForm, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    Matrix.dotProduct_mulVec q, ← Matrix.mulVec_transpose, h.symm.inv.eq,
    dotProduct_comm _ p]
  unfold quadForm
  ring

private theorem quad_price (hp : Price e p) : Price (2*e) (quadForm g p) := by
  rw [two_mul]
  exact dot_price hp (by simpa only [zero_add] using h.inv_price.mulVec hp)

private theorem spatial_zero (hp : Low 0 p) (ht : p 0 = 0) :
    Low 0 (quadForm g p) := by
  rw [← Fin.cons_self_tail p, ht]
  refine h.spatial_low _ fun hhi => hp (high_pi_iff.mpr ?_)
  intro i
  cases i using Fin.cases with
  | zero => rw [ht]; exact High.zero
  | succ i => exact hhi.apply i

theorem gap_spatial (hp : ExactPrice e p) (ht : p 0 = 0) :
    ExactPrice (2*e) (quadForm g p) := by
  refine ⟨h.quad_price hp.price, fun hn => ?_⟩
  have m := ExactPrice.mon (-e)
  have hz : Low 0 (mon (-e) • p) := by simpa using (m.smul hp).low
  apply h.spatial_zero hz (by rw [Pi.smul_apply, ht, smul_zero])
  rw [quad_smul]
  exact (m.price.mul_high (m.price.mul_high hn)).mono (by linarith)

theorem gap_spatial_iff (ht : p 0 = 0) :
    Price (2*e) (quadForm g p) ↔ Price e p := by
  refine ⟨fun hp => ?_, h.quad_price⟩
  by_cases he : p = 0
  · exact he ▸ Price.zero
  obtain ⟨f, hf⟩ := exists_exact he
  have := (h.gap_spatial hf ht).price_iff.mp hp
  exact hf.price_iff.mpr (by linarith)

/-- Approximate null covectors have full-sized time component. -/
theorem gap_time (hp : ExactPrice e p) (hn : High (2*e) (quadForm g p)) :
    ExactPrice e (p 0) := by
  refine ⟨hp.price.apply 0, fun hz => ?_⟩
  let q : K4 := Pi.single 0 (p 0)
  have hq : High e q := high_pi_iff.mpr fun i => by
    rw [show q i = _ from Pi.single_apply ..]
    split
    · exact hz
    · exact High.zero
  apply (h.gap_spatial (hp.sub hq) (by simp [q])).low
  rw [h.quad_sub]
  obtain ⟨r, hr, hh⟩ := hq

  have hx := (dot_price hp.price (h.inv_price.mulVec hh)).high (show 2*e < _ by linarith)
  exact (hn.add ((h.quad_price hh).high (by linarith))).sub (hx.add hx)

/-- Angular gain relative to a null covector, given approximate nullity of p
and small pairing. -/
theorem gap_defect (hp : Price e p) (hq : ExactPrice f q)
    (hn : quadForm g q = 0)
    (hdef : Price (2*(e+r)) (quadForm g p))
    (hgap : Price (e+f+2*r) (p ⬝ᵥ (g⁻¹ *ᵥ q))) :
    Price (e+r) (p - (p 0 / q 0) • q) := by
  have h0 := h.gap_time hq (by rw [hn]; exact High.zero)
  refine (h.gap_spatial_iff ?_).mp ?_
  · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0.low.ne_zero, sub_self]
  rw [h.quad_sub, quad_smul, hn, mul_zero, mul_zero, add_zero, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul, div_eq_mul_inv]
  have hx := ((hp.apply 0).mul h0.inv.price).mul hgap
  exact hdef.sub ((hx.add hx).mono (by linarith))

private theorem flat_round (p : K4) : g⁻¹ *ᵥ (g *ᵥ p) = p := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_neg.ne),
    Matrix.one_mulVec]

theorem gap_flat (hp : ExactPrice e p) : ExactPrice e (g *ᵥ p) := by
  refine ⟨?_, ?_⟩
  · simpa only [zero_add] using h.price.mulVec hp.price
  rintro ⟨d, hd, hh⟩
  apply hp.low
  rw [← h.flat_round p]
  exact (h.inv_price.mulVec hh).high (by simpa only [zero_add] using hd)

/-- Testing a near-null momentum against an approximate leg velocity V
with error perpendicular to the principal null velocity k. -/
theorem gap_error {k V : K4} {c : K} {d : ℝ}
    (hp : Price e p) (hk : ExactPrice f k)
    (hn : k ⬝ᵥ (g *ᵥ k) = 0) (ho : V ⬝ᵥ (g *ᵥ k) = 0)
    (hdef : Price (2*(e+r)) (quadForm g p))
    (hgap : Price (e+f+2*r) (p ⬝ᵥ k)) (hv : Price d (V - c • k)) :
    Price (e+r+d) (p ⬝ᵥ V - c * (p ⬝ᵥ k)) := by
  have he := h.gap_defect hp (h.gap_flat hk)
    (by rw [quadForm, h.flat_round, dotProduct_comm, hn]) hdef
    (by rw [h.flat_round]; exact hgap)
  have hz : (g *ᵥ k) ⬝ᵥ (V - c • k) = 0 := by
    rw [dotProduct_comm, sub_dotProduct, ho, smul_dotProduct, hn, smul_zero, sub_self]

  have hdot := dot_price he hv
  rw [sub_dotProduct, smul_dotProduct, hz, smul_zero, sub_zero, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hdot
  exact hdot

end Healthy

/-! ## Glider test -/

namespace D.Clip
open Pen.Glass T.Glide

variable (b : Ann K) (X₀ Δ : ℝ)

/-- A velocity test on a given probe, all through its arc interval.
Essentially a scalar multiple of the glider. -/
structure Grip (u V : K → K4) : Prop where
  arc : Arc V
  orthog (t) : t ∈ delta →
    V t ⬝ᵥ (b.gCart (b.pocketChart (u t)) *ᵥ kc b (u t)) = 0
  split : ∃ r ∈ Set.Icc (-0.01*Δ) (0.01*Δ), ∀ t ∈ delta, ∃ c : K,
    ExactPrice r c ∧ Price (X₀+3.9*Δ) (V t - c • kc b (u t))
  slow : (∀ t ∈ delta, High (4*X₀) (u t - u 0)) →
    ∀ t ∈ delta, ∃ c : K, ExactPrice 0 c ∧ Price (2*X₀+6*Δ) (V t - c • V 0)

/-- Gate and band test at the same resolution. -/
structure Grips (u : K → K4) (τ : K) (g : K → K4 → Wing.M4)
    (s : K → Stave K) (band : K → K4 → K) : Prop where
  at_gate (i) :
    let x := fun t => b.pocketChart (u t)
    (∀ t ∈ delta, Gate (s t) i (x t) ≤ 1/8) ∨
    (Arc (fun t => Gate (s t) i (x t)) ∧
      (∀ t ∈ delta, Price 0 (Gate (s t) i (x t))) ∧
      Arc (fun t => band t (x t)) ∧
      (∀ t ∈ delta, ExactPrice (2*X₀+6*Δ) (band t (x t))) ∧
      Grip b X₀ Δ u (fun t => Pen.Glass.V τ (g t) (s t) i (x t)))

/-- Background coercivity used at the observer. -/
structure Shadow (u : K4) : Prop where
  pos : 0 < Δ
  healthy : Healthy (b.gCart (b.pocketChart u))
  null : kc b u ⬝ᵥ (b.gCart (b.pocketChart u) *ᵥ kc b u) = 0
  price : Price (-Δ / 100) (kc b u)
  low : Low (Δ / 100) (kc b u)

variable {b X₀ Δ}

/-- Through glider gap price r, up to the angular resolution requested
in `AGap`, we have better accuracy than r even allowing for
a little scaling in the velocity decomposition. -/
private theorem Shadow.error {u p V : K4} {e r : ℝ} {c : K}
    (h : Shadow b Δ u) (hp : Price e p)
    (hr : r ≤ e + (2*X₀+6.1*Δ))
    (hd : Price (2*e + (2*X₀+6.1*Δ)) (defect b u p))
    (hg : Price r (p ⬝ᵥ kc b u))
    (ho : V ⬝ᵥ (b.gCart (b.pocketChart u) *ᵥ kc b u) = 0)
    (hv : Price (X₀+3.9*Δ) (V - c • kc b u)) :
    High (0.01*Δ+r) (p ⬝ᵥ V - c * (p ⬝ᵥ kc b u)) := by
  obtain ⟨f, hf⟩ := exists_exact h.low.ne_zero
  have hf' := hf.low_iff.mp h.low
  have := h.pos
  have key := h.healthy.gap_error (r := (r - e - Δ/100) / 2)
    hp hf h.null ho (hd.mono (by linarith)) (hg.mono (by linarith)) hv
  exact key.high (by linarith)

private theorem tame_wobble {r : ℝ} {f : K → K}
    (h : ∀ t ∈ delta, ∃ c : K, ExactPrice 0 c ∧ Price r (f t - c * f 0)) :
    Tame r f := by

  by_cases hzero : Price r (f 0)
  · left
    intro t ht
    obtain ⟨c, hc, hx⟩ := h t ht
    have he := hc.price.mul hzero
    rw [zero_add] at he
    simpa only [sub_add_cancel] using hx.add he
  right
  have hne : f 0 ≠ 0 := fun he => hzero (by rw [he]; exact Price.zero)
  obtain ⟨d, hd⟩ := exists_exact hne
  refine ⟨d, fun t ht => ?_⟩
  obtain ⟨c, hc, hx⟩ := h t ht
  have he := hc.mul hd
  rw [zero_add] at he
  have hlt : d < r := lt_of_not_ge fun hh => hzero (hd.price.mono hh)
  simpa only [add_sub_cancel] using he.add (hx.high hlt)

variable {u p V : K → K4} {e : ℝ}

private theorem Grip.slow_tame (h : Grip b X₀ Δ u V)
    (hs : ∀ t ∈ delta, Shadow b Δ (u t)) (hx : 10*Δ ≤ X₀)
    (hp : Price e (p 0))
    (hh : ∀ t ∈ delta, High (4*X₀) (u t - u 0) ∧ High (e+4*X₀) (p t - p 0)) :
    Tame (e + (2*X₀+6*Δ)) (fun t => p t ⬝ᵥ V t) := by
  apply tame_wobble
  intro t ht
  obtain ⟨c, hc, hs'⟩ := h.slow (fun t ht => (hh t ht).1) t ht
  have := (hs t ht).pos

  have hv : Price (-Δ) (V t) := by
    obtain ⟨r, ⟨hr, _⟩, hsplit⟩ := h.split
    obtain ⟨d, hd, hh⟩ := hsplit t ht
    have hz : Price (-Δ) (V t - d • kc b (u t)) := hh.mono (by linarith)
    simpa only [sub_add_cancel] using
      hz.add ((hd.price.smul (hs t ht).price).mono (by linarith))
  have ht₁ := Healthy.dot_price hp hs'
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at ht₁
  have ht₂ := Healthy.dot_price (hh t ht).2.price hv
  rw [sub_dotProduct] at ht₂
  exact ⟨c, hc, by simpa only [sub_add_sub_cancel] using
    (ht₂.mono (show e + (2*X₀+6*Δ) ≤ _ by linarith)).add ht₁⟩

variable [Request] [Design] [Forecast] {s : Slip} {x : K}

private theorem grip_tame (h : Grip b (X s x) s.dialPrices.Δ u V)
    (hr : Ray s x e u p) (ha : AGap b s x e u p)
    (hs : ∀ t ∈ delta, Shadow b s.dialPrices.Δ (u t))
    (hx : 10*s.dialPrices.Δ ≤ X s x) :
    Tame (e + (2*X s x+6*s.dialPrices.Δ)) (fun t => p t ⬝ᵥ V t) := by

  rcases ha with hslow | ⟨hn, hg⟩
  · exact h.slow_tame hs hx (hr.pe 0 zero_mem_delta).price hslow
  obtain ⟨r, ⟨hr₀, hr₁⟩, hsplit⟩ := h.split
  rcases hg with hg | ⟨d, hd, hg⟩
  · left
    intro t ht
    obtain ⟨c, hc, hv⟩ := hsplit t ht
    have := (hs t ht).pos
    have he := (hs t ht).error (hr.pe t ht).price le_rfl (hn t ht) (hg t ht) (h.orthog t ht) hv
    have hp := hc.price.mul (hg t ht)
    change Price _ (p t ⬝ᵥ V t)
    unfold band at hp
    rw [← sub_add_cancel (p t ⬝ᵥ V t) (c * (p t ⬝ᵥ kc b (u t)))]
    exact (he.price.mono (by linarith)).add (hp.mono (by linarith))
  right
  refine ⟨r + d, fun t ht => ?_⟩
  obtain ⟨c, hc, hv⟩ := hsplit t ht
  have he := (hs t ht).error (hr.pe t ht).price hd.le (hn t ht) (hg t ht).price
    (h.orthog t ht) hv
  simpa only [add_sub_cancel] using (hc.mul (hg t ht)).add (he.mono (by linarith))

/-- Angular probe test for a glider leg despite possibly very fine
resolution near the glider direction. -/
theorem Grips.probe {τ : K} {g : K → K4 → Wing.M4} {a : K → Stave K}
    {B : K → K4 → K}
    (h : Grips b (X s x) s.dialPrices.Δ u τ g a B)
    (hr : Ray s x e u p) (ha : AGap b s x e u p)

    (hs : ∀ t ∈ delta, Shadow b s.dialPrices.Δ (u t))
    (hx : 10*s.dialPrices.Δ ≤ X s x) :
    Probe e τ g a B (fun t => b.pocketChart (u t)) p where
  arc := hr.mom
  scale_p := hr.pe
  at_gate i := by
    rcases h.at_gate i with hd | ⟨ha', hg, hb, he, hv⟩
    · exact .inl hd
    right
    refine ⟨ha', hg, hb, ?_, _, he, grip_tame hv hr ha hs hx⟩
    exact Arc.sum (s := Finset.univ) (f := fun t j => p t j *
      Pen.Glass.V τ (g t) (a t) i (b.pocketChart (u t)) j) fun j _ =>
        (hr.mom.apply j).mul (hv.arc.apply j)

end D.Clip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

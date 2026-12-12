module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingResidueExponential
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart

/-!
# The low projection preserves decay on a strip
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Matrix Set FiberVariation
open scoped Matrix.Norms.Operator

variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

def price (g : Mat n) := ‖g‖ * ‖g⁻¹‖

lemma price_nn (g : Mat n) : 0 ≤ price g := mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma price_mul (g h : Mat n) : price (g*h) ≤ price g * price h := by
  unfold price
  rw [Matrix.mul_inv_rev]
  exact (mul_le_mul (norm_mul_le ..) (norm_mul_le ..) (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

lemma inv_one_cont : ContinuousAt Inv.inv (1 : Mat n) := by
  apply continuousAt_matrix_inv
  rw [det_one, Ring.inverse_eq_inv']
  exact continuousAt_inv₀ one_ne_zero

lemma price_near {s : ℝ} (hs : 1 < s) : ∀ᶠ g : Mat n in 𝓝 1, price g ≤ s := by
  have c : ContinuousAt price (1 : Mat n) := continuousAt_id.norm.mul inv_one_cont.norm
  suffices h : price (1 : Mat n) ≤ 1 from c.eventually (ge_mem_nhds (h.trans_lt hs))
  rw [price, show (1 : Mat n)⁻¹ = 1 by simp]
  cases isEmpty_or_nonempty n
  · rw [Subsingleton.elim (1 : Mat n) 0]
    simp
  · simp

lemma low_le {B : Pairing n} {F A : Filtration n} (hp : B.Positive F)
    {g} (h : B.Gauge F A g) (p x) :
    ‖low B p A x‖ ≤ ‖1 - B.P F p‖ * price g * ‖x‖ := by
  have e : g *ᵥ g⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, mat_mul_inv h.unit, one_mulVec]
  conv_lhs => rw [← h.push, ← e, low_push hp h.isom]
  have r (v) : low B p F v = (1 - B.P F p) *ᵥ v := by
    rw [sub_mulVec, one_mulVec, low, high]
  rw [r, mulVec_mulVec, mulVec_mulVec]
  apply (linfty_opNorm_mulVec ..).trans
  gcongr
  rw [price, ← mul_assoc, mul_comm ‖1 - B.P F p‖]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))

lemma crew {B : Pairing n} {f : ℂ → Filtration n}
    (h : ∀ᶠ z in sky, B.Positive (f z) ∧ Horizontal f z)
    {s : ℝ} (hs : 1 < s) :
    ∃ F K, B.Positive F ∧ 0 ≤ K ∧
      ∀ᶠ z in strip 1, ∃ g, B.Gauge F (f z) g ∧ price g ≤ K * s ^ level z := by
  obtain ⟨c,-,hc⟩ := sky_basis.mem_iff.mp h
  obtain ⟨F,v⟩ := Pairing.variation (f := fun z : Unit → ℂ => f (z ())) (c := c)
    (fun z hz => (hc (show z () ∈ plane c from hz ())).1)
    (fun z hz => (hc (show z () ∈ plane c from hz ())).2.comp (φ := fun z : Unit → ℂ => z ())
      ((ContinuousLinearMap.proj () : (Unit → ℂ) →L[ℂ] ℂ).analyticAt z))
  obtain ⟨d,hd,-,step⟩ := v.step (price_near hs)
  obtain ⟨N,hN⟩ := exists_nat_gt (c + 2/d)
  let a (k : ℕ) : ℂ := ⟨0,k⟩
  have ha (k) (hk : N ≤ k) : (k : ℝ) > c + 2/d := hN.trans_le (by exact_mod_cast hk)
  have hi (k) (hk : N ≤ k) : High c (fun _ : Unit => a k) :=
    fun _ => (lt_add_of_pos_right _ (by positivity)).trans (ha k hk)
  have next (k) (hk : N ≤ k) (g) (hg : B.Gauge F (f (a k)) g)
      (w : ℂ) (hw : ‖w - a k‖ ≤ 2) :
      ∃ g', B.Gauge F (f w) g' ∧ price g' ≤ price g * s := by
    have b : 2 ≤ d * (k - c) := (div_le_iff₀' hd).mp (by linarith [ha k hk])
    obtain ⟨m,hm,h'⟩ := (step _ (fun _ => w) _ (hi k hk) hg (fun _ => hw.trans b)).2
    exact ⟨_,h',(price_mul ..).trans (mul_le_mul_of_nonneg_left hm (price_nn _))⟩
  obtain ⟨u,hu⟩ := v.gauge _ (hi N le_rfl)
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  have grow (k) (hk : N ≤ k) : ∃ g, B.Gauge F (f (a k)) g ∧ price g ≤ price u * s ^ k := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨_,hu,le_mul_of_one_le_right (price_nn _) (one_le_pow₀ hs.le)⟩
    | succ k hk ih =>
      obtain ⟨g,hg,hp⟩ := ih
      obtain ⟨m,hm,hq⟩ := next k hk g hg (a (k+1))
        ((Complex.norm_le_abs_re_add_abs_im _).trans (by simp [a]))
      rw [pow_succ, ← mul_assoc]
      exact ⟨m,hm,hq.trans (mul_le_mul_of_nonneg_right hp hs0)⟩
  refine ⟨F, price u * s, v.ref, mul_nonneg (price_nn _) hs0, strip_iff.mpr ?_⟩
  filter_upwards [level_top.eventually (eventually_ge_atTop N),
    sky_im.eventually (eventually_ge_atTop 0)] with z hz hi hr
  obtain ⟨g,hg,hp⟩ := grow _ hz
  have b : ‖z - a (level z)‖ ≤ 2 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [← one_add_one_eq_two]
    simpa [a] using add_le_add hr (level_delta z hi)
  obtain ⟨m,hm,hq⟩ := next _ hz g hg z b
  rw [mul_right_comm]
  exact ⟨m,hm,hq.trans (mul_le_mul_of_nonneg_right hp hs0)⟩

lemma DecaysOnStrip.lower {B : Pairing n} {f : ℂ → Filtration n} {v : ℂ → n → ℂ}
    (hv : DecaysOnStrip 1 v) (h : ∀ᶠ z in sky, B.Positive (f z) ∧ Horizontal f z)
    (p : ℤ) : DecaysOnStrip 1 (fun z => low B p (f z) (v z)) := by
  obtain ⟨r,L,r0,r1,hL,hv⟩ := hv
  obtain ⟨s,s1,sr⟩ := exists_between (show 1 < 1/r from (one_lt_div r0).mpr r1)
  have s0 := zero_lt_one.trans s1
  obtain ⟨F,K,hF,hK,h⟩ := crew h s1
  refine ⟨s*r, ‖1 - B.P F p‖ * K * L, by positivity, (lt_div_iff₀ r0).mp sr, by positivity, ?_⟩
  filter_upwards [hv,h] with z hv hg
  obtain ⟨g,hg,hp⟩ := hg
  refine (low_le hF hg p _).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) hv (norm_nonneg _)
    (by positivity)).trans (le_of_eq (by rw [mul_pow]; ring))

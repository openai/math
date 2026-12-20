module
public import OAI.NumberTheory.BSD.C02.Fiscal.Audit
import OAI.NumberTheory.RankCircuits.Cash

/-!
# The sharp premium

A booked matrix invoice costs at most its plain version plus the cash
charge, once size is large. **Ledger inequality**: uniform in context
and applies even when the ultimate price needs no fee for the matrix.
We use a secant comparison in the coefficient z of the gain, then
strip both matrices to estimate the longer secant. A Taylor estimate
over the columns gives the charge.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun
open Transcendence.Tensor Filter RankCircuits
open scoped Classical Topology

variable {α : Type} {r : ℝ}

lemma light_secant {X : Type} [Finite X] {L : Layout Site X} {u v : X → ℝ} {T : X → ℂ}
    {t : ℕ+} (P : Rot.Warm t) (hr : r ∈ Set.Icc 0 1) (hu : L.IsScore u) (hv : L.IsScore v)
    {c ε : ℝ} (hε : 0 < ε)
    (h : P.val L (light t v T) ≤ P.val L (light t u T) + ↑(c + ε)) :
    P.val L (light t (fun x => blend r (u x) (v x)) T) ≤
      P.val L (light t u T) + ↑(r*c + ε) := by
  by_cases he : T = 0
  · rw [P.general.val_eq_bot.mpr ((light_eq_zero t).mpr he)]
    exact bot_le
  simp only [← P.general.coe_real _ ((light_eq_zero t).not.mpr he),
    ← WithBot.coe_add, WithBot.coe_le_coe] at h ⊢
  apply (light_blend_exact P hr hu hv he).trans
  unfold blend; cash [hr.1,hr.2]

lemma twin_secant {X Y : Ix → Type} [∀ d, Fintype (X d)] [∀ d, Fintype (Y d)]
    {p q : Site} {A : BeamData α X Y} {u v w : Lev X} {b : Lev Y} {c : Ix → ℝ}
    (hr : r ∈ Set.Icc 0 1) (h : twin p q A v b ≤ twin p q A u b + bill c)
    (hw : ∀ d i, w d i = blend r (u d i) (v d i)) :
    twin p q A w b ≤ twin p q A u b + bill (fun d => r * c d) := by
  simp only [twin, plate, beam, mint_pay] at h ⊢
  intro ε hε
  filter_upwards [h hε] with d hd P C
  specialize hd P C
  let L := ((Layout.atom p (X d)).prod (Layout.atom q (Y d))).prod C.loc
  let f (z : Lev X) (x : (X d × Y d) × C.X) := z d x.1.1 + b d x.1.2
  let T (x : (X d × Y d) × C.X) := ∑ᶠ a, A d a x.1.1 x.1.2 * C.val x.2 a
  have hl z : L.IsScore (f z) := by
    have e := ((Layout.isScore_atom p (z d)).prod (Layout.isScore_atom q (b d))).prod
      (Layout.IsScore.const C.loc 0)
    simpa only [f, add_zero] using e
  have he (z : Lev X) :
      ((beamPost p q (fun k a i j => glow k.t (z k i + b k j) * A k a i j) d).prod C).eval P =
        P.val L (light d.t (f z) T) := by
    unfold Post.eval
    congr 1
    funext x; simp only [Post.total, light, T, f, mul_assoc, mul_finsum]
  rw [he v, he u] at hd
  have hfw : f w = fun x => blend r (f u x) (f v x) := by
    funext x; simp only [f, hw, blend_add, blend_self]
  rw [he w, he u, hfw]
  exact light_secant P hr (hl u) (hl v) hε hd

namespace Audit

variable {K : Type} [Field K] (w : Cash K) (σ : Arch K) {s δ β : ℝ}

def net (s z : ℝ) : Ix → ℝ :=
  fun d => wire w σ s z d - wire w σ s 0 d + 2 * s * w.b

section

variable [Finite α] (f : α → w.X) (c : ℝ)

lemma strip (hs : 0 ≤ s) (z) :
    rebased w σ f c s z ≤ plain w σ f c s + bill (net w σ s z) := by
  apply (rebased_le w σ f c hs z).trans
  let cost := net w σ s z - (fun _ => s * w.b)
  have h := add_le_add_left (bare_le w σ f c hs 0) (bill cost)
  rw [rebased_zero, add_assoc, ← bill_const, ← map_add,
    show (fun _ => s * w.b) + cost = net w σ s z from add_sub_cancel _ _] at h
  apply le_trans _ h
  unfold bare
  rw [← bill_const, add_assoc, add_assoc, ← map_add, ← map_add]
  apply le_of_eq
  congr 2
  funext d
  simp only [cost, net, Pi.add_apply, Pi.sub_apply]
  ring

lemma compare (hs : 0 ≤ s) {z : ℝ} (hz : 1 ≤ z) :
    actual w σ f c s ≤ plain w σ f c s + bill (fun d => z⁻¹ * net w σ s z d) := by
  rw [actual_eq w σ f c hs]
  have hp : 0 < z := one_pos.trans_le hz
  refine twin_secant ⟨by positivity, inv_le_one_of_one_le₀ hz⟩
    (strip w σ f c hs z) (fun d i => ?_)
  unfold adjLev blend; cash only [hp]

end

lemma tilt_limit :
    Tendsto (w.tilt σ) divF (𝓝 (limUnder divF (w.tilt σ))) ∧ -w.B ≤ limUnder divF (w.tilt σ) := by
  have he : ∀ᶠ t in divF, w.tilt σ t ∈ Set.Icc (-w.B) w.B := by
    filter_upwards [w.ell_bound σ] with t ht
    apply abs_le.mp
    have hp : 0 < ∑ i, Real.exp ((w.g t).score i / w.A) := by positivity
    rw [Cash.tilt, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [abs_div, abs_of_pos (show 0 < (t : ℝ) by positivity), div_le_iff₀ (by positivity)]
    exact ht i
  obtain ⟨b,hb,h⟩ := isCompact_Icc.ultrafilter_le_nhds (divUF.map (w.tilt σ))
    (s := Set.Icc (-w.B) w.B) (le_principal_iff.mpr he)
  change Tendsto (w.tilt σ) divF (𝓝 b) at h
  rw [h.limUnder_eq]
  exact ⟨h,hb.1⟩

/-- Drop s in the longer secant and estimate by Taylor. -/
lemma slope (hs : 0 < s) (hδ : 0 < δ) (hβ : β ≤ 1) (hb : δ * w.B ≤ β * w.A) :
    Under (fun d => (s * δ)⁻¹ * net w σ s (s * δ) d)
      (fun _ => limUnder divF (w.tilt σ) + (β^2 * w.A + 2 * w.b) / δ) := by
  apply Under.trans _ (Under.of_limit (((tilt_limit w σ).1.comp tendsto_t).add tendsto_const_nhds))
  apply Under.of_eventually
  filter_upwards [gain_bound w σ] with d hg
  let x := (w.g d.t).score
  have he : adjLev w σ s (s * δ) d = fun i => s * (x i + δ * gain w σ d i) := by
    funext i; rw [adjLev, colLev, mul_add, mul_assoc]
  have hz : adjLev w σ s 0 d = fun i => s * x i := by rw [adjLev_zero]; rfl
  rw [Function.comp_apply, net, wire, wire, he, hz, pool_scale hs w.A_pos, pool_scale hs w.A_pos]
  have hh : pool w.A (fun i => x i + δ * gain w σ d i) - pool w.A x
      ≤ δ * w.tilt σ d.t + β^2 * w.A := by
    refine pool_taylor w.A_pos x hβ (fun i => ?_)
    rw [abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (hg i) hδ.le).trans hb
  cash only [hh, hs, hδ]

/-- Sharp ledger inequality. No dependence on label type or context. -/
lemma sharp :
    ∀ᶠ s in atTop, ∀ {α : Type} [Finite α] (f : α → w.X) (c : ℝ),
      actual w σ f c s ≤ plain w σ f c s + coin (w.charge σ) := by
  by_cases easy : w.B ≤ w.charge σ
  · exact (eventually_ge_atTop 0).mono fun _ hs _ _ _ _ =>
      (actual_le w σ _ _ hs).trans (add_le_add le_rfl (coin_mono easy))
  let β := Real.sqrt (w.b / w.A)
  have hratio : 0 < w.b / w.A := div_pos w.b_pos w.A_pos
  have hp : 0 < β := Real.sqrt_pos.2 hratio
  have hsq : β^2 * w.A = w.b := by
    rw [Real.sq_sqrt hratio.le, div_mul_cancel₀ _ w.A_pos.ne']
  have hc : limUnder divF (w.tilt σ) + 4*w.B*β < w.B := lt_of_not_ge easy
  have htilt := (tilt_limit w σ).2
  have hB : 0 < w.B := by cash only [htilt,hc,w.B_nonneg,hp]
  have hβ : β ≤ 1 := by cash only [htilt,hc,hB]
  let δ := β * w.A / w.B
  have hδ : 0 < δ := div_pos (mul_pos hp w.A_pos) hB
  have hb : δ * w.B = β * w.A := div_mul_cancel₀ _ hB.ne'
  have ha : limUnder divF (w.tilt σ) + (β^2 * w.A + 2*w.b) / δ ≤ w.charge σ := by
    refine add_le_add le_rfl (show _ ≤ 4*w.B*β from ?_)
    cash only [hb,hδ,hsq,w.b_pos]
  filter_upwards [eventually_ge_atTop (1/δ)] with s hs α _ f c
  have hs' := (one_div_pos.mpr hδ).trans_le hs
  exact (compare w σ f c hs'.le ((div_le_iff₀ hδ).mp hs)).trans
    (add_le_add le_rfl ((slope w σ hs' hδ hβ hb.le).trans (Under.const_iff.mpr ha)).bill_le)

end Audit
end OAI.NumberTheory.BSD.C02.Mill.Sun

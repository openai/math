module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Crude

import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Grid lemma for increments of a diagonal

After passing an initial threshold we can sharpen thin-grid
generation. This will give the sharp derivative in the
Single (one matched pair) dimension calculation of §16.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter Filter

namespace Reel
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {σ : Type*} {b : BaseGeo X} (r : Reel b σ)

private lemma small_tests (sp : r.Spreads) (hom : r.Homogeneous)
    {H} (nn : 0 ≤ H) (cap : ∀ u, b.age u ≤ b.age H)
    {d e U} (pos : 0 < d)
    (take : ∀ u P y z, 0 ≤ u → u ≤ H → y < d → u + (b.L*y + z) < e →
      r.rect u ⟨P,y,z⟩ ≤ U) :
    r.diag e ≤ U := by
  rw [r.diag_left]
  refine iSup_le ?_
  rintro ⟨t,ht⟩
  obtain ⟨v,hv,k⟩ := exists_between (lt_min pos (div_pos (sub_pos.mpr ht) b.pos))
  have allSites : r.Grid Set.univ 0 := fun _ _ h =>
    r.diag_le (fun u hu s hs => h u hu s (Set.mem_univ _) (by rwa [add_zero]))
  refine r.thin sp hom allSites (mul_pos b.pos hv) t U ?_
  rintro u hu ⟨P,y,z⟩ _ (low : y ≤ v) (hz : u + z < t + 0)
  apply le_trans _ (take (min u H) P y z (le_min hu nn) (min_le_right ..)
    (low.trans_lt (lt_min_iff.mp k).1) ?_)
  · refine inf_le_inf le_rfl ?_
    rcases le_total u H with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; exact cap u
  · linarith only [hz,min_le_left u H,
      (lt_div_iff₀ b.pos).mp (low.trans_lt (lt_min_iff.mp k).2)]

private lemma sharp_grid (sp : r.Spreads) (test : r.Thorough)
    {H} (nn : 0 ≤ H) (cap : ∀ u, b.age u ≤ b.age H)
    {n : ℕ} {T : Fin n → σ} (inj : Function.Injective T)
    {m} (hm : m ∈ r.hdom) {s} (hs : 0 < s) (margin : r.Margin m (n*s))
    {δ} (g : 0 < δ) (big : r.budget < n*δ)
    {e U} (low : m = 0 ∨ H + m + 2*δ < e)
    (take : ∀ i, r.Covered (T i) (e+s) U) :
    r.diag e ≤ U := by
  refine r.small_tests sp (test.homogeneous r) nn cap (div_pos g b.pos)
    (fun u P y z h0 ub yd h => ?_)
  obtain ⟨E⟩ := test T inj P
  refine E.force hs hm (by simpa using margin) take h0 h yd ?_
  intro V v q
  rcases low with rfl|l
  · simp [rect_eq,r.h.pkt_bot _ le_rfl]
  apply le_trans _ (test.grid r inj g big (e-δ) V ?_)
  · refine r.rect_diag h0 (s:=⟨q,δ/b.L,m⟩) ?_
    simp only [Stamp.cost,mul_div_cancel₀ _ b.pos.ne']
    linarith only [l,ub]
  · rintro x gx ⟨_,a,c⟩ ⟨i,rfl⟩ k
    rw [sub_add_cancel] at k
    exact v i x a c gx k


/-- After passing a base threshold t the thin-grid width required
improves to slightly more than

    (range − 2*m) / (lower frequency * N),

where m can be any horizontal depth with m+H<t, or zero.
This is for sufficiently large N, for a geometry capped at age
cost H: through that age is already all the age filtration ever sees. -/
lemma sharper_grid (sp : r.Spreads) (test : r.Thorough)
    {H} (nn : 0 ≤ H) (cap : ∀ u, b.age u ≤ b.age H)
    {m} (hm : m ∈ r.hdom) {t} (low : m = 0 ∨ H + m < t)
    {x} (gx : 0 < x) (high : r.range - 2*m < x) :
    ∀ᶠ n : ℕ in atTop, let d := x / b.freq.lo / n
      ∀ T : Fin n → σ, Function.Injective T →
      ∀ U, r.diag t ≤ U →
      ∀ e, (∀ i u z, 0 ≤ u → u + z < e + b.L*d → r.rect u ⟨T i,d,z⟩ ≤ U) →
        r.diag e ≤ U := by
  obtain ⟨δ,g,h⟩ : ∃ δ, 0 < δ ∧ (m = 0 ∨ H+m+2*δ ≤ t) := by
    rcases low with h|h
    · exact ⟨_, zero_lt_one, Or.inl h⟩
    · exact ⟨_, half_pos (sub_pos.mpr h), Or.inr (by linarith only)⟩
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (r.budget/δ))]
    with n gn big
  intro d T inj U base e take
  have gp : (0:ℝ) < n := by exact_mod_cast gn
  obtain ⟨z,w,k⟩ := exists_between (max_lt gx high)
  obtain ⟨gz,hz⟩ := max_lt_iff.mp w
  let s := b.L*(z/b.freq.lo/n)
  have hs : 0 < s := mul_pos b.pos (div_pos (div_pos gz b.positive) gp)
  have sd : s < b.L*d := mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (div_lt_div_of_pos_right k b.positive) gp) b.pos
  have margin : r.Margin m (n*s) := by
    refine ⟨_, sub_pos.mpr hz, fun v lo hi => ?_⟩
    have : n*s/b.L*b.freq.lo = z := by
      unfold s
      field_simp [b.positive.ne',b.pos.ne',gp.ne']
    unfold range
    linarith only [mul_le_mul_of_nonneg_right hi (r.v.lo.ge.trans r.v.span.ok), this,
      mul_le_mul_of_nonneg_left lo (div_nonneg (mul_pos gp hs).le b.pos.le)]
  refine r.thin_of (G:=Set.range T) sp (test.homogeneous r) ?_ sd e ?_
  · intro a covered
    rcases le_or_gt a t with le|lt
    · exact le_trans (r.diag_le (fun u nu p q => r.rect_diag nu (q.trans_le le))) base
    · exact r.sharp_grid sp test nn cap inj hm hs margin g ((div_lt_iff₀ g).mp big)
        (h.imp_right (·.trans_lt lt)) (fun i u y z n => covered u n ⟨T i,y,z⟩ ⟨i,rfl⟩)
  · rintro u nu ⟨_,y,z⟩ ⟨i,rfl⟩ k l
    exact (r.rect_mono le_rfl k le_rfl).trans
      (take i u z nu (l.trans (by gcongr)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel

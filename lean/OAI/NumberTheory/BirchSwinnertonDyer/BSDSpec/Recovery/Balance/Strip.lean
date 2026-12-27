module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance.Segment
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Cone

/-!
# Strip corollaries
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance
open Finset Real Filter Topology
set_option autoImplicit false

open Discrepancy

lemma weaken {m : ℂ → ℝ} {S S' : Set ℂ} {k k' v v' : ℝ}
    (H : Signal m S k v) (sub : S ⊆ S') (hk : k' ≤ k) (hv : v' ≤ v) :
    Signal m S' k' v' where
  count := by
    obtain ⟨A,n,hA⟩ := H.count
    exact ⟨A,hk.trans_lt n,fun z hz => ⟨sub (hA z hz).1,(hA z hz).2⟩⟩
  test K hK := by
    obtain ⟨f,t,z,p⟩ := H.test K (hK.trans hk)
    exact ⟨f,⟨(fun x hx => t.zero x (fun e => hx (sub e))), t.bound, t.lip⟩, z, hv.trans_lt p⟩

lemma log_small {c : ℝ} (hc : 0 < c) : ∀ᶠ x in atTop, log x ≤ c*x := by
  filter_upwards [isLittleO_log_id_atTop.bound hc, eventually_ge_atTop (0:ℝ)] with x h hx
  rw [norm_eq_abs,norm_eq_abs,id_eq,abs_of_nonneg hx] at h
  exact (le_abs_self _).trans h

variable (T U : Target)

/-- Fixed strip corollary. We parameterize by half the starting height. -/
public theorem strip (hne : ¬ T.A.Isogenous U.A)
    (g : ℕ) (hg : 1 ≤ g) (ht : T.g ≤ g) (hu : U.g ≤ g)
    (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1/(16*(g:ℝ)^2))
    (η : ℝ) (he : 0 < η) :
    ∃ c > 0, ∀ᶠ R : ℝ in atTop,
      Signal (T.m - U.m) {z | -(1/2) + δ < z.re ∧ z.im ∈ Set.Icc (2*R) (4*R)}
        (c*R*log R) ((2*R)^(1-η)) := by
  obtain ⟨δ',up,ok⟩ := exists_between hd'
  obtain ⟨D,lo,hi⟩ := exists_between (show 1/2-δ' < 1/2-δ by linarith)
  obtain ⟨c,hc,C,hC,seg⟩ :=
    segment T U hne g hg ht hu δ' (hd.trans up) ok 3
  obtain ⟨b,hb,hb'⟩ := exists_between
    (show 0 < min (1/100) (η/10) from lt_min (by norm_num) (by positivity))
  rw [lt_min_iff] at hb'
  let s := D - (1/2-δ')
  have hs : 0 < s := sub_pos.mpr lo

  refine ⟨c*b,mul_pos hc hb,?_⟩
  filter_upwards [(tendsto_log_atTop.const_mul_atTop hb).eventually seg,
    eventually_gt_atTop (1:ℝ), eventually_ge_atTop s, Box.segmentLaw T U,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (log_small (show 0 < b*s/(C*2) by positivity)),
    (tendsto_log_atTop.const_mul_atTop (show 0 < η-10*b by linarith)).eventually
      (eventually_ge_atTop (log 2 * (1-η)))]
    with R seg' r minr prior hi' tiny offset
  have rp := zero_lt_one.trans r
  have lp := log_pos r
  change 1 ≤ log (log R) at hi'
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at tiny
  refine weaken (seg' (3*R) R D (2*log (log R)) (by linarith) prior
    ((le_log_iff_exp_le rp).mp (by linarith [mul_le_mul_of_nonneg_right hb'.1.le lp.le]))
    (by change _ ≤ _ * min R s; rw [min_eq_right minr]; linarith)) ?_
      (by apply le_of_eq; ring) ?_
  · rintro z ⟨x,y⟩
    rw [abs_le] at y
    exact ⟨by linarith,by constructor <;> linarith⟩
  rw [rpow_def_of_pos (by positivity), log_mul (by norm_num) rp.ne']
  conv_rhs => lhs; rw [← exp_log rp]
  rw [← exp_add, exp_le_exp]
  linarith

/-- Widening strip. Given any linear allowance of sparse changes,
the bounded-Lipschitz noise needed at heights [2R,4R] is Ω(R). -/
public theorem widening (hne : ¬ T.A.Isogenous U.A)
    (γ : ℝ) (hγ : 0 < γ) (B : ℝ) :
    ∃ e > 0, ∀ᶠ R : ℝ in atTop,
      Signal (T.m - U.m)
        {z | -γ * log (log (3+z.im)) < z.re ∧ z.im ∈ Set.Icc (2*R) (4*R)}
        (B*R) (e*R) := by
  let g := max 1 (max T.g U.g)
  have hg : 1 ≤ g := le_max_left _ _
  obtain ⟨δ,hd,hd'⟩ := exists_between
    (show 0 < 1/(16*(g:ℝ)^2) by positivity)
  obtain ⟨c,hc,C,hC,seg⟩ := segment T U hne g hg
    ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..)) δ hd hd' 3
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hγ zero_lt_one)
  rw [lt_min_iff] at ha'
  obtain ⟨ℓ,seg',hb,hw⟩ := (seg.and
    ((eventually_ge_atTop (B/c)).and (eventually_ge_atTop (2*C/a)))).exists
  rw [div_le_iff₀ hc] at hb
  rw [div_le_iff₀ ha] at hw
  let θ := 1/2-δ
  have growth : Tendsto (fun R => (γ-a)*log (log R)) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).const_mul_atTop (sub_pos.mpr ha'.1)
  refine ⟨exp (-10*ℓ), exp_pos _, ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), Box.segmentLaw T U,
    eventually_ge_atTop (exp (100*ℓ)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    growth.eventually (eventually_gt_atTop θ)] with R r prior hi hi' slack
  have rp := zero_lt_one.trans r
  have lp := log_pos r
  change 1 ≤ log (log R) at hi'
  have nn := (zero_le_one.trans hi')
  have room : C*(2*log (log R)) ≤ ℓ * min R (θ + a*log (log R) - θ) := by
    have minr : a*log (log R) ≤ R :=
      (mul_le_of_le_one_left nn ha'.2.le).trans
        (by linarith [log_le_sub_one_of_pos rp, log_le_sub_one_of_pos lp])
    rw [add_sub_cancel_left, min_eq_right minr]
    linarith [mul_le_mul_of_nonneg_right hw nn]
  refine weaken (seg' (3*R) R _ _ (by show 1 ≤ 2*log (log R); linarith) prior hi room) ?_
    (by linarith [mul_le_mul_of_nonneg_right hb rp.le]) (mul_comm ..).le
  rintro z ⟨x,y⟩
  rw [abs_le] at y
  have b := mul_le_mul_of_nonneg_left
    (log_le_log lp (log_le_log rp (show R ≤ 3+z.im by linarith))) hγ.le
  exact ⟨by linarith,by constructor <;> linarith⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance

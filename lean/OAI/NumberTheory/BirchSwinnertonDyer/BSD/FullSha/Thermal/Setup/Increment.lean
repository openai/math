module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Rect.Product

/-!
# Comparison principles for leg payments

We work directly with exponential densities in defining payments.
Adding targets earns at least the plain interaction for the second target.
This follows on each band of the second target by restricting finite
boosts. In the common-target case the aggregate obeys the reverse bound via
supermodularity and fresh conditioning. We also prove radial concavity from
zero, using the exponential's local linearity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal

open BSD.P2 BSD.P2.SimpleScore
open Filter hiding map_inf map_sup map_top map_bot
open scoped Topology

namespace Setup

section
variable {L : Type*} [Lattice L] [BoundedOrder L]

lemma layers {X : SimpleScore L} (hX : 0 ≤ X) {f g : L → ℝ} (hb : f ⊥ = g ⊥)
    (hle : f ≤ g) : X.lovasz f ≤ X.lovasz g := by
  refine MeasureTheory.integral_mono (X.integrable_lovasz f) (X.integrable_lovasz g) ?_
  intro a
  dsimp
  have h := hX a
  by_cases ha : a ≤ 0
  · simp [ha] at h
    simp [ha, h]
  · simpa [ha, hb] using hle (X.level a)
end

namespace Trial

variable {s : Setup} {p : s.Path} (e : Trial p) (l : Option s.I) {c : ℝ}

lemma boost_add (c n T U) : e.boost l c n (T+U) =
    (U.scale (p.u c n)).pushL (e.R n).right + e.boost l c n T := by
  rw [add_comm T, boost, scale_add]
  simpa [boost] using (e.R n).sum_add 0 (U.scale (p.u c n)) ((p.B n).X l) (T.scale (p.u c n))
    (p.B n).amb.full.vol.modular s.probe.full.vol.modular (e.U n).full.isSize

lemma pay_incr_of_gr (hc : 0 < c) {x y T U} (hxy : x ≤ y)
    (h : ∀ n, let b : Band (e.U n).L := ⟨e.q.eval n x, e.q.eval n y, e.q.eval_mono n hxy⟩
      b.gr (e.boost l c n T) ≤ b.gr (e.boost l c n U)) :
    e.pay l c T y - e.pay l c T x ≤ e.pay l c U y - e.pay l c U x := by
  refine e.pay_incr_of_due l hc fun n => ?_
  have t := law_le_of_le ((e.U n).full.vol.grFn _).mono (h n) (s.ψ_mono l)
  rw [Band.law_gr_eval _ _ (e.U n).full.vol.modular,
    Band.law_gr_eval _ _ (e.U n).full.vol.modular] at t
  exact t

lemma pay_add_lower (hc : 0 < c) (T U z) {x y} (hxy : x ≤ y)
    (hy : y ≤ (e.lift U).level z) :
    e.pay l c T y - e.pay l c T x + z * (e.q.ν l y - e.q.ν l x) ≤
      e.pay l c (T+U) y - e.pay l c (T+U) x := by
  have h := e.pay_incr_of_gr l hc (T := T.shift z) (U := T+U) hxy (by
    intro n b
    rw [e.boost_shift l hc, Band.gr_shift, e.boost_add]
    apply Band.shift_le_gr_add
    rw [level_pushL, level_scale _ (p.up hc n), mul_div_cancel_left₀ _ (p.up hc n).ne']
    exact e.q.eval_mono n hy)
  rw [e.pay_shift l hc, e.pay_shift l hc] at h
  linear_combination h

lemma pay_add_upper (hc : 0 < c) (T U z) {x y} (hxy : x ≤ y)
    (hx : (e.lift U).strict z ≤ x) :
    e.pay l c (T+U) y - e.pay l c (T+U) x ≤
      e.pay l c T y - e.pay l c T x + z * (e.q.ν l y - e.q.ν l x) := by
  have h := e.pay_incr_of_gr l hc (T := T+U) (U := T.shift z) hxy (by
    intro n b
    rw [e.boost_shift l hc, Band.gr_shift, e.boost_add]
    apply Band.gr_add_le_shift
    rw [strict_pushL, strict_scale _ (p.up hc n), mul_div_cancel_left₀ _ (p.up hc n).ne']
    rw [strict_lift] at hx
    exact e.q.eval_mono n hx)
  rw [e.pay_shift l hc, e.pay_shift l hc] at h
  linear_combination h

lemma pay_add (hc : 0 < c) (T U x) :
    e.pay l c T x + (e.lift U).deg (e.q.ν l) x ≤ e.pay l c (T+U) x := by
  let f (T : SimpleScore s.probe.L) y := e.pay l c T (y ⊓ x)
  have he (T) : e.pay l c T x = ∑ z ∈ (e.lift U).grid, (e.lift U).jump (f T) z := by
    rw [sum_jump _ _ (e.lift U).grid_grid]
    simp [f, e.pay_bot _ hc]
  rw [he T, he (T+U), SimpleScore.deg,
    ← sum_weighted_jump _ _ (e.lift U).grid_grid, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun z _ => e.pay_add_lower l hc T U z
    (inf_le_inf ((e.lift U).strict_le_level z) le_rfl) inf_le_left

lemma deg_le_pay (hc : 0 < c) (T x) :
    (e.lift T).deg (e.q.ν l) x ≤ e.pay l c T x := by
  simpa [e.pay_zero l hc] using e.pay_add l hc 0 T x

lemma pay_upper (hc : 0 < c) (T z) {x y} (hxy : x ≤ y)
    (hx : (e.lift T).strict z ≤ x) :
    e.pay l c T y - e.pay l c T x ≤ z * (e.q.ν l y - e.q.ν l x) := by
  simpa [e.pay_zero l hc] using e.pay_add_upper l hc 0 T z hxy hx

lemma pay_top (hc : 0 < c) (T) :
    e.pay l c T ⊤ = (e.lift T).lovasz (e.q.ν l) := by
  apply le_antisymm
  · rw [← sub_zero (e.pay l c T ⊤), ← e.pay_bot l hc T,
      ← sum_jump _ _ (e.lift T).grid_grid]
    rw [←sum_weighted_jump _ _ (e.lift T).grid_grid]
    exact Finset.sum_le_sum fun z _ => e.pay_upper l hc T z ((e.lift T).strict_le_level z) le_rfl
  · simpa using e.deg_le_pay l hc T ⊤

/-- Common-target upper band estimate from fresh conditioning. -/
lemma common_strict (hc : 0 < c) (T z) {x}
    (hx : (e.lift T).strict z ≤ x) :
    e.pot c (fun _ => T) x - e.pot c (fun _ => T) ((e.lift T).strict z) ≤
      z * (e.q.ν none x - e.q.ν none ((e.lift T).strict z)) := by
  have ht : e.q.tax ((e.lift T).strict z) / c ≤ e.q.tax x / c := by
    rw [strict_lift] at hx ⊢
    exact div_le_div_of_nonneg_right (e.tax_fresh_le hx) hc.le
  unfold pot
  rw [sub_sub_sub_comm]
  refine (sub_le_self _ (sub_nonneg.mpr ht)).trans ?_
  rw [← e.q.ν_mix x, ← e.q.ν_mix ((e.lift T).strict z),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  rw [← mul_sub, ← mul_sub, mul_left_comm z]
  exact mul_le_mul_of_nonneg_left (e.pay_upper l hc T z hx le_rfl) (s.v_pos l).le

lemma common_inf (hc : 0 < c) (T z y) :
    let a := (e.lift T).strict z
    e.pot c (fun _ => T) y - e.pot c (fun _ => T) (a ⊓ y) ≤
      z * (e.q.ν none y - e.q.ν none (a ⊓ y)) := by
  intro a
  have h1 := e.pot_super hc (fun _ => T) a y
  have h2 := e.common_strict hc T z (show a ≤ a ⊔ y from le_sup_left)
  linear_combination h1 + h2 + z * e.q.ν_mod none a y

lemma pot_common (hc : 0 < c) (T x) :
    e.pot c (fun _ => T) x ≤ (e.lift T).deg (e.q.ν none) x := by
  let f y := e.pot c (fun _ => T) (y ⊓ x)
  rw [show e.pot c (fun _ => T) x = f ⊤ - f ⊥ by simp [f, e.pot_bot hc],
    ← sum_jump _ _ (e.lift T).grid_grid, SimpleScore.deg,
    ← sum_weighted_jump _ _ (e.lift T).grid_grid]
  apply Finset.sum_le_sum
  intro z _
  have h := e.common_inf hc T z ((e.lift T).level z ⊓ x)
  dsimp only at h
  rw [← inf_assoc, inf_of_le_left ((e.lift T).strict_le_level z)] at h
  exact h

/-! ### Radial inequality -/

lemma ψ_add (x u z) :
    s.ψ l (x+u*z) = s.ψ l x + s.φ l x * u * coeff₁ (s.a l*u) z := by
  rw [ψ, ψ, φ_add, ← mul_assoc (s.a l), exp_coeff]
  have := s.a_ne l
  field_simp

variable {r q : ℝ}

private lemma radial_base (hc : 0 < c) (h : q < r) {z} (hz : 0 ≤ z) :
    ∀ᶠ n in cold, ∀ x, (1-q)*s.ψ l x + q*s.ψ l (x+p.u c n*z) ≤
      s.ψ l (x+p.u c n*(r*z)) := by
  rcases hz.eq_or_lt with hz|hz
  · exact Eventually.of_forall fun n x => by rw [←hz]; simp; exact le_of_eq (by ring)
  have hm := (p.coeff₁_lim (s.a l) c (r*z)).sub ((p.coeff₁_lim (s.a l) c z).const_mul q)
  filter_upwards [hm.eventually_const_le (sub_pos.mpr (mul_lt_mul_of_pos_right h hz))] with n hn
  intro x
  rw [ψ_add, ψ_add]
  have := s.φ_pos l x
  have := p.up hc n
  linear_combination s.φ l x * p.u c n * hn

private lemma radial_deg {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    {b} (hb : IsVol b) {X Y Z : SimpleScore L} (hq : 0 ≤ q) (hp : 0 ≤ 1-q)
    (h : (X.apply (s.ψ l)).scale (1-q) + (Y.apply (s.ψ l)).scale q ≤ Z.apply (s.ψ l))
    (x : L) :
    (1-q)*X.localLaw b x (s.ψ l) + q*Y.localLaw b x (s.ψ l) ≤ Z.localLaw b x (s.ψ l) := by
  rw [← deg_apply _ (s.ψ_mono l), ← deg_apply _ (s.ψ_mono l), ← deg_apply _ (s.ψ_mono l)]
  simp only [SimpleScore.deg]
  rw [← lovasz_scale _ _ hp, ← lovasz_scale _ _ hq]
  refine (le_deg_add _ _ hb x).trans ?_
  simpa using! deg_incr_le hb h (bot_le (a := x))

private lemma radial_fee (hc : 0 < c) (hqr : q < r) (hq : 0 ≤ q) (hr : r ≤ 1)
    {T : SimpleScore s.probe.L} (hT : 0 ≤ T) :
    ∀ᶠ n in cold, ∀ x, q * e.fee l c n T x ≤ e.fee l c n (T.scale r) x := by
  filter_upwards [(eventually_all_finset T.jumps).mpr (fun z hz =>
    radial_base l (p := p) hc hqr (jump_nonneg hT hz))] with n hn
  intro x
  have ht : (1-q)*(e.q.B n).D l x + q*e.due l c n T x ≤
      e.due l c n (T.scale r) x := by
    have hp : 0 ≤ 1-q := sub_nonneg.mpr (hqr.le.trans hr)
    rw [Board.D, due, due]
    apply radial_deg l (e.U n).full.vol hq hp
    let X := (e.q.B n).X l
    let Y := T.pushL (e.R n).right
    simp only [boost, Rect.sum, pushL_scale]
    have hx : Reads X Y X Prod.fst := Reads.fst
    have hy : Reads X Y Y Prod.snd := Reads.snd
    have hu := (p.up hc n).le
    have ha := s.ψ_mono l
    refine (((hx.apply ha).scale hp).add
      (((hx.add (hy.scale hu)).apply ha).scale hq)).le
      ((hx.add ((hy.scale (hq.trans hqr.le)).scale hu)).apply ha) ?_
    exact fun x _ y hy => hn y (T.jumps_pushL _ hy) x
  rw [fee, fee, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (e.den_pos hc n).le
  linear_combination ht

lemma pay_radial (hc : 0 < c) (hr : 0 < r) (hr' : r ≤ 1)
    {T} (hT : 0 ≤ T) (x) :
    r * e.pay l c T x ≤ e.pay l c (T.scale r) x := by
  have hid : Tendsto (fun q => q) (𝓝[<] r) (𝓝 r) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply le_of_tendsto (hid.mul_const _)
  filter_upwards [Ioo_mem_nhdsLT hr] with q hq
  apply le_of_tendsto_of_tendsto ((e.pay_lim l hc T x).const_mul q)
    (e.pay_lim l hc (T.scale r) x)
  filter_upwards [e.radial_fee l hc hq.2 hq.1.le hr' hT] with n hn
  exact hn _

/-! ### Layer integrals -/

variable {S : SimpleScore e.q.Shadow}

def dot (T) (S : SimpleScore e.q.Shadow) :=
  S.inner (e.lift T) (e.q.ν l)

def credit (c T) (S : SimpleScore e.q.Shadow) :=
  S.lovasz (e.pay l c T)

lemma dot_scale (hr : 0 ≤ r) (T S) :
    e.dot l (T.scale r) S = r * e.dot l T S := by
  rw [dot, lift_scale, inner_scale_right _ _ _ hr, dot]

lemma dot_le (hc : 0 < c) (hS : 0 ≤ S) (T) :
    e.dot l T S ≤ e.credit l c T S := by
  rw [dot, inner_deg]
  exact layers hS (by rw [deg_bot, e.pay_bot _ hc]) (e.deg_le_pay l hc T)

lemma credit_add (hc : 0 < c) (hS : 0 ≤ S) (T U) :
    e.credit l c T S + e.dot l U S ≤ e.credit l c (T+U) S := by
  rw [dot, inner_deg, credit, ←lovasz_add_fn]
  exact layers hS (by simp [e.pay_bot _ hc]) (e.pay_add l hc T U)

lemma credit_radial (hc : 0 < c) (hS : 0 ≤ S) (hr : 0 < r) (hr' : r ≤ 1)
    {T} (hT : 0 ≤ T) :
    r * e.credit l c T S ≤ e.credit l c (T.scale r) S := by
  rw [credit, ←lovasz_mul_fn]
  exact layers hS (by simp [e.pay_bot _ hc]) (e.pay_radial l hc hr hr' hT)

lemma credit_scale (hc : 0 < c) (hr : 0 < r) (T S) :
    e.credit l c (T.scale r) S = r * e.credit l (c*r) T S := by
  unfold credit
  rw [funext (e.pay_scale l hc hr T), lovasz_mul_fn]

lemma credit_lip (hc : 0 < c) {T z} (hT : 0 ≤ T) (hT' : T ≤ const z) (S S') :
    |e.credit l c T S - e.credit l c T S'| ≤ z * S.gap S' (e.q.ν l) := by
  apply lovasz_lip _ _ (e.q.ν_mod l)
  intro x y hxy
  rw [abs_of_nonneg (sub_nonneg.mpr (e.pay_mono l hc hT hxy))]
  exact e.pay_inc_le l hc hT' hxy

lemma credit_young (hc : 0 < c) (hS : 0 ≤ S) {T} (hT : 0 ≤ T) :
    e.credit l c T S ≤ (S.sq (e.q.ν l) + (e.lift T).sq (e.q.ν l))/2 := by
  refine young (e.q.ν_bot l) (e.pay_bot l hc T) ?_ hS (e.lift_nonneg hT)
  intro x z _
  rw [←e.pay_const l hc z x]
  calc
    _ ≤ e.pay l c (T ⊔ const z) x - e.pay l c (const z) x :=
      sub_le_sub (e.pay_le l hc le_sup_left x) le_rfl
    _ ≤ e.pay l c (T ⊔ const z) ⊤ - e.pay l c (const z) ⊤ := by
      linear_combination e.pay_incr l hc (show const z ≤ T ⊔ const z from le_sup_right)
        (le_top (a := x))
    _ = (e.lift T).call (const z) (e.q.ν l) 0 := by
      rw [e.pay_top _ hc, e.pay_top _ hc, call_lovasz _ _ (e.q.ν_mod l), shift_zero]
      simp only [lift, pushL_sup, pushL_const]
    _ = _ := by simp [call, pair_const_right]

/-- Aggregate layer payment with tax. -/
def B (c T) (S : SimpleScore e.q.Shadow) := S.lovasz (e.pot c T)

lemma B_eq (c T S) :
    e.B c T S = (∑ l, s.v l * e.credit l c (T l) S) - S.lovasz e.q.tax / c := by
  unfold B credit pot
  simp_rw [div_eq_inv_mul, lovasz_sub_fn, lovasz_sum_fn, lovasz_mul_fn]

lemma B_linear (hc : 0 < c) (T S S') (hr : 0 ≤ r) (hq : 0 ≤ q) :
    r * e.B c T S + q * e.B c T S' ≤ e.B c T (S.scale r + S'.scale q) := by
  unfold B
  rw [← lovasz_scale _ _ hr, ←lovasz_scale _ _ hq]
  exact le_lovasz_add _ _ (e.pot_super hc T)

end Trial

variable {s : Setup} {p : s.Path}

namespace Path

variable (p)

lemma law_sum (S : SimpleScore p.Shadow) :
    ∑ i, S.law (p.ν (some i)) = S.law (p.ν none) := by
  rw [← funext p.ν_sum]
  exact (S.law_sum_fn _ _).symm

lemma pair_sum (S T : SimpleScore p.Shadow) :
    ∑ i, S.pair T (p.ν (some i)) = S.pair T (p.ν none) := by
  rw [← funext p.ν_sum]
  exact (S.pair_sum_fn _ _ _).symm

lemma sq_sum (S : SimpleScore p.Shadow) :
    ∑ i, S.sq (p.ν (some i)) = S.sq (p.ν none) := by
  simp [SimpleScore.sq, ←p.law_sum]

lemma inner_sum (S T : SimpleScore p.Shadow) :
    ∑ i, S.inner T (p.ν (some i)) = S.inner T (p.ν none) := by
  simp [SimpleScore.inner, ←p.pair_sum]

lemma gap_sum (S T : SimpleScore p.Shadow) :
    ∑ i, S.gap T (p.ν (some i)) = S.gap T (p.ν none) := by
  simp [gap, ←p.pair_sum]

end Path

namespace Trial

variable (e : Trial p) {c : ℝ} {S : SimpleScore e.q.Shadow}

lemma dot_sum (T S) : ∑ i, e.dot (some i) T S = e.dot none T S :=
  e.q.inner_sum ..

/-- Weighted discrepancy per leg cannot exceed tax. -/
lemma discrepancy (l) (hc : 0 < c) (hS : 0 ≤ S) (T) :
    s.v l * (e.credit l c T S - e.dot l T S) ≤ S.lovasz e.q.tax / c := by
  have h : e.B c (fun _ => T) S ≤ e.dot none T S := by
    rw [dot, inner_deg]
    exact layers hS (by rw [deg_bot, e.pot_bot hc]) (e.pot_common hc T)
  rw [B_eq, sub_le_comm] at h
  have hd : e.dot none T S = ∑ l, s.v l * e.dot l T S := by
    rw [s.mix, dot_sum, ←add_mul, add_comm s.θ, s.rθ, one_mul]
  rw [hd, ←Finset.sum_sub_distrib] at h
  simp only [←mul_sub] at h
  refine le_trans (Finset.single_le_sum
    (f := fun x => s.v x * (e.credit x c T S - e.dot x T S))
    (fun l _ => ?_) (Finset.mem_univ l)) h
  exact mul_nonneg (s.v_pos l).le (sub_nonneg.mpr (e.dot_le _ hc hS T))

end Trial
end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal

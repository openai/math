module
public import OAI.NumberTheory.ShaFiniteness.Green.Base
import OAI.NumberTheory.ShaFiniteness.Green.Height

/-! High-height sequences and local contacts.

Along one universal ultrafilter on ℕ, for algebraic P,V with V of positive height,
every fixed absolute place contributes negligibly to the height of P+nV. The filter
is chosen not to contain sparse sets. No Diophantine approximation needed.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.High

private def base : Ultrafilter ℕ := .of atTop

public def U : Ultrafilter ℕ := base.bind fun i => base.map (· + i)

private theorem eventually_U {φ : ℕ → Prop} :
    (∀ᶠ n in U, φ n) ↔ ∀ᶠ i in base, ∀ᶠ n in base, φ (n + i) := Iff.rfl

private theorem base_le : (base : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

public theorem le_atTop : (U : Filter ℕ) ≤ atTop := by
  intro s hs
  rw [← eventually_mem_set] at hs ⊢
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  exact eventually_U.2 <| Eventually.of_forall fun i =>
    ((eventually_ge_atTop N).filter_mono base_le).mono fun n hn =>
      hN _ (le_trans hn (Nat.le_add_right ..))

public theorem nonsparse {φ : ℕ → Prop} (h : ∀ᶠ n in U, φ n) :
    ∃ k : ℕ, 0 < k ∧ ∃ᶠ n in atTop, φ n ∧ φ (n+k) := by
  rw [eventually_U] at h
  obtain ⟨i,hi⟩ := h.exists
  obtain ⟨j,hij,hj⟩ := (((eventually_gt_atTop i).filter_mono base_le).and h).exists
  refine ⟨j-i,Nat.sub_pos_of_lt hij, frequently_atTop.2 fun N => ?_⟩
  obtain ⟨n,hn,hni,hnj⟩ :=
    (((eventually_ge_atTop N).filter_mono base_le).and (hi.and hj)).exists
  exact ⟨n+i,le_trans hn (Nat.le_add_right ..),hni,by rwa [add_assoc, Nat.add_sub_of_le hij.le]⟩

variable {E : Geo} {P V : Pt}

public theorem nsmul_ne (hV : V ∈ Algebraic E) (hv : 0 < height E V)
    {k : ℕ} (hk : 0 < k) : k • V ≠ 0 := by
  have h : 0 < height E (k • V) := by rw [height_nsmul k hV]; positivity
  exact fun he => (not_lt_of_ge (le_of_eq (by rw [he, height_zero]))) h

open Real in
private theorem green_small (w : World) {n : ℕ} {P : Pt}
    (h : (n:ℝ) < -log (green E w P)) :
    E.rho w P ≤ E.slack w * exp (- (n:ℝ)) := by
  have hs := (zero_lt_one.trans_le (E.one_le_slack w)).le
  rcases eq_or_ne P 0 with rfl | hP
  · rw [Model.rho_zero]; positivity
  refine (E.delta_compare w P).2.trans (mul_le_mul_of_nonneg_left ?_ hs)
  rw [← green_of_ne E w hP, ← log_le_iff_le_exp (green_pos ..)]
  linarith only [h]

open Real in
private theorem not_small (P : Pt) (hV : V ∈ Algebraic E) (hv : 0 < height E V) (w : World) :
    ∀ᶠ n : ℕ in U, -log (green E w (P + n • V)) ≤ (n:ℝ) := by
  by_contra h
  obtain ⟨k,hk,hfreq⟩ := nonsparse (Ultrafilter.eventually_not.mpr h)
  let r := E.rho w (k • V)
  have hr : 0 < r := E.rho_pos w (nsmul_ne hV hv hk)
  have hexp : Tendsto (fun n : ℕ => E.slack w * exp (-(n:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul (E.slack w)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hexp.eventually (gt_mem_nhds (half_pos hr)))
  obtain ⟨n,hn,h₁,h₂⟩ := frequently_atTop.1 hfreq N
  refine lt_irrefl r ?_
  calc r = E.rho w (-(P+n • V) + (P+(n+k) • V)) := by rw [add_smul, ← add_assoc P, neg_add_cancel_left]
       _ ≤ _ := E.rho_triangle ..
       _ < r/2 + r/2 := add_lt_add
         (by rw [Model.rho_neg]; exact (green_small _ (lt_of_not_ge h₁)).trans_lt (hN n hn))
         ((green_small _ (lt_of_not_ge h₂)).trans_lt (hN _ (hn.trans (Nat.le_add_right ..))))
       _ = _ := add_halves _

public theorem cast_top : Tendsto (fun n : ℕ => (n:ℝ)) U atTop :=
  tendsto_natCast_atTop_atTop.mono_left le_atTop

public theorem eventually_pos : ∀ᶠ n : ℕ in U, 0 < (n:ℝ) :=
  cast_top.eventually (eventually_gt_atTop 0)

public theorem sq_top : Tendsto (fun n : ℕ => (n:ℝ)^2) U atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp cast_top

public theorem const_div_sq (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n:ℝ)^2) U (𝓝 0) :=
  tendsto_const_nhds.div_atTop sq_top

open Real in
public theorem green_limit (P : Pt) (hV : V ∈ Algebraic E) (hv : 0 < height E V) (w : World) :
    Tendsto (fun n : ℕ => -log (green E w (P+n • V)) / (n:ℝ)^2) U (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (const_div_sq (-log (E.slack w)))
    (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop cast_top) ?_ ?_
  · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (neg_le_neg <|
      log_le_log (green_pos ..) (green_le ..)) (sq_nonneg _)
  · filter_upwards [eventually_pos, not_small P hV hv w] with n hn h
    rw [show (1:ℝ) / n = n / (n:ℝ)^2 by field_simp]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)

public theorem height_limit (hP : P ∈ Algebraic E) (hV : V ∈ Algebraic E) :
    Tendsto (fun n : ℕ => height E (P+n • V) / (n:ℝ)^2) U (𝓝 (height E V)) := by
  let c := (quadratic_height E).diff ⟨P,hP⟩ ⟨V,hV⟩
  have h₁ := ((const_div_sq (height E P)).add
    ((tendsto_const_nhds (x:=c)).div_atTop cast_top)).add_const (height E V)
  rw [zero_add, zero_add] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_pos] with n hn
  have h := (quadratic_height E).diff_apply ⟨P,hP⟩ (n • ⟨V,hV⟩ : Algebraic E)
  rw [map_nsmul, nsmul_eq_mul] at h
  change n * c = height E (P+n • V) - height E P - height E (n • V) at h
  rw [height_nsmul n hV] at h
  field_simp
  linarith only [h]

public theorem eventually_ne (hP : P ∈ Algebraic E) (hV : V ∈ Algebraic E)
    (hv : 0 < height E V) : ∀ᶠ n : ℕ in U, P+n • V ≠ 0 := by
  filter_upwards [(height_limit hP hV).eventually (lt_mem_nhds hv)] with n hn
  change 0 < height E (P+n • V) / (n:ℝ)^2 at hn
  exact fun he => (lt_irrefl (0:ℝ)) (by rwa [he,height_zero,zero_div] at hn)

open Real in
/-- An algebraic point of positive height, by taking large integral x-coordinate. -/
public theorem exists_positive (E : Geo) : ∃ V ∈ Algebraic E, 0 < height E V := by
  let C := asum (fun w => log (E.slack w))
  obtain ⟨N,hN⟩ := exists_nat_gt (exp C)
  have hN' := (exp_pos _).trans hN
  obtain ⟨V,hv,hx⟩ := E.T.x_surj N
  have hV : V ∈ Algebraic E := by
    refine algebraic_of_finite_orbit ((Set.finite_singleton (-V)).insert V) ?_
    intro g _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (E.T.x_eq_iff (by simpa using hv) hv).mp (by rw [E.auto_x,hx,map_natCast])
  refine ⟨V,hV,?_⟩
  have h : asum (fun w => 2 * log (green E w V) + winf (log N) w) ≤ C := by
    refine asum_mono (((WFinite.log_green hV).const_mul 2).add (.winf _)) (.log_slack E) fun w => ?_
    let t := max 1 (w.v N)
    have ht : 0 < t := zero_lt_one.trans_le (le_max_left ..)
    have htg : green E w V ^ 2 * t ≤ E.slack w := by
      simpa only [hx] using (green_xy E w V).1
    have hg := green_pos E w V
    have hlog := log_le_log (mul_pos (pow_pos hg _) ht) htg
    rw [log_mul (pow_pos hg _).ne' ht.ne', log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    refine le_trans (add_le_add le_rfl ?_) hlog
    cases w with
    | fin _ => exact log_nonneg (le_max_left ..)
    | inf g =>
      refine log_le_log hN' (le_trans ?_ (le_max_right ..))
      rw [World.v_inf,map_natCast,Complex.norm_natCast]
  rw [asum_add,asum_const_mul,asum_winf] at h
  rw [height]
  linarith only [h, (lt_log_iff_exp_lt hN').mpr hN]

end OAI.NumberTheory.BSD.High

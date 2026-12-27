module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Masks

/-!
# Probe energies via face increments
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

/-!
The price at a probe site is governed by a second moment on
a very thin face. Summing the differences of the squared score in
the inward direction gives that moment as twice the overall mean,
up to a small error. We work with explicit inequalities on the
discretizations.
-/

/-- Positive-part cap in one age. -/
def cap (c t : ℝ) := max (c - t) 0

lemma cap_nonneg (c t) : 0 ≤ cap c t := le_max_right ..

lemma cap_le {c t} (hc : c ≤ 1) (ht : 0 ≤ t) : cap c t ≤ 1 :=
  max_le ((sub_le_self _ ht).trans hc) zero_le_one

lemma cap_anti (c) : Antitone (cap c) := fun _ _ h ↦ max_le_max (sub_le_sub_left h _) le_rfl

lemma cap_add (c) {u v} (h : u ≤ v) : cap c u ≤ cap c v + (v-u) :=
  max_le (by linarith [show c-v ≤ cap c v from le_max_left ..])
    (by linarith [cap_nonneg c v])

/-- One discrete slope of the square. -/
lemma cap_sq_step (c t) {e : ℝ} (he : 0 ≤ e) :
    (cap c t)^2 - (cap c (t+e))^2 - 2*e*cap c (t+e) ∈ Set.Icc (0:ℝ) (e^2) := by
  unfold cap
  rcases le_total 0 (c - (t+e)) with h|h
  · rw [max_eq_left h,max_eq_left (by linarith)]
    constructor
    · nlinarith
    · apply le_of_eq; ring
  · rw [max_eq_right h]
    simpa [cap] using (show (cap c t)^2 ∈ Set.Icc (0:ℝ) (e^2) from
      ⟨sq_nonneg _, pow_le_pow_left₀ (cap_nonneg c t) (max_le (by linarith) he) 2⟩)

lemma e_icc {α : Type} [Fintype α] [Nonempty α] {a b} {f : α → ℝ}
    (h : ∀ x, f x ∈ Set.Icc a b) : (𝔼 x, f x) ∈ Set.Icc a b := by
  constructor
  · rw [← Fintype.expect_const (ι := α) a]
    exact expect_le_expect (fun x _ ↦ (h x).1)
  · rw [← Fintype.expect_const (ι := α) b]
    exact expect_le_expect (fun x _ ↦ (h x).2)

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r)

lemma e_diff (f : ℝ → ℝ) :
    𝔼 a, (f (M.lower a) - f (M.upper a)) = M.step * (f 0 - f 1) := by
  rw [expect_eq_sum_div_card,card_univ,M.card_age]
  let g (n : ℕ) := f (n * M.step)
  have ge (a : M.Age) : f (M.upper a) = g (a.val+1) := by simp [g,upper,lower,add_mul]
  simp_rw [ge]
  rw [show (∑ a : M.Age, (f (M.lower a) - g (a.val+1))) = g 0 - g M.n
    from (Fin.sum_univ_eq_sum_range (fun n ↦ g n - g (n+1)) M.n).trans (sum_range_sub' g M.n)]
  simp only [g,Nat.cast_zero,zero_mul]
  rw [mul_comm _ M.step,M.step_mul,step]
  ring

lemma e_face {c} (hc : c ≤ 1) :
    (cap c 0)^2 - 2 * (𝔼 a, cap c (M.upper a)) ∈ Set.Icc (0:ℝ) M.step := by
  have h (a : M.Age) :
      (cap c (M.lower a))^2 - (cap c (M.upper a))^2 - 2*M.step*cap c (M.upper a)
        ∈ Set.Icc (0:ℝ) (M.step^2) := cap_sq_step _ _ M.step_pos.le
  have e := e_icc h
  rw [expect_sub_distrib, M.e_diff (fun t ↦ (cap c t)^2), ← mul_expect,
      show cap c 1 = 0 from max_eq_right (by linarith)] at e
  constructor
  · apply le_of_mul_le_mul_left _ M.step_pos
    linarith [e.1]
  · apply le_of_mul_le_mul_left _ M.step_pos
    linarith [e.2]

def room (x : M.Ages) (i : WithBot ι) :=
  1 - ∑ l ∈ univ.erase i, M.upper (x l)

lemma room_le (x i) : M.room x i ≤ 1 :=
  sub_le_self _ (sum_nonneg fun _ _ ↦ (M.upper_pos _).le)

lemma ξ_update (x i a) :
    M.ξ (Function.update x i a) = cap (M.room x i) (M.upper a) := by
  have : ∑ l ∈ univ.erase i, M.upper (Function.update x i a l) =
      ∑ l ∈ univ.erase i, M.upper (x l) :=
    sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (mem_erase.mp hl).1]
  rw [ξ, cap, room, ← sum_erase_add _ _ (mem_univ i), this, Function.update_self,sub_add_eq_sub_sub]

def face (x : M.Ages) (i) := (cap (M.room x i) 0)^2

lemma face_le (x i) : M.face x i ≤ 1 :=
  pow_le_one₀ (cap_nonneg _ _) (cap_le (M.room_le ..) le_rfl)

lemma ξ_sq_face (x i a) :
    M.ξ (Function.update x i a)^2 ≤ M.face x i := by
  rw [M.ξ_update]
  exact pow_le_pow_left₀ (cap_nonneg _ _) (cap_anti _ (M.upper_pos _).le) _

lemma ξ_sq_lower (x i a) :
    M.face x i ≤ M.ξ (Function.update x i a)^2 + 2 * M.upper a := by
  rw [face, M.ξ_update]
  have h := (M.upper_pos a).le
  set c := M.room x i
  set t := M.upper a
  have hc : c ≤ 1 := M.room_le ..
  have d : cap c 0 - cap c t ≤ t := by linarith [cap_add c h]
  have s : cap c 0 + cap c t ≤ 2 := by linarith [cap_le hc h,cap_le hc (le_refl 0)]
  linarith [mul_le_mul d s (add_nonneg (cap_nonneg _ _) (cap_nonneg _ _)) h]

lemma e_face_all (i) :
    (𝔼 x, M.face x i) - 2*M.μ ∈ Set.Icc (0:ℝ) M.step := by
  rw [μ, ← e_update M.ξ i]
  simp only [M.ξ_update]
  rw [mul_expect, ← expect_sub_distrib]
  exact e_icc (fun x ↦ M.e_face (M.room_le x i))

lemma old_update (i x a) (h : M.Old (Set.Iio i) x) :
    M.Old (Set.Iio i) (Function.update x i a) := by
  intro l hl
  rw [Function.update_of_ne (Set.mem_Iio.mp hl).ne]
  exact h l hl

def slice (x : M.Ages) (i) (y) :=
  (𝔼 a, ind (M.Old (Set.Iio i) (Function.update x i a) ∧ a ∈ M.young y) *
    M.ξ (Function.update x i a)^2) / y

def floor (x : M.Ages) (i) :=
  max (M.face x i - 2*r.ε - ind (¬ M.Old (Set.Iio i) x)) 0

lemma floor_nonneg (x i) : 0 ≤ M.floor x i := le_max_right ..

lemma slice_bounds (x i) {y} (hy : M.Point y) (he : y ≤ r.ε) (yp : 0 < y) :
    M.slice x i y ∈ Set.Icc (M.floor x i) (M.face x i) := by
  rw [Set.mem_Icc,slice,floor, max_le_iff]
  refine ⟨⟨(le_div_iff₀' yp).mpr ?_,div_nonneg (expect_nonneg
    (fun _ _ ↦ mul_nonneg (ind_nonneg _) (sq_nonneg _))) yp.le⟩, (div_le_iff₀' yp).mpr ?_⟩
  · rw [← M.e_young hy, expect_mul,M.e_young hy]
    apply expect_le_expect; intro a _
    by_cases ha : a ∈ M.young y
    · rw [ind_yes ha, one_mul]
      by_cases h : M.Old (Set.Iio i) x
      · rw [ind_no (not_not.mpr h),ind_yes ⟨M.old_update i x a h,ha⟩]
        linarith [M.ξ_sq_lower x i a,M.mem_young.mp ha]
      · rw [ind_yes h]
        exact le_trans (by linarith [M.face_le x i,r.ε_pos])
          (mul_nonneg (ind_nonneg _) (sq_nonneg _))
    · rw [ind_no ha,zero_mul]
      exact mul_nonneg (ind_nonneg _) (sq_nonneg _)

  · conv_rhs => lhs; rw [← M.e_young hy]
    rw [expect_mul]
    exact expect_le_expect fun a _ ↦
      mul_le_mul (ind_mono And.right) (M.ξ_sq_face ..) (sq_nonneg _) (ind_nonneg _)


lemma glow_slice : M.glow / r.ε = 𝔼 x, M.slice x ⊥ r.ε := by
  rw [M.glow_eq, energy, ← e_update _ ⊥]
  simp only [Function.update_self, slice, div_eq_mul_inv, expect_mul]

lemma floor_mean (i) :
    2*M.μ - (r.D+2)*r.ε ≤ 𝔼 x, M.floor x i := by
  refine le_trans ?_ (expect_le_expect (fun x _ ↦
    show M.face x i - 2*r.ε - ind (¬ M.Old (Set.Iio i) x) ≤ M.floor x i from le_max_left ..))
  simp only [expect_sub_distrib,Fintype.expect_const]
  linarith [(M.e_face_all i).1,M.young_loss (Set.Iio i)]

variable [M.Sharp]

lemma energy_rate (i) {a : ℝ}
    (ha : (1-3*r.ε) * (𝔼 x, M.floor x i) ≤ a)
    (hb : a ≤ 𝔼 x, M.face x i) :
    ((r.D+1).factorial:ℝ) * a ∈ Set.Icc (2-r.slack/100) (2+r.slack/100) := by
  have lo := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (M.floor_mean i) (by linarith [r.ε_le])).trans ha)
    (Nat.cast_nonneg (α:=ℝ) (r.D+1).factorial)
  have hi := mul_le_mul_of_nonneg_left
    (show a ≤ 2*M.μ+r.ε by linarith [(M.e_face_all i).2,M.step_le])
    (Nat.cast_nonneg (α:=ℝ) (r.D+1).factorial)
  have e : FACT r * r.ε ≤ r.slack / 10000 := by
    rw [slack_eq]
    have := mul_le_mul_of_nonneg_right (show FACT r ≤ FACT r ^ 2 by nlinarith [one_fact r]) r.ε_pos.le
    linarith
  constructor
  · rw [FACT_eq] at e
    have q : 0 ≤ ((r.D+1).factorial:ℝ) * (r.D+2) * r.ε^2 := by positivity
    have := mul_le_mul_of_nonneg_left M.μ_scaled.2 r.ε_pos.le
    linarith [M.μ_scaled.1,big_slack r,r.ε_pos]
  · linarith [M.μ_scaled.2,mul_le_mul_of_nonneg_right (fac_le r) r.ε_pos.le,r.slack_pos]

private lemma ratios {e t a b c : ℝ}
    (ep : 0 ≤ e) (et : 10000*e ≤ t) (ht : t ≤ 1)
    (ha : a ∈ Set.Icc (1-e) 1) (hb : b ∈ Set.Icc (2-t/100) (2+t/100))
    (hc : c ∈ Set.Icc (2*(1-e)) 2) :
    a*b/c ∈ Set.Icc (1-t/4) (1+t/4) := by
  rw [Set.mem_Icc] at *
  have cp : 0 < c := by linarith
  rw [le_div_iff₀ cp,div_le_iff₀ cp]
  constructor
  · have : a * b ≥ (1-e)*(2-t/100) := mul_le_mul ha.1 hb.1 (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left hc.2 (show 0 ≤ 1-t/4 by linarith)
    nlinarith
  · have : a*b ≤ 1*(2+t/100) := mul_le_mul ha.2 hb.2 (by linarith) zero_le_one
    have := mul_le_mul_of_nonneg_left hc.1 (show 0 ≤ 1+t/4 by linarith)
    nlinarith

omit [M.Sharp] in
lemma k_le_N (M : Mesh r) : (r.k : ℝ) ≤ r.N :=
  M.ok.k_L.trans ((le_self_pow₀ M.ok.one_le_L (by decide : 100 ≠ 0)).trans M.ok.L_N)

omit [M.Sharp] in
lemma N_large (M : Mesh r) : (3:ℝ) ≤ r.N :=
  le_trans (by exact_mod_cast r.three) M.k_le_N

lemma gain_ge (s : Stage r) : (r.N:ℝ)^2 ≤ M.gain s := by
  have hs x := M.slice_bounds x ⊥ M.ε_point le_rfl r.ε_pos
  have lo := mul_le_of_le_one_left
    (expect_nonneg (s:=univ) (fun x _ ↦ M.floor_nonneg x ⊥))
    (show 1 - 3*r.ε ≤ 1 by linarith [r.ε_pos])
  have ex := (M.energy_rate ⊥ (lo.trans (expect_le_expect (fun x _ ↦ (hs x).1)))
    (expect_le_expect (fun x _ ↦ (hs x).2))).1
  rw [← M.glow_slice, ← mul_div_assoc] at ex
  have e := (le_div_iff₀ r.ε_pos).mp
    ((show (1:ℝ) ≤ 2-r.slack/100 by linarith [M.slack]).trans ex)
  have hf : (0:ℝ) < (r.D+1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [one_mul] at e
  have hg : 0 < M.glow := pos_of_mul_pos_right (r.ε_pos.trans_le e) hf.le
  calc
    _ ≤ s.Λ * r.ε := by
      rw [Round.ε,mul_one_div]
      apply (le_div_iff₀ (by exact_mod_cast r.k_pos)).mpr
      apply le_trans (mul_le_mul_of_nonneg_left M.k_le_N (sq_nonneg _))
      rw [← pow_succ]
      exact (pow_le_pow_right₀ M.ok.one_le_N (by decide : 2+1 ≤ 10)).trans (M.ok.Λ_ten s)
    _ ≤ _ := by
      rw [gain]
      apply le_trans (mul_le_mul_of_nonneg_left e (M.ok.Λ_pos s).le)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hg.le
      apply (le_div_iff₀ (M.σ_pos s)).mpr
      apply le_trans (mul_le_mul_of_nonneg_left (M.σ_le s)
        (mul_nonneg (M.ok.Λ_pos s).le hf.le))
      apply le_of_eq
      rw [Stage.T,Stage.m]
      field_simp [(M.ok.V_pos s).ne']


variable (s : Stage r) (P : M.Scheme s) (i : WithBot ι)

omit [M.Sharp] in
lemma power_eq (c : Chair r) :
    M.power s P 0 i c =
      (if i = ⊥ then 1 else 1-r.ε) / (2 * s.v i) *
        𝔼 x, (P.pick i x c.1).p i c.2 *
          M.slice x i (probeDepth s i (P.pick i x c.1) c.2) := by
  rw [← M.e_power,e_prod,← e_update _ i,mul_expect]
  refine expect_congr rfl (fun x _ ↦ ?_)
  have up (a) : P.pick i (Function.update x i a) = P.pick i x :=
    P.predict i (fun l hl ↦ Function.update_of_ne hl.ne ..)
  simp only [M.probe_iff,Function.update_self,up,ind_and,mul_assoc,← expect_mul,← mul_expect,
    slice]
  generalize expect (univ : Finset M.Age) (_ : M.Age → ℝ) = B
  have := ((P.pick i x c.1).depth_pos M.ok i c.2)
  have := s.depth_pos i
  cases i with
  | bot =>
    stage_pos M.ok s
    rw [_root_.ite_eq_left rfl,_root_.ite_eq_left rfl,M.e_cols (M.mini_valid s (P.small ..).le),
      mini_len,p_bot,s.v_bot,probeDepth,← Stage.h]
    field_simp
  | coe i =>
    rw [_root_.ite_eq_right WithBot.coe_ne_bot,_root_.ite_eq_right WithBot.coe_ne_bot,M.e_cols (M.window_valid _),
      window_len,p_coe,s.v_coe,probeDepth]
    field_simp

def coeff (i : WithBot ι) :=
  (if i = ⊥ then 1 else 1-r.ε) / ((r.D+2)*M.ν)

lemma coeff_pos : 0 < M.coeff i := by
  have := M.ν_pos
  have := r.one_sub_pos
  unfold coeff
  split <;> positivity

def portionCost (c : Chair r) (x : M.Ages) :=
  (P.pick i x c.1).p i c.2 * M.slice x i (probeDepth s i (P.pick i x c.1) c.2)

omit [M.Sharp] in
lemma price (c : Chair r) :
    (M.game s P i).price c = s.K i * (M.coeff i * 𝔼 x, M.portionCost s P i c x) := by
  rw [M.price_eq s P i c 0,M.power_eq,M.ok.K_eq s i,coeff]
  unfold portionCost
  field_simp

omit [M.Sharp] in
lemma portionCost_bounds (c : Chair r) (x : M.Ages) :
    M.portionCost s P i c x ∈ Set.Icc
      ((P.pick i x c.1).p i c.2 * M.floor x i)
      ((P.pick i x c.1).p i c.2 * M.face x i) :=
  let h := P.small i x c.1
  let b := M.slice_bounds x i (M.probe_point s h.le c.2) (M.probe_small s h c.2)
    (M.probeDepth_pos ..)
  let hp := ((P.pick i x c.1).p_pos M.ok i c.2).le
  ⟨mul_le_mul_of_nonneg_left b.1 hp, mul_le_mul_of_nonneg_left b.2 hp⟩

lemma ratio {a : ℝ} (ha : (1-3*r.ε) * (𝔼 x, M.floor x i) ≤ a)
    (hb : a ≤ 𝔼 x, M.face x i) :
    M.coeff i * a ∈ Set.Icc (1-r.slack/4) (1+r.slack/4) := by
  have h : (if i = ⊥ then 1 else 1-r.ε) ∈ Set.Icc (1-r.ε) 1 := by
    split <;> constructor <;> linarith [r.ε_pos]
  apply Set.mem_of_eq_of_mem _
    (ratios r.ε_pos.le (big_slack r) M.slack h (M.energy_rate i ha hb) M.ν_scaled)
  rw [coeff,FACT_eq]
  have hf : (0:ℝ) < (r.D+1).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

lemma price_lower (c : Chair r) : s.T ≤ (M.game s P i).price c := by
  rw [M.price]
  have h (x) := M.slice_bounds x i M.ε_point le_rfl r.ε_pos
  have hr := (M.ratio i (mul_le_of_le_one_left
    (expect_nonneg fun x _ ↦ M.floor_nonneg x i)
    (show 1 - 3*r.ε ≤ 1 by linarith [r.ε_pos]))
    (expect_le_expect fun x _ ↦ (h x).1.trans (h x).2)).1
  have := M.ok.N_pos
  have := M.coeff_pos i
  have := M.ok.K_pos s i
  calc
    _ ≤ s.T^2 * (1 / (r.N:ℝ)^16 * (1/2)) := by
      have ht := M.ok.T_pos s
      field_simp
      calc
        _ ≤ (r.N:ℝ)^17 := by rw [pow_succ _ 16]; gcongr; linarith [M.N_large]
        _ ≤ _ := by
          rw [M.ok.T_eq s]
          exact pow_le_pow_right₀ M.ok.one_le_N (by have := M.ok.D_lo; omega)
    _ ≤ s.K i * (1 / (r.N:ℝ)^16 * (M.coeff i * 𝔼 x, M.floor x i)) := by
      gcongr 2
      · exact M.ok.K_ge_sq s i
      · linarith [M.slack]
    _ ≤ _ := by
      rw [mul_left_comm (1 / _), mul_expect]
      gcongr 2
      exact expect_le_expect fun x _ ↦ (mul_le_mul_of_nonneg_right
        ((P.pick i x c.1).p_lo M.ok i c.2) (M.floor_nonneg x i)).trans
        (M.portionCost_bounds s P i c x).1

omit [M.Sharp] in
lemma sum_portion (j : r.Bin) (x : M.Ages) :
    (∑ t, M.portionCost s P i ⟨j,t⟩ x) ∈ Set.Icc
      (r.ε * ((1-3*r.ε) * M.floor x i)) (r.ε * M.face x i) := by
  have h := (P.pick i x j).p_budget M.ok i
  constructor
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h.1 (M.floor_nonneg ..)).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun t _ ↦ (M.portionCost_bounds s P i ⟨j,t⟩ x).1
  · refine le_trans (sum_le_sum fun t _ ↦ (M.portionCost_bounds s P i ⟨j,t⟩ x).2) ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (h.2.trans (mul_le_of_le_one_right r.ε_pos.le r.one_sub_le)) (sq_nonneg _)

lemma price_rate (j : r.Bin) :
    (∑ t, (M.game s P i).price ⟨j,t⟩) / (s.K i * r.ε) ∈
      Set.Icc (1-r.slack/4) (1+r.slack/4) := by
  simp only [M.price,← mul_sum,← expect_sum_comm]
  rw [mul_div_mul_left _ _ (M.ok.K_pos s i).ne',mul_div_assoc]
  apply M.ratio i
  · rw [le_div_iff₀' r.ε_pos,mul_expect, mul_expect]
    exact expect_le_expect fun x _ ↦ (M.sum_portion s P i j x).1
  · rw [div_le_iff₀' r.ε_pos,mul_expect]
    exact expect_le_expect fun x _ ↦ (M.sum_portion s P i j x).2

end Mesh
end BSD.H.Restrict.Geo

/-!
# The geometry games fit the budget
-/

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

/-!
The block mass (sum of probe areas) is just under ε. Each
position can host its candidates according to price. The game
uses distinct labels, including a spare at each position. We
also provide a uniform way to assign labels to a schedule of
probe blocks, independent of stage.

We prove here that our books of positions and prices are `Ready`,
and package the quantitative estimates above.
-/

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r) (s : Stage r)

include M in
lemma budget (i) (A : r.Bin → Entry r) :
    (∑ j, ∑ t : Fin (seats r), (A j).p i t.val) + areaAll s i ≤ 1 := by
  have h := sum_le_sum (s:=univ) (fun j _ ↦ ((A j).p_budget M.ok i).2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,mul_comm _ r.ε,r.ε_mul] at h
  nlinarith [M.areaAll_upper s i,M.ok.v_le s i,r.ε_pos,r.ε_le]

variable (P : M.Scheme s)

lemma seats_pos (i j) : 0 < (M.game s P i).seats j := pow_pos (by exact_mod_cast M.ok.N_pos) _

lemma total_seats (i) : Fintype.card (M.game s P i).Seat ≤ r.N^8 := by
  simp only [Game.Seat,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin]
  change (∑ _j : r.Bin, r.N^6) ≤ _
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hk : r.k ≤ r.N := by exact_mod_cast M.k_le_N
  refine le_trans (Nat.mul_le_mul_right _ hk) ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (r.k_pos.trans_le hk) (by decide)

lemma seat_sum {k : ℕ} {g : Game k} {A : Type} [AddCommMonoid A] (f : g.Seat → A) :
    (∑ p, f p) = ∑ j, ∑ t, f ⟨j,t⟩ := by
  trans ∑ p : (Σ j, Fin (g.seats j)), f (toLex p)
  · exact (Fintype.sum_equiv toLex _ _ (fun _ ↦ rfl)).symm
  · exact Fintype.sum_sigma _

variable [M.Sharp]

lemma price_upper (i j) : (M.game s P i).price j ≤ s.T^2 := by
  rw [M.price_eq s P i j 0]
  exact (div_le_iff₀ M.ν_pos).mpr (mul_le_mul_of_nonneg_left (M.power_le ..) (sq_nonneg _))

lemma price_one (i j) : 1 ≤ (M.game s P i).price j :=
  (M.ok.T_one s).trans (M.price_lower ..)

lemma price_pos (i j) : 0 < (M.game s P i).price j :=
  zero_lt_one.trans_le (M.price_one ..)

lemma count_pos (i j) : 0 < (M.game s P i).count j := by
  have hk : (3:ℝ) ≤ r.k := by exact_mod_cast r.three
  exact Nat.floor_pos.mpr (one_le_mul_of_one_le_of_one_le (by linarith) (M.price_one ..))

lemma count_ratio (i j) :
    r.ε * (M.game s P i).count j / (M.game s P i).price j ∈ Set.Icc (1-2*r.ε) 1 := by
  have hk : (3:ℝ) ≤ r.k := by exact_mod_cast r.three
  rw [Set.mem_Icc, le_div_iff₀ (M.price_pos ..),div_le_iff₀ (M.price_pos ..),Game.count]
  have p := M.price_one s P i j
  set a := (M.game s P i).price j
  have one := congrArg (· * a) r.ε_mul
  constructor
  · have h := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (((r.k:ℝ)-1)*a)).le r.ε_pos.le
    linarith [mul_le_mul_of_nonneg_left p r.ε_pos.le]
  · have h := mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg (show 0 ≤ (r.k:ℝ)-1 by linarith)
        (show 0 ≤ a by linarith))) r.ε_pos.le
    linarith [mul_nonneg r.ε_pos.le (show 0 ≤ a by linarith)]


lemma block_rate (i j) :
    |(∑ t, ((M.game s P i).count ⟨j,t⟩ : ℝ)) - s.K i| ≤ r.slack * s.K i := by
  have hp := M.price_rate s P i j
  have pos := mul_pos (M.ok.K_pos s i) r.ε_pos
  rw [Set.mem_Icc, le_div_iff₀ pos,div_le_iff₀ pos] at hp
  have hc t := M.count_ratio s P i ⟨j,t⟩
  simp only [Set.mem_Icc, le_div_iff₀ (M.price_pos ..),div_le_iff₀ (M.price_pos ..),one_mul] at hc
  have lo := sum_le_sum (s:=univ) (fun t _ ↦ (hc t).1)
  have hi := sum_le_sum (s:=univ) (fun t _ ↦ (hc t).2)
  rw [← mul_sum,← mul_sum] at lo
  rw [← mul_sum] at hi
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ r.ε_pos
    have w : 1-r.slack ≤ (1-2*r.ε)*(1-r.slack/4) := by
      nlinarith [r.slack_pos,r.ε_pos,big_slack r]
    have h := mul_le_mul_of_nonneg_left hp.1 (show 0 ≤ 1-2*r.ε by linarith [r.ε_le])
    linarith [mul_le_mul_of_nonneg_right w pos.le]
  · apply le_of_mul_le_mul_left _ r.ε_pos
    linarith [mul_nonneg r.slack_pos.le pos.le, hp.2]

lemma ready (i) : Ready s.race i (M.game s P i) r.slack where
  seats_pos := M.seats_pos s P i
  count_pos := M.count_pos s P i
  price_lower := M.price_lower s P i
  price_upper := M.price_upper s P i
  total_seats := M.total_seats s P i
  block_rate := M.block_rate s P i

end Mesh

/-- One ticket per candidate plus a spare ticket per seat. -/
abbrev Game.Ticket {k : ℕ} (g : Game k) :=
  Σ p : g.Seat, Option (g.Bid p)

namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M : Mesh r) (s : Stage r) (P : M.Scheme s)

lemma ticket_room [M.Sharp] (i) :
    Fintype.card (M.game s P i).Ticket ≤ Fintype.card (Label r i) := by
  unfold Game.Ticket Label
  rw [Fintype.card_sigma,seat_sum,Fintype.card_fin]
  simp only [Fintype.card_option,Game.Bid,Fintype.card_fin]
  rw [← Nat.cast_le (α:=ℝ)]
  push_cast
  calc
    _ ≤ ∑ _j : Fin r.k, 4*s.K i := by
      apply sum_le_sum; intro j _
      have q := (abs_le.mp (M.block_rate s P i j)).2
      have := mul_le_of_le_one_left (M.ok.K_pos s i).le M.slack
      calc
        _ ≤ ∑ t, (2 * ((M.game s P i).count ⟨j,t⟩ : ℝ)) := by
          apply sum_le_sum; intro t _
          have : (1:ℝ) ≤ (M.game s P i).count ⟨j,t⟩ := by
            exact_mod_cast M.count_pos s P i ⟨j,t⟩
          linarith
        _ ≤ _ := by rw [← mul_sum]; linarith
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_comm _ 4]
      exact M.ok.K_room ..

/-- Uniform injection (up to game). -/
def ticket [M.Sharp] (i) : (M.game s P i).Ticket ↪ Label r i :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (M.ticket_room s P i))

include M in
lemma stock_room (i) : Fintype.card (Option (Chair r)) ≤ Fintype.card (Label r i) := by
  simp only [Chair,Fintype.card_option,Fintype.card_lex,Fintype.card_sigma,
    sum_const,card_univ,smul_eq_mul,Round.Bin,Label,Fintype.card_fin]
  have hn : r.k ≤ r.N := by exact_mod_cast M.k_le_N
  calc
    _ ≤ r.N ^ 7 + 1 := by
      rw [pow_succ' _ 6]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _
    _ ≤ r.N ^ 8 := by
      exact Nat.pow_lt_pow_right (by have := r.three;omega) (by decide)
    _ ≤ r.A i := Nat.pow_le_pow_right (r.k_pos.trans_le hn) (by have := M.ok.D_lo; omega)

/-- Uniform injection independent of stage. -/
def stock (i) : Option (Chair r) ↪ Label r i :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (M.stock_room i))

end Mesh
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer

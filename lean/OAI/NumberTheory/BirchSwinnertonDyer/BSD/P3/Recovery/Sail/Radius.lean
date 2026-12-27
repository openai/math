module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Cheap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardImpl.ArchImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below

/-!
# Guard estimates for the remote recurrence
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail

open Stars P2 P4 MeasureTheory Set Real Rx

variable {F : Level} {γ : F.G} {p q : Window} {v : Place ℚ}

lemma ink_le (x : TimeAxis) : ink γ p x ≤ p x.t := by
  rw [ink_apply]
  unfold Spoke.single; split
  · exact le_rfl
  · exact p.nonneg _

lemma active {x : F.Time} (h : 0 < (ink γ p).down F x) : 0 < p x.t :=
  h.trans_le (ink_le _)

open Guard GuardImpl

lemma ray {d z : ℝ} (hd : 0 < d) (h : ∀ t, 0 < p t → d ≤ |exp (-t) - z|) (g : F.G) :
    RayBound g (ofSeam (ink γ p)) z (p.mass/d) := by
  rw [Window.mass, ← integral_div]
  apply rayBound_of_real (p.integrable.div_const _) (fun t => div_nonneg (p.nonneg _) hd.le)
  intro t ht
  refine (ink_le _).trans ?_
  apply (div_mul_cancel₀ (p t) hd.ne').symm.trans_le
  exact mul_le_mul_of_nonneg_left (h t (active ht)) (div_nonneg (p.nonneg _) hd.le)

@[expose] public def stride : Place ℚ → ℝ
| .finite w => log w.p.val
| .infinite _ => 1

lemma stride_below (w : FPlace F) :
    stride ((Place.finite w).below ℚ) = period w := by
  simp [stride,Place.below,period]

public lemma stride_lower (v : Place ℚ) : 1/2 ≤ stride v := by
  cases v with
  | finite w =>
    refine (show 1/2 ≤ log 2 by linarith [one_sub_inv_le_log_of_pos zero_lt_two]).trans (log_le_log (by norm_num) ?_)
    exact_mod_cast w.p.property.two_le
  | infinite => norm_num [stride]

public lemma cheap_radius {z d ε : ℝ} (hd : 0 < d) (hz : 0 ≤ z)
    (l : ∀ t, 0 < p t → z + d ≤ exp (-t))
    (r : ∀ t, 0 < q t → exp (-t) ≤ z - d)
    (avoid : ∀ s t, 0 < p s → 0 < q t → ∀ k : ℤ, t-s ≠ k * stride v)
    (small : p.mass + q.mass ≤ ε * d) :
    Cheap v ε γ p q := by
  have fee : p.mass/d + q.mass/d ≤ ε := by rwa [← add_div,div_le_iff₀ hd]
  refine cheap_of_cost ((add_nonneg (div_nonneg p.mass_nonneg hd.le) (div_nonneg q.mass_nonneg hd.le)).trans fee)
    (ink_apart ?_) ?_
  · intro t
    rcases (p.nonneg t).eq_or_lt with h|h; exact Or.inl h.symm
    rcases (q.nonneg t).eq_or_lt with k|k; exact Or.inr k.symm
    linarith [l t h, r t k]
  rintro (w|w) e
  · rw [GuardImpl.cost_fin_zero]
    · exact zero_le
    intro x y hx hy same
    obtain ⟨k,hk,-⟩ := (sameOrbit_iff _).mp same
    rw [← stride_below,e] at hk
    exact avoid _ _ (active hx) (active hy) k hk
  have rays (g : F.G) (u) (hu : |u| = z) :
      RayBound g (ofSeam (ink γ p) + ofSeam (ink γ q)) u ε := by
    refine RayBound.mono (.add ((ofSeam_nonneg _).mpr ink_nonneg) ((ofSeam_nonneg _).mpr ink_nonneg)
      (ray hd ?_ _) (ray hd ?_ _)) fee
    · intro t h; exact le_trans (by linarith [l t h, le_abs_self u]) (le_abs_self _)
    · intro t h
      apply le_trans _ (abs_sub_abs_le_abs_sub u (exp (-t)) |>.trans_eq (abs_sub_comm ..))
      rw [abs_of_pos (exp_pos _),hu]; linarith [r t h]
  apply cost_arch_seams_le
  intro x y _ hx hy
  apply archTest_le _ _ (z:=z)
  · apply mem_uIoo_of_gt
    · apply lt_of_le_of_lt (le_abs_self _)
      rw [abs_coord_some]; linarith [r _ (active hy)]
    · rw [coord,_root_.ite_eq_left rfl]; linarith [l _ (active hx)]
  exact eval_seam (rays _ _ (abs_of_nonneg hz))
    (rays _ _ (by rw [abs_neg,abs_of_nonneg hz])) (by linarith)

/-- Pass across 1-tenth timespan, thickness bounded by H.
All constants in terms of the base place. -/
public lemma pass_span {x H s : ℝ} (hH : 0 ≤ H) (hs : 0 ≤ s)
    (span : ∀ t, 0 < p t → t ∈ Icc x (x+0.1)) (high : ∀ t, p t ≤ H) :
    Pass v γ p s (exp (x+0.1) * (2*s + H * stride v)) := by
  classical
  have st := stride_lower v
  have st0 : 0 ≤ stride v := by linarith
  let b := x + 0.1
  have sp (t : TimeAxis) (h : 0 < ink γ p t) := span _ (h.trans_le (ink_le _))
  have rad (t : TimeAxis) (h : 0 < ink γ p t) : t.R ≤ exp b :=
    exp_le_exp.mpr (sp t h).2
  have thick (t : TimeAxis) : t.R * ink γ p t ≤ exp b * H := by
    rcases (show 0 ≤ ink γ p t from ink_nonneg t).eq_or_lt with e|e
    · rw [← e,mul_zero]; positivity
    exact mul_le_mul (rad _ e) ((ink_le _).trans (high _)) e.le (exp_pos _).le
  apply pass_of_cost _ _ _ (by positivity)
  intro w e
  have pin (g : F.G) : (s • Pole.atBase v).down F (g • w) ≤ s := by
    rw [Pole.down_smul,Pole.down_atBase,Place.below_smul,_root_.ite_eq_left e,mul_one]
  cases w with
  | finite w =>
    refine (GuardImpl.cost_fin_count_pin (m:=1) (exp_pos _).le hs (by positivity) pin rad thick ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · intro t u ht hu
      rw [← stride_below,e,Nat.cast_one,one_mul]
      linarith [(sp t ht).1,(sp u hu).2]
    rw [← stride_below,e,Nat.cast_one,mul_one,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  | infinite w =>
    refine (GuardImpl.cost_arch_span_pin (a:=x) (b:=b) (T:=b+log 2)
      (by dsimp [b]; linarith) ((lt_add_iff_pos_right _).mpr (log_pos (by norm_num)))
      ink_nonneg (by positivity) sp thick pin).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show b-x = 0.1 by dsimp [b]; ring, show b - (b+log 2) = -log 2 by ring,
      exp_neg,exp_add b,exp_log zero_lt_two]
    calc
      _ = exp b * (2*s + H*0.2) := by ring
      _ ≤ exp b * (2*s + H*stride v) := by gcongr; linarith

public lemma mass_span {a b H : ℝ} (h : a ≤ b) (span : ∀ t, 0 < p t → t ∈ Icc a b)
    (high : ∀ t ∈ Icc a b, p t ≤ H) : p.mass ≤ (b-a)*H := by
  let f := (Icc a b).indicator (fun _ => H)
  have e : (b-a)*H = ∫ t, f t := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, volume_real_Icc,
      max_eq_left (sub_nonneg.mpr h), smul_eq_mul]
  rw [e]
  refine integral_mono p.integrable ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by simp))) ?_
  intro t
  by_cases m : t ∈ Icc a b
  · simpa only [f,indicator_of_mem m] using high t m
  simpa only [f,indicator_of_notMem m] using le_of_not_gt (fun u => m (span t u))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail

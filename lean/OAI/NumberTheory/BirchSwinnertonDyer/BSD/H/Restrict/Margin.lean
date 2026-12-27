module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Survey

/-!
# Numerical margins

Conservative estimates used to simplify error accounting in the
search, walk, and pairwise comparison arguments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real

variable {ι : Type} {r : Round ι}

namespace Round

lemma hundred_eps (r : Round ι) : 100 * r.ε ≤ r.slack := by
  have h : (1:ℝ) ≤ (Nat.card ι + 3).factorial := by exact_mod_cast Nat.factorial_pos _
  refine mul_le_mul_of_nonneg_right ?_ r.ε_pos.le
  unfold geoConstant
  nlinarith

lemma eps_slack (r : Round ι) : r.ε ≤ r.slack :=
  (le_mul_of_one_le_left r.ε_pos.le (by norm_num)).trans r.hundred_eps

lemma eps_small (hs : r.slack ≤ 1/2) : r.ε ≤ 1/100 := by linarith only [r.hundred_eps, hs]

variable [Fintype ι]

namespace Ok
variable (hr : r.Ok) (s : Stage r)
include hr

lemma predict_margin : (r.N:ℝ)+1 ≤ r.ε * s.Λ := by
  apply le_trans (b := 2*(r.N:ℝ))
  · linarith only [hr.big_N]
  stage_pos hr s
  powerlog
  linarith only [hr.steps,hr.climb_Λ s]

lemma pool_margin :
    4 * s.T * exp (-(r.N:ℝ)) * (r.M * (2 * (r.k:ℝ))^r.D) ≤ r.ε := by
  stage_pos hr s
  have hk : (0:ℝ) < r.k := by exact_mod_cast r.k_pos
  have hM : (0:ℝ) < r.M := by exact_mod_cast r.M_pos
  have hd : r.D * (log 2 + log (r.k:ℝ)) ≤ r.L^2 := by
    rw [sq,mul_comm]
    apply mul_le_mul _ _ (by positivity) hr.L_pos.le
    · linarith only [hr.steps, log_le_log hk hr.k_L]
    · linarith only [hr.D_up]
  powerlog
  linarith only [hr.steps,hr.cliff,hr.M_log,hr.T_log s,hd,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

lemma seat_margin : (r.N:ℝ)^8 * exp (-(r.N:ℝ)) ≤ r.ε := by
  round_pos hr
  powerlog
  linarith only [hr.steps,hr.cliff]

lemma dyadic : ∃ k : ℕ, s.T^10 ≤ ((2^k : ℕ):ℝ) ∧ ((2^k : ℕ):ℝ) ≤ 2 * s.T^10 := by
  obtain ⟨k,h₀,h₁⟩ := exists_nat_pow_near (one_le_pow₀ (hr.T_one s) (n := 10))
    (show (1:ℝ) < 2 by norm_num)
  refine ⟨k+1, ?_⟩
  push_cast
  exact ⟨h₁.le,by rw [pow_succ']; gcongr⟩

end Ok

def border (r : Round ι) : ℕ := ⌊r.M / √(r.N:ℝ)⌋₊

/-- Cell clear of the bin edges, so available for pilot decoding. -/
def Safe (r : Round ι) (c : r.Cell) : Prop :=
  r.border ≤ c.val ∧ r.border ≤ c.rev.val

instance (r : Round ι) (c : r.Cell) : Decidable (r.Safe c) := by unfold Safe; infer_instance

namespace Ok

variable (hr : r.Ok)
include hr

private lemma ledge {c : r.Cell} (hc : r.border ≤ c.val) :
    2/(r.N:ℝ) ≤ (c + 1/2)*r.spacing := by
  have cp : 0 ≤ (c:ℝ) := by positivity
  have hu : r.M / √(r.N:ℝ) ≤ c + 1 := calc
    _ ≤ (r.border:ℝ) + 1 := (Nat.lt_floor_add_one _).le
    _ ≤ _ := by gcongr
  have h : r.ε/2 ≤ r.pitch := by rw [r.pitch_eq]; nlinarith only [r.ε_pos,r.ε_le]
  calc
    _ ≤ (r.M / √(r.N:ℝ)/2) * ((r.ε/2)/r.M) := by
      round_pos hr
      have : (0:ℝ) < r.M := by exact_mod_cast r.M_pos
      powerlog
      linarith only [hr.steps]
    _ ≤ _ := mul_le_mul (by linarith only [cp,hu])
      (div_le_div_of_nonneg_right h (by positivity))
      (by have := r.ε_pos; positivity) (by positivity)

private lemma central {c : r.Cell} (hc : r.Safe c) (b : r.Bin) :
    |r.center b c - r.mid b| ≤ r.pitch/2 - 2 / r.N := by
  have eq : c.rev.val + c.val + 1 = r.M := by rw [Fin.val_rev]; omega
  have e : (c.rev + 1/2)*r.spacing + (c+1/2)*r.spacing = r.pitch := by
    rw [← add_mul]
    have : (c.rev:ℝ)+(1/2)+(c+1/2) = r.M := by
      rw [show (c.rev:ℝ)+(1/2)+(c+1/2) = c.rev+c+(1:ℝ) by ring]
      exact_mod_cast eq
    rw [this,mul_comm,r.spacing_mul]
  rw [center,abs_le]
  constructor
  · linarith only [hr.ledge hc.1]
  · linarith only [e,hr.ledge hc.2]

lemma pilot_sep {g : ℝ} (hg : (r.N:ℝ)^2 ≤ g) {b b' : r.Bin} (h : b < b')
    {c c'} (hc : r.Safe c) (hc' : r.Safe c') :
    2*r.N < g * r.center b' c' - g * r.center b c := by
  have hn := hr.N_pos
  have e : 2*(2/(r.N:ℝ)) ≤ r.center b' c' - r.center b c := by
    linarith only [abs_le.mp (hr.central hc b), abs_le.mp (hr.central hc' b'), r.mid_sep h]
  rw [← mul_sub]
  refine lt_of_lt_of_le ?_ (mul_le_mul hg e (by positivity) ((sq_nonneg _).trans hg))
  field_simp; norm_num

end Ok

omit [Fintype ι] in
lemma border_count (r : Round ι) :
    ((Finset.univ.filter fun c => ¬r.Safe c).card : ℝ) ≤ 2*(r.M/√(r.N:ℝ)) := by
  let A := Finset.univ.filter fun c : r.Cell => c.val < r.border
  have card : A.card ≤ r.border := calc
    _ ≤ (Finset.range r.border).card := Finset.card_le_card_of_injOn Fin.val
      (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
      (fun _ _ _ _ => Fin.ext)
    _ = _ := Finset.card_range _
  have sub : (Finset.univ.filter fun c => ¬r.Safe c) ⊆ A ∪ A.image Fin.rev := by
    intro c hc
    have := (Finset.mem_filter.mp hc).2
    by_cases h : r.border ≤ c.val
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge fun g => this ⟨h,g⟩⟩, Fin.rev_rev c⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
  rw [two_mul]
  have hb : (r.border:ℝ) ≤ r.M/√(r.N:ℝ) := Nat.floor_le (by positivity)
  refine le_trans ?_ (add_le_add hb hb)
  exact_mod_cast (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (add_le_add card (Finset.card_image_le.trans card)))

def discount (r : Round ι) : ℝ := exp (-(2/r.N))

lemma Ok.discount_le (hr : r.Ok) : r.discount ≤ 1 := by
  round_pos hr
  unfold discount
  rw [exp_le_one_iff, neg_nonpos]
  positivity

lemma Ok.discount_floor (hr : r.Ok) : 1 - r.slack + 2*r.ε ≤ r.discount := by
  have n : 2/(r.N:ℝ) ≤ r.ε := by round_pos hr; powerlog; linarith only [hr.steps]
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [n,r.hundred_eps,r.ε_pos]

namespace Ok

variable (hr : r.Ok) (s : Stage r)
include hr

lemma border_loss :
    ((Finset.univ.filter fun c => ¬r.Safe c).card : ℝ) * s.q ≤ r.ε*s.purse := by
  refine (mul_le_mul_of_nonneg_right r.border_count (hr.q_pos s).le).trans ?_
  have h := hr.M_le_prize s
  rw [Stage.prize] at h
  round_pos hr
  have hm : (0:ℝ) < r.M := by exact_mod_cast r.M_pos
  have hk : (0:ℝ) < r.k := by exact_mod_cast r.k_pos
  have := hr.q_pos s
  have := hr.purse_pos s
  powerlog h ⊢
  linarith only [hr.steps,h,log_le_log hk hr.k_L]

lemma trim_loss :
    r.M * (s.q * exp (-(2*r.N)) + s.q * exp (-(r.N:ℝ))) ≤ r.ε*s.purse := by
  calc
    _ ≤ r.M * (s.q * exp (-(r.N:ℝ)) + s.q * exp (-(r.N:ℝ))) := by
      have := hr.q_pos s
      gcongr
      linarith only [hr.N_pos]
    _ ≤ _ := by
      rw [← two_mul]
      round_pos hr
      have hm : (0:ℝ) < r.M := by exact_mod_cast r.M_pos
      have := hr.q_pos s
      have := hr.purse_pos s
      have q := hr.q_le_purse s
      powerlog q ⊢
      linarith only [hr.steps,hr.cliff,hr.M_log,q]

end Ok
end Round

namespace Stage

variable [Fintype ι] (s : Stage r)

/-- Net ticket price with smoothing and pilot losses removed. -/
def net (c : r.Cell) : ℝ :=
  if r.Safe c then
    max 0 (r.discount * (s.ticket c - s.q * exp (-(2*r.N))) - s.q * exp (-(r.N:ℝ)))
  else 0

lemma net_nonneg (c) : 0 ≤ s.net c := by unfold net; split; exact le_max_left ..; rfl

lemma sum_net (hr : r.Ok) :
    (1 - r.slack) * s.purse ≤ ∑ c, s.net c := by
  have hq := hr.q_pos s
  have low (c) : r.discount * s.ticket c -
      (s.q * exp (-(2*r.N)) + s.q * exp (-(r.N:ℝ))) -
      (if ¬r.Safe c then s.q else 0) ≤ s.net c := by
    by_cases h : r.Safe c
    · rw [_root_.ite_eq_right (not_not_intro h),sub_zero,net,_root_.ite_eq_left h]
      refine le_trans ?_ (le_max_right _ _)
      have a := mul_le_of_le_one_left
        (show 0 ≤ s.q * exp (-(2*r.N)) by positivity) hr.discount_le
      linarith only [a]
    · rw [_root_.ite_eq_left h]
      refine le_trans ?_ (s.net_nonneg _)
      rw [sub_nonpos]
      refine (sub_le_self _ (by positivity)).trans ?_
      exact (mul_le_mul_of_nonneg_left (hr.ticket_le s c)
        (show 0 ≤ r.discount from (exp_pos _).le)).trans
          (mul_le_of_le_one_left hq.le hr.discount_le)
  refine le_trans ?_ (Finset.sum_le_sum fun c _ => low c)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← purse,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right hr.discount_floor (hr.purse_pos s).le
  linarith only [this,hr.border_loss s,hr.trim_loss s]

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

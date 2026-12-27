module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Excess


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory

namespace BSD.P2.Edges.Opp.Stage

open SharedCat

variable {O : H.Arith}
variable (S : Stage O)

class Tame (S : Stage O) : Prop where
  upper {p : Profile} (hp : p.Phase S.F) : ∃ C, S.Upper p C

/-- Energy E. -/
def E (p : Profile) : ℝ := sInf {C | S.Upper p C} + p.mu * p.nu

/-- Excess cost over bν. -/
def fee (b : ℝ) (p : Profile) : ℝ := cost (S.slot b p) - b * p.nu

class Affine (S : Stage O) : Prop where
  cost_slot {p : Profile} {b : ℝ} (hp : p.Phase S.F) (hb : p.mu < b) :
    cost (S.slot b p) = (b - p.mu) * p.nu + S.E p

export Affine (cost_slot)

variable {p q : Profile} {a b C : ℝ}

theorem E_le (h : S.Upper p C) : S.E p ≤ C + p.mu * p.nu := by
  rw [E]
  apply add_le_add_left
  exact h.least.2 h

variable [S.Tame]

theorem upper_E (hp : p.Phase S.F) : S.Upper p (S.E p - p.mu * p.nu) := by
  rw [E, add_sub_cancel_right]
  obtain ⟨_,h⟩ := Tame.upper (S := S) hp
  exact h.least.1

theorem upper_of_E_le (hp : p.Phase S.F) (h : S.E p ≤ C) :
    S.Upper p (C - p.mu * p.nu) :=
  (S.upper_E hp).mono (sub_le_sub_right h _)

variable [S.Laws]

theorem E_lsc (hp : p.Phase S.F)
    {ι : Type*} {l : Filter ι} {f : ι → Profile} (hf : ∀ᶠ i in l, (f i).Phase S.F)
    (hm : Tendsto (fun i => |f i - p|.mu) l (𝓝 0))
    (hn : Tendsto (fun i => (f i).nu) l (𝓝 p.nu)) (h : C < S.E p) :
    ∀ᶠ i in l, C < S.E (f i) := by
  by_contra! he
  have hu := S.upper_closed hp.nonneg (hf.mono fun _ h => h.nonneg) hm hn
    (tendsto_const_nhds (x := C) |>.sub ((tendsto_mu hm).mul hn))
    ((he.and_eventually hf).mono fun _ h => S.upper_of_E_le h.2 h.1)
  exact h.not_ge (by simpa using S.E_le hu)

theorem rat_slot (b : ℝ) (hp : p.Phase S.F) : Ratl (S.slot b p) := by
  rcases le_or_gt b p.mu with h | h
  · rw [(S.slot_top hp.nonneg).mpr h]
    exact rat_top
  · exact ((S.upper_iff hp.nonneg).mp (S.upper_E hp) h).1

theorem fee_le (hp : p.Phase S.F) (hb : p.mu < b) :
    S.fee b p ≤ S.E p - p.mu * p.nu :=
  sub_le_iff_le_add.mpr (((S.upper_iff hp.nonneg).mp (S.upper_E hp) hb).2)

theorem ξ_le_fee (hp : p.Phase S.F) (a : ℝ) (hb : p.mu ≤ b) :
    S.ξ a b p ≤ S.fee b p := by
  obtain ⟨r,hr⟩ := exists_lt a
  exact (S.bill_iff hp.nonneg hb _).mp ⟨S.rat_slot b hp,by simp [fee]⟩ a hr

theorem ξ_fee (hp : p.Phase S.F) (hb : p.mu ≤ b) :
    Tendsto (fun a => S.ξ a b p) atTop (𝓝 (S.fee b p)) := by
  refine ((S.rat_slot b hp).lim_put.sub_const (b*p.nu)).congr fun a => ?_
  rw [ξ,S.cod_tri _ _ hp.nonneg,S.cod_slot _ hp.nonneg,posPart_of_nonneg (sub_nonneg.mpr hb)]
  ring

omit [S.Laws] [S.Tame] in
theorem exists_lt_ξ (h : C < S.E p - p.mu * p.nu) :
    ∃ a b, p.nu < a ∧ p.mu < b ∧ C < S.ξ a b p := by
  by_contra! hh
  exact h.not_ge (sub_le_iff_le_add.mpr (S.E_le (fun a b => hh a b)))

theorem ξ_upper (hp : p.Phase S.F) (ha : p.nu ≤ a) (hb : p.mu ≤ b) :
    S.ξ a b p ≤ S.E p - p.mu * p.nu :=
  (S.upper_E hp).ξ_le hp ha hb

theorem E_nonneg (hp : p.Phase S.F) : 0 ≤ S.E p := by
  simpa using le_sub_iff_add_le.mp
    ((S.ξ_lower hp le_rfl le_rfl).trans (S.ξ_upper hp le_rfl le_rfl))

theorem tendsto_ξ (hp : p.Phase S.F)
    {ι : Type*} {l : Filter ι} {f g : ι → ℝ} (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun i => S.ξ (f i) (g i) p) l (𝓝 (S.E p - p.mu * p.nu)) := by
  refine tendsto_order.mpr ⟨fun _ h => ?_, fun _ h => ?_⟩
  · obtain ⟨a,b,ha,hb,h⟩ := S.exists_lt_ξ h
    filter_upwards [hf.eventually (eventually_ge_atTop a),
      hg.eventually (eventually_ge_atTop b)] with i hi hi'
    exact h.trans_le (S.ξ_mono hp ha.le hb.le hi hi')
  · filter_upwards [hf.eventually (eventually_ge_atTop p.nu),
      hg.eventually (eventually_ge_atTop p.mu)] with i hi hi'
    exact (S.ξ_upper hp hi hi').trans_lt h

theorem tendsto_ξ_self (hp : p.Phase S.F) :
    Tendsto (fun a => S.ξ a a p) atTop (𝓝 (S.E p - p.mu * p.nu)) :=
  S.tendsto_ξ hp tendsto_id tendsto_id

theorem tendsto_fee (hp : p.Phase S.F) :
    Tendsto (fun b => S.fee b p) atTop (𝓝 (S.E p - p.mu * p.nu)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (S.tendsto_ξ_self hp) tendsto_const_nhds
    ((eventually_ge_atTop _).mono fun b => S.ξ_le_fee hp b)
    ((eventually_gt_atTop _).mono fun _ => S.fee_le hp)

theorem E_congr (hp : p.Phase S.F) (hq : q.Phase S.F) (h : p =ᵐ[volume] q) :
    S.E p = S.E q := by
  have h1 := S.tendsto_ξ_self hp
  have h2 := S.tendsto_ξ_self hq
  simp only [ξ, S.tri_congr _ _ hp.nonneg hq.nonneg h, mu_congr h, nu_congr h] at h1 h2
  exact sub_left_inj.mp (tendsto_nhds_unique h1 h2)

@[simp] theorem E_zero : S.E 0 = 0 :=
  le_antisymm (by simpa using S.E_le S.upper_zero) (S.E_nonneg .zero)

theorem E_transpose (hp : p.Phase S.F) : S.E p.transpose = S.E p := by
  have h := S.tendsto_ξ_self hp.transpose
  simp only [S.ξ_transpose hp, Profile.mu_transpose, Profile.nu_transpose, mul_comm p.nu] at h
  exact sub_left_inj.mp (tendsto_nhds_unique h (S.tendsto_ξ_self hp))

theorem E_scale (hp : p.Phase S.F) {t : ℝ} (ht : 0 ≤ t) :
    S.E (t • p) = t^2 * S.E p := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have ht' := tendsto_id.const_mul_atTop ht
  have h := S.tendsto_ξ (hp.smul ht.le) ht' ht'
  simp only [S.ξ_scale hp ht, Profile.mu_smul, Profile.nu_smul, id_eq] at h
  linear_combination tendsto_nhds_unique h ((S.tendsto_ξ_self hp).const_mul (t^2))

theorem E_right (hp : p.Phase S.F) (z : TimeAxis) :
    S.E (p.right z) = z.R * S.E p := by
  have h := S.tendsto_ξ (hp.right z) (tendsto_id.const_mul_atTop z.R_pos) tendsto_id
  simp only [S.ξ_right hp z, Profile.mu_right, Profile.nu_right, id_eq] at h
  linear_combination tendsto_nhds_unique h ((S.tendsto_ξ_self hp).const_mul z.R)

theorem E_U (hp : p.Phase S.F) (z : TimeAxis) : S.E (p.U z) = S.E p := by
  rw [Profile.U, S.E_scale (hp.right z) (Real.exp_pos _).le, S.E_right hp,
    TimeType.R, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  ring_nf
  rw [Real.exp_zero, one_mul]

/-! ### Triangle consequences -/

theorem cod_tri_lower (hp : p.Phase S.F) (ha : p.nu ≤ a) (hb : p.mu ≤ b) :
    (a-p.nu)*(b-p.mu) - S.E p ≤ cod (S.tri a b p) := by
  have h := S.ξ_upper hp ha hb
  unfold ξ at h
  linear_combination h

omit [S.Tame] in
theorem cod_tri_upper (hp : p.Phase S.F) (ha : p.nu ≤ a) (hb : p.mu ≤ b) :
    cod (S.tri a b p) ≤ (a-p.nu)*(b-p.mu) := by
  have h := S.ξ_lower hp ha hb
  unfold ξ at h
  linear_combination h

omit [S.Tame] in
theorem cod_tri_le (hp : p.Phase S.F) (a b : ℝ) :
    cod (S.tri a b p) ≤ (a-p.nu)⁺ * (b-p.mu)⁺ := by
  have h := mul_nonneg (posPart_nonneg (a-p.nu)) (posPart_nonneg (b-p.mu))
  rcases le_total a p.nu with ha | ha
  · rw [S.tri_top_of_nu _ hp ha, cod_top]
    exact h
  rcases le_total b p.mu with hb | hb
  · rw [S.tri_top_of_mu _ hp.nonneg hb, cod_top]
    exact h
  rw [posPart_of_nonneg (sub_nonneg.mpr ha), posPart_of_nonneg (sub_nonneg.mpr hb)]
  exact S.cod_tri_upper hp ha hb

def edgeNum (a : ℝ) (p : Profile) : ℝ := a * p.mu + S.fee a p.transpose

theorem edge_tendsto (hp : p.Phase S.F) (ha : p.nu ≤ a) :
    Tendsto (fun b => size (S.tri a b p) - b*p.nu) atTop (𝓝 (S.edgeNum a p)) := by
  have h := S.ξ_fee hp.transpose (by simpa using ha : p.transpose.mu ≤ a)
  refine ((tendsto_const_nhds (x := a*p.mu)).add h).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with b hb
  rw [S.ξ_transpose hp, S.ξ_size _ (hp.nu_nonneg.trans ha) hb]
  ring

theorem edgeNum_tendsto (hp : p.Phase S.F) :
    Tendsto (fun a => S.edgeNum a p - a*p.mu) atTop (𝓝 (S.E p - p.mu*p.nu)) := by
  simpa [edgeNum, S.E_transpose hp, mul_comm p.nu] using S.tendsto_fee hp.transpose

/-! ### Under affine cost -/

variable [S.Affine]

theorem tendsto_phi_left (hp : p.Phase S.F) (hb : p.mu < b) :
    Tendsto (fun a => (a-p.nu)*(b-p.mu) - cod (S.tri a b p)) atTop (𝓝 (S.E p)) := by
  have h := (S.ξ_fee hp hb.le).add (tendsto_const_nhds (x := p.mu*p.nu))
  rw [fee, S.cost_slot hp hb, show (b-p.mu)*p.nu + S.E p - b*p.nu + p.mu*p.nu = S.E p by ring]
    at h
  refine h.congr fun a => ?_
  unfold ξ
  ring

theorem tendsto_phi_right (hp : p.Phase S.F) (ha : p.nu < a) :
    Tendsto (fun b => (a-p.nu)*(b-p.mu) - cod (S.tri a b p)) atTop (𝓝 (S.E p)) := by
  simpa [S.cod_tri_transpose _ _ hp, S.E_transpose hp, mul_comm _ (a-p.nu)] using
    S.tendsto_phi_left hp.transpose (by simpa using ha : p.transpose.mu < a)

end BSD.P2.Edges.Opp.Stage

end OAI.NumberTheory.BirchSwinnertonDyer

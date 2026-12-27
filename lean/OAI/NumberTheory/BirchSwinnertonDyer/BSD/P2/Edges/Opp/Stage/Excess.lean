module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Slot


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory

namespace BSD.P2.Edges.Opp

open SharedCat

variable {O : H.Arith}

namespace Stage

variable (S : Stage O)

/-- Excess ξ = Φ - μν. -/
def ξ (a b : ℝ) (p : Profile) : ℝ :=
  a * (b - p.mu) - b * p.nu - cod (S.tri a b p)

/-- A finite bound on ξ. -/
def Upper (p : Profile) (C : ℝ) : Prop :=
  ∀ ⦃a b⦄, p.nu < a → p.mu < b → S.ξ a b p ≤ C

variable [S.Laws]
variable {p q : Profile} {a b : ℝ}

theorem ξ_right (hp : p.Phase S.F) (z : TimeAxis) (a b : ℝ) :
    S.ξ (z.R*a) b (p.right z) = z.R * S.ξ a b p := by
  rw [ξ, ξ, Profile.mu_right, Profile.nu_right,
    S.cod_tri _ _ (hp.right z).nonneg, S.cod_tri _ _ hp.nonneg, (S.shift_slot z _ hp).put_eq]
  ring

theorem ξ_zero (ha : 0 ≤ a) (hb : 0 ≤ b) : S.ξ a b 0 = 0 := by
  simp [ξ, posPart_of_nonneg ha, posPart_of_nonneg hb]

theorem ξ_size (p : Profile) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    S.ξ a b p = size (S.tri a b p) - a * p.mu - b * p.nu := by
  simp [ξ, cod, posPart_of_nonneg ha, posPart_of_nonneg hb]
  ring

theorem ξ_transpose (hp : p.Phase S.F) (a b : ℝ) :
    S.ξ b a p.transpose = S.ξ a b p := by
  rw [ξ, ξ, Profile.mu_transpose, Profile.nu_transpose, S.cod_tri_transpose _ _ hp]
  ring

theorem ξ_lower (hp : p.Phase S.F) (ha : p.nu ≤ a) (hb : p.mu ≤ b) :
    -(p.mu * p.nu) ≤ S.ξ a b p := by
  have h := put_top_incr (S.slot b p) ha
  rw [S.put_slot_nu _ hp,S.cod_slot _ hp.nonneg,posPart_of_nonneg (sub_nonneg.mpr hb)] at h
  rw [ξ,S.cod_tri _ _ hp.nonneg]
  linarith only [h]

/-- Concavity in the first variable, in support form. -/
lemma ξ_support (hp : 0 ≤ p) (b d : ℝ) :
    ∃ r, ∀ a, S.ξ a b p ≤ S.ξ d b p + (a-d)*r := by
  refine ⟨b - p.mu - size (H.betweenGE ⊥ (pr (S.slot b p)) (-d)),fun a => ?_⟩
  rw [ξ,ξ,S.cod_tri _ _ hp,S.cod_tri _ _ hp]
  have h := put_top_support (S.slot b p) d a
  linear_combination h

lemma ξ_mono_left (hp : p.Phase S.F) (hb : p.mu ≤ b) :
    Monotone (fun a => S.ξ a b p) := by
  intro a d had
  obtain ⟨m,g⟩ := S.ξ_support hp.nonneg b d
  refine (g a).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr had) ?_))
  by_contra! h
  obtain ⟨r,k⟩ := exists_gt (max p.nu
    ((-(p.mu*p.nu)-S.ξ d b p) / m + d))
  obtain ⟨hr,l⟩ := max_lt_iff.mp k
  rw [← lt_sub_iff_add_lt, div_lt_iff_of_neg h] at l
  linarith only [l,g r,S.ξ_lower hp hr.le hb]

theorem ξ_mono_right (hp : p.Phase S.F) (ha : p.nu ≤ a) :
    Monotone (fun b => S.ξ a b p) := by
  intro b d h
  dsimp only
  rw [← S.ξ_transpose hp, ← S.ξ_transpose hp a d]
  exact S.ξ_mono_left hp.transpose (by simpa) h

theorem ξ_mono (hp : p.Phase S.F) (ha : p.nu ≤ a) (hb : p.mu ≤ b)
    {c d : ℝ} (h : a ≤ c) (g : b ≤ d) :
    S.ξ a b p ≤ S.ξ c d p :=
  (S.ξ_mono_left hp hb h).trans (S.ξ_mono_right hp (ha.trans h) g)

theorem ξ_scale (hp : p.Phase S.F) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    S.ξ (t*a) (t*b) (t • p) = t^2 * S.ξ a b p := by
  let z : TimeAxis := ⟨Real.log t,1⟩
  have hz : z.R = t := Real.exp_log ht
  have h : ((p.right z).transpose.right z).transpose = t • p := by
    rw [Profile.transpose_right, Profile.transpose_transpose, hz]
    congr 1
    ext x
    simp only [Profile.left_apply, Profile.right_apply, inv_inv]
    congr 1
    ext
    · simp
    · simp [z]
  rw [← h, S.ξ_transpose (hp.right z |>.transpose.right z), ← hz,
    S.ξ_right (hp.right z).transpose,
    S.ξ_transpose (hp.right z), S.ξ_right hp]
  ring

theorem ξ_scale' (hp : p.Phase S.F) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    S.ξ a b (t • p) = t^2 * S.ξ (a/t) (b/t) p := by
  rw [← S.ξ_scale hp ht, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne']

end Stage

namespace Stage
variable (S : Stage O) [S.Laws]
variable {p q : Profile} {C D a b : ℝ}

/-- Bounding cost intercept at width b. -/
def Bill (p : Profile) (b C : ℝ) : Prop :=
  Ratl (S.slot b p) ∧ cost (S.slot b p) ≤ C + b*p.nu

lemma bill_iff (hp : 0 ≤ p) (hb : p.mu ≤ b) (a : ℝ) :
    S.Bill p b C ↔ ∀ r > a, S.ξ r b p ≤ C := by
  rw [Bill,cost_put _ a]
  simp_rw [ξ,S.cod_tri _ _ hp,S.cod_slot _ hp,posPart_of_nonneg (sub_nonneg.mpr hb)]
  exact forall_congr' fun _ => forall_congr' fun _ => by constructor <;> intro <;> linarith

variable {S} in
lemma Bill.mono_width (h : S.Bill p a C) (hp : p.Phase S.F) (hb : p.mu ≤ b) (i : b ≤ a) :
    S.Bill p b C := (S.bill_iff hp.nonneg hb p.nu).mpr fun r g =>
  (S.ξ_mono_right hp g.le i).trans ((S.bill_iff hp.nonneg (hb.trans i) p.nu).mp h r g)

theorem upper_iff (hp : 0 ≤ p) : S.Upper p C ↔
    ∀ ⦃b : ℝ⦄, p.mu < b → Ratl (S.slot b p) ∧ cost (S.slot b p) ≤ C + b * p.nu := by
  constructor
  · exact fun h b hb => (S.bill_iff hp hb.le p.nu).mpr fun _ ha => h ha hb
  · exact fun h a b ha hb => (S.bill_iff hp hb.le p.nu).mp (h hb) _ ha

lemma upper_of_large (hp : p.Phase S.F) (h : ∀ᶠ b in atTop, S.Bill p b C) :
    S.Upper p C := by
  rw [S.upper_iff hp.nonneg]
  intro b hb
  obtain ⟨_,h,e⟩ := (h.and (eventually_ge_atTop b)).exists
  exact h.mono_width hp hb.le e

section Limit
variable {ι : Type*} {l : Filter ι} {f : ι → Profile}

theorem tendsto_mu (h : Tendsto (fun i => |f i - p|.mu) l (𝓝 0)) :
    Tendsto (fun i => (f i).mu) l (𝓝 p.mu) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  simpa only [Real.dist_eq, Profile.mu_sub] using (f i - p).abs_mu_le

theorem tendsto_nu (h : Tendsto (fun i => |f i - p|.nu) l (𝓝 0)) :
    Tendsto (fun i => (f i).nu) l (𝓝 p.nu) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  simpa only [Real.dist_eq, Profile.nu_sub] using (f i - p).abs_nu_le

theorem upper_closed (hp : 0 ≤ p) (hf : ∀ᶠ i in l, 0 ≤ f i)
    (hm : Tendsto (fun i => |f i - p|.mu) l (𝓝 0))
    (hn : Tendsto (fun i => (f i).nu) l (𝓝 p.nu))
    {c : ι → ℝ} (hc : Tendsto c l (𝓝 C)) (h : ∃ᶠ i in l, S.Upper (f i) (c i)) :
    S.Upper p C := by
  rw [S.upper_iff hp]
  intro b hb
  refine cost_closed_epigraph.mem_of_frequently_of_tendsto ?_
    ((S.tendsto_slot b hp hf hm).prodMk_nhds (hc.add (hn.const_mul b)))
  exact ((h.and_eventually hf).and_eventually
      ((tendsto_mu hm).eventually (gt_mem_nhds hb))).mono fun i hi =>
    (S.upper_iff hi.1.2).mp hi.1.1 hi.2

end Limit

theorem upper_zero : S.Upper 0 0 := by
  intro a b ha hb
  simp only [Profile.mu_zero, Profile.nu_zero] at *
  rw [S.ξ_zero ha.le hb.le]

namespace Upper
variable {S}

omit [S.Laws] in
theorem mono (h : S.Upper p C) (hc : C ≤ D) : S.Upper p D :=
  fun _ _ ha hb => (h ha hb).trans hc

theorem ξ_le (h : S.Upper p C) (hp : p.Phase S.F) (ha : p.nu ≤ a) (hb : p.mu ≤ b) :
    S.ξ a b p ≤ C := by
  obtain ⟨_,g⟩ := exists_gt a
  obtain ⟨_,k⟩ := exists_gt b
  exact (S.ξ_mono hp ha hb g.le k.le).trans
    (h (ha.trans_lt g) (hb.trans_lt k))

/-- Submodularity of the limiting intercept, in graph form for upper bounds
(so we need not know a priori that it is finite). -/
lemma submod (h : S.Upper p C) (g : S.Upper q D) (hp : p.Phase S.F) (hq : q.Phase S.F)
    {x : ℝ} (low : ∀ e, S.Upper (p ⊓ q) e → x ≤ e) :
    S.Upper (p ⊔ q) (C+D-x) := by
  intro a b ha hb
  have k : S.Upper (p ⊓ q) (C+D-S.ξ a b (p ⊔ q)) := by
    apply S.upper_of_large (hp.inf hq)
    filter_upwards [eventually_ge_atTop b] with r hr
    obtain ⟨pp,i⟩ := (S.upper_iff hp.nonneg).mp h
      ((Profile.mu_mono le_sup_left).trans_lt (hb.trans_le hr))
    obtain ⟨qq,j⟩ := (S.upper_iff hq.nonneg).mp g
      ((Profile.mu_mono le_sup_right).trans_lt (hb.trans_le hr))
    have l : S.ξ a b (p ⊔ q) ≤ cost (S.slot r (p ⊔ q)) - r*(p ⊔ q).nu := by
      refine (S.ξ_mono_right (hp.sup hq) ha.le hr).trans ?_
      refine (S.bill_iff (hp.sup hq).nonneg (hb.le.trans hr) _).mp ?_ a ha
      rw [Bill,sub_add_cancel,S.slot_sup _ hp.nonneg hq.nonneg]
      exact ⟨pp.sup qq,le_rfl⟩
    rw [S.slot_sup _ hp.nonneg hq.nonneg] at l
    rw [Bill,S.slot_inf hp.nonneg hq.nonneg (hb.le.trans hr)]
    refine ⟨pp.inf qq,?_⟩
    linear_combination i + j + cost_submod pp qq + l - r * nu_mod p q
  linarith only [low _ k]

theorem scale (h : S.Upper p C) (hp : p.Phase S.F) {t : ℝ} (ht : 0 ≤ t) :
    S.Upper (t • p) (t^2*C) := by
  rcases ht.eq_or_lt with rfl|ht
  · simpa using S.upper_zero
  intro a b ha hb
  rw [Profile.nu_smul,mul_comm,← lt_div_iff₀ ht] at ha
  rw [Profile.mu_smul,mul_comm,← lt_div_iff₀ ht] at hb
  rw [S.ξ_scale' hp ht]
  exact mul_le_mul_of_nonneg_left (h ha hb) (sq_nonneg _)

lemma zero (h : S.Upper 0 C) : 0 ≤ C := by simpa [ξ] using h.ξ_le .zero le_rfl le_rfl

omit [S.Laws] in
lemma least (h : S.Upper p C) : IsLeast {e | S.Upper p e} (sInf {e | S.Upper p e}) := by
  obtain ⟨_,ha⟩ := exists_gt p.nu
  obtain ⟨_,hb⟩ := exists_gt p.mu
  exact ⟨fun _ _ u v => le_csInf ⟨_,h⟩ fun _ k => k u v,
    fun _ h => csInf_le ⟨_,fun _ h => h ha hb⟩ h⟩

lemma sup (h : S.Upper p C) (g : S.Upper q D) (hp : p.Phase S.F) (hq : q.Phase S.F)
    (he : p ⊓ q = 0) : S.Upper (p ⊔ q) (C+D) :=
  by simpa using h.submod g hp hq (x := 0) (by rw [he]; exact fun _ h => h.zero)

/-- Raise a constant stretch by taking maximum with a pulse. -/
theorem raise (h : S.Upper p C) (g : S.Upper q D)
    (hp : p.Phase S.F) (hq : q.Phase S.F)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (he : p ⊓ (t • q) = s • q) :
    S.Upper (p ⊔ t • q) (C + (t^2 - s^2)*D) := by
  let x := sInf {e | S.Upper q e}
  have gx : S.Upper q x := g.least.1
  have ht := hs.trans hst
  have lower e (h : S.Upper (p ⊓ t • q) e) : s^2*x ≤ e := by
    rw [he] at h
    rcases hs.eq_or_lt with rfl|hs
    · rw [zero_smul] at h
      simpa using h.zero
    · have k := h.scale (hq.smul hs.le) (inv_nonneg.mpr hs.le)
      rw [inv_smul_smul₀ hs.ne',inv_pow] at k
      exact (le_inv_mul_iff₀ (sq_pos_of_pos hs)).mp (g.least.2 k)
  refine (h.submod (gx.scale hq ht) hp (hq.smul ht) lower).mono ?_
  linear_combination mul_le_mul_of_nonneg_left (show x ≤ D from g.least.2 g)
    (show 0 ≤ t^2-s^2 from sub_nonneg.mpr (by gcongr))

end Upper
end Stage
end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer

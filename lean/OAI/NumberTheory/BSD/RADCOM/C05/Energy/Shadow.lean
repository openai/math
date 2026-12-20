module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Charges
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Indic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] {d e : Deg L ℝ} {x y : F L}

lemma energy_le_iff {r : EReal} :
    d.energy ≤ r ↔ ∀ x, d.FinReg x → (d.obj x : EReal) ≤ r := by
  simp only [energy, iSup_le_iff]

lemma energy_le_coe_iff {r : ℝ} :
    d.energy ≤ (r : EReal) ↔ ∀ x, d.FinReg x → d.obj x ≤ r := by
  simp only [energy_le_iff, EReal.coe_le_coe_iff]

lemma lt_energy_iff {r : EReal} :
    r < d.energy ↔ ∃ x, d.FinReg x ∧ r < (d.obj x : EReal) := by
  simp only [← not_le, energy_le_iff, not_forall, exists_prop]

lemma FinReg.obj_le_energy (hx : d.FinReg x) : (d.obj x : EReal) ≤ d.energy :=
  energy_le_iff.mp le_rfl x hx

lemma energy_mono (hf : ∀ ⦃x⦄, d.FinReg x → e.FinReg x)
    (hle : ∀ ⦃x⦄, d.FinReg x → d.fd x ≤ e.fd x) : d.energy ≤ e.energy :=
  energy_le_iff.mpr (fun _ hx =>
    (EReal.coe_le_coe (sub_le_sub (hle hx) le_rfl)).trans (hf hx).obj_le_energy)

lemma Same.obj (h : d.Same e) (hx : d.FinReg x) : d.obj x = e.obj x :=
  congrArg (· - _) (hx.fd_congr (fun _ => h.eq))

lemma Same.energy (h : d.Same e) : d.energy = e.energy := by
  refine le_antisymm (energy_le_iff.mpr (fun x hx => ?_)) (energy_le_iff.mpr (fun x hx => ?_))
  · rw [h.obj hx]
    exact (h.finReg.mp hx).obj_le_energy
  · rw [← h.obj (h.finReg.mpr hx)]
    exact (h.finReg.mpr hx).obj_le_energy

lemma Same.s (h : d.Same e) : d.s = e.s := congrArg EReal.toReal h.energy

lemma Same.sigma (h : d.Same e) : d.sigma = e.sigma :=
  congrArg (fun r => √(2*r)) h.s

lemma Same.shadow (h : d.Same e) : d.opt = e.opt := by
  unfold Deg.opt
  congr 1
  funext p
  rw [h.sigma]
  apply propext
  apply and_congr_right
  intro _
  constructor
  · intro hd y hy
    have hy' := h.finReg.mpr hy
    rw [← hy'.fd_congr (fun _ => h.eq)]
    exact hd y hy'
  · intro he y hy
    rw [hy.fd_congr (fun _ => h.eq)]
    exact he y (h.finReg.mp hy)

lemma sigma_nonneg (d : Deg L ℝ) : 0 ≤ d.sigma := Real.sqrt_nonneg _

lemma energy_le_of_growth {c : ℝ} (h : ∀ x, d.FinReg x → d.fd x ≤ c * size x) :
    d.energy ≤ ((c^2 / 2 : ℝ) : EReal) := by
  refine energy_le_coe_iff.mpr (fun x hx => ?_)
  rw [obj]
  linarith only [h x hx, sq_nonneg (size x - c)]

lemma small_of_le {r : ℝ} (h : d.energy ≤ (r : EReal)) : d.Small :=
  (h.trans_lt (EReal.coe_lt_top _)).ne

lemma small_of_growth {c : ℝ} (h : ∀ x, d.FinReg x → d.fd x ≤ c * size x) :
    d.Small := small_of_le (energy_le_of_growth h)

lemma real_growth_iff :
    d.Growth ↔ ∃ c : ℝ, ∀ x, d.FinReg x → d.fd x ≤ c * size x := by
  simp [Growth]

lemma Growth.small (h : d.Growth) : d.Small := by
  obtain ⟨_, hc⟩ := real_growth_iff.mp h
  exact small_of_growth hc

namespace EBase

variable (h : d.EBase)
include h

lemma obj_zero : d.obj 0 = 0 := by simp [obj, h.fd_zero]

lemma energy_nonneg : 0 ≤ d.energy := by
  simpa [h.obj_zero] using h.finReg_zero.obj_le_energy

lemma energy_ne_bot : d.energy ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (by simp) h.energy_nonneg)

lemma s_nonneg : 0 ≤ d.s := EReal.toReal_nonneg h.energy_nonneg

lemma sigma_sq : d.sigma ^ 2 = 2 * d.s :=
  Real.sq_sqrt (mul_nonneg (by norm_num) h.s_nonneg)

lemma obj_chord (hx : d.FinReg x) (hy : d.FinReg y) (t : I) :
    (1 - (t : ℝ)) * d.obj x + t * d.obj y +
      (1 - (t : ℝ)) * t * (dist x y ^ 2 / 2) ≤ d.obj (chord x y t) := by
  simp only [obj, size_sq_chord]
  linarith only [h.le_fd_chord hx hy t]

lemma obj_dil {t : ℝ} (ht : 0 ≤ t) (x : F L) :
    d.obj (dil t x) = t * d.obj x + t * (1-t) * size x ^ 2 / 2 := by
  rw [obj, obj, h.fd_dil ht, smul_eq_mul, size_dil ht]
  ring

end EBase

namespace EFin

variable (h : d.EFin)
include h

lemma coe_s : (d.s : EReal) = d.energy := EReal.coe_toReal h.small h.energy_ne_bot

lemma s_le_iff {r : ℝ} : d.s ≤ r ↔ ∀ x, d.FinReg x → d.obj x ≤ r := by
  rw [← EReal.coe_le_coe_iff, h.coe_s, energy_le_coe_iff]

lemma obj_le_fin (hx : d.FinReg x) : d.obj x ≤ d.s := h.s_le_iff.mp le_rfl x hx

lemma exists_gt {r : ℝ} (hr : r < d.s) : ∃ x, d.FinReg x ∧ r < d.obj x := by
  rw [← not_le, h.s_le_iff] at hr
  simpa only [not_forall, not_le, exists_prop] using hr

lemma exists_seq : ∃ x : ℕ → F L, (∀ n, d.FinReg (x n)) ∧
    Tendsto (fun n => d.obj (x n)) atTop (𝓝 d.s) := by
  obtain ⟨u,-,hu,hu'⟩ := exists_seq_strictMono_tendsto d.s
  choose x hx hx' using fun n => h.exists_gt (hu n)
  exact ⟨x, hx, tendsto_of_tendsto_of_tendsto_of_le_of_le hu' tendsto_const_nhds
    (fun n => (hx' n).le) (fun n => h.obj_le_fin (hx n))⟩

private lemma cauchy {x : ℕ → F L} (hx : ∀ n, d.FinReg (x n))
    (ht : Tendsto (fun n => d.obj (x n)) atTop (𝓝 d.s)) : CauchySeq x := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hh : d.s - ε^2/8 < d.s := sub_lt_self _ (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_nhds hh))
  refine ⟨N, fun m hm n hn => ?_⟩
  have ha := (h.obj_chord (hx m) (hx n) halfTime).trans
    (h.obj_le_fin (h.finReg_chord (hx m) (hx n) _))
  rw [coe_halfTime] at ha
  have hsq : dist (x m) (x n) ^ 2 < ε ^ 2 := by
    linarith only [ha, hN m hm, hN n hn]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

private lemma gap_limit {x : ℕ → F L} (hx : ∀ n, d.FinReg (x n))
    (ht : Tendsto (fun n => d.obj (x n)) atTop (𝓝 d.s))
    {p : F L} (hp : Tendsto x atTop (𝓝 p)) (hy : d.FinReg y) :
    dist p y ^ 2 / 2 ≤ d.s - d.obj y := by
  let δ := dist p y ^ 2 / 2
  have bound (t : ℝ) (h₀ : 0 < t) (h₁ : t ≤ 1) :
      (1-t) * δ ≤ d.s - d.obj y := by
    have ha : (1-t) * d.s + t * d.obj y + (1-t) * t * δ ≤ d.s :=
      le_of_tendsto
        (((ht.const_mul (1-t)).add_const (t * d.obj y)).add
          ((((hp.dist tendsto_const_nhds).pow 2).div_const 2).const_mul _))
        (.of_forall fun n => (h.obj_chord (hx n) hy ⟨t,h₀.le,h₁⟩).trans
          (h.obj_le_fin (h.finReg_chord (hx n) hy _)))
    apply le_of_mul_le_mul_left _ h₀
    linarith only [ha]
  have hlim : Tendsto (fun t => (1-t) * δ) (𝓝[>] (0:ℝ)) (𝓝 δ) := by
    have ht₀ : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (ht₀.const_sub 1).mul_const δ
  exact le_of_tendsto hlim
    (mem_of_superset (Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one))
      (fun t ht => bound t ht.1 ht.2))

private lemma opt_spec :
    size d.opt = d.sigma ∧ ∀ y, d.FinReg y → d.fd y ≤ pair d.opt y := by
  refine Classical.epsilon_spec (p := fun p => size p = d.sigma ∧
    ∀ y, d.FinReg y → d.fd y ≤ pair p y) ?_
  obtain ⟨x,hx,ht⟩ := h.exists_seq
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (h.cauchy hx ht)
  have hg := h.gap_limit hx ht hp h.finReg_zero
  rw [h.obj_zero, sub_zero] at hg
  change size p ^ 2 / 2 ≤ d.s at hg
  have hs (y : F L) (hy : d.FinReg y) : d.fd y ≤ pair p y := by
    by_contra! hbad
    let t := (d.s + 1) / (d.fd y - pair p y)
    have hpos := sub_pos.mpr hbad
    have ht0 : 0 ≤ t := div_nonneg (add_nonneg h.s_nonneg zero_le_one) hpos.le
    have he : t * (d.fd y - pair p y) = d.s + 1 := div_mul_cancel₀ _ hpos.ne'
    have ha := h.gap_limit hx ht hp (hy.dil t)
    rw [dist_sq_eq, pair_dil_right ht0, obj, h.fd_dil ht0, smul_eq_mul] at ha
    linarith only [sq_nonneg (size p), ha, he]
  have he : d.s ≤ size p ^ 2 / 2 := by
    rw [← EReal.coe_le_coe_iff, h.coe_s]
    exact energy_le_of_growth (fun y hy => (hs y hy).trans (pair_le ..))
  refine ⟨p, ?_, hs⟩
  rw [sigma, show 2 * d.s = size p ^ 2 by linarith only [he, hg], Real.sqrt_sq (size_nonneg _)]

lemma size_opt : size d.opt = d.sigma := h.opt_spec.1

lemma size_sq_opt : size d.opt ^ 2 = 2 * d.s := by rw [h.size_opt, h.sigma_sq]

lemma len_opt : len d.opt = d.deg ⊤ := by
  have hk (t : ℝ) : t * d.deg ⊤ ≤ pair d.opt (anchor t) :=
    (h.fd_anchor t).symm.le.trans (h.opt_spec.2 _ (h.finReg_anchor _))
  simp only [pair_anchor] at hk
  linarith only [hk 1, hk (-1)]

lemma deg_top_eq_pair : d.deg ⊤ = pair d.opt (indic ⊤) := by
  rw [← h.len_opt, indic_top, pair_anchor]
  ring

lemma deg_le_pair {U : L} (hr : d.Reg U) : d.deg U ≤ pair d.opt (indic U) :=
  (h.fd_indic U).symm.le.trans (h.opt_spec.2 _ (h.finReg_indic hr))

lemma support (hx : d.Adm x) : d.fd x ≤ pair d.opt x :=
  (hx.fd_mono (adm_pairDeg d.opt _)
    (fun _ => h.deg_le_pair) h.deg_top_eq_pair).trans_eq (fd_pairDeg ..)

lemma gap (hx : d.Adm x) : dist d.opt x ^ 2 / 2 ≤ d.s - d.obj x := by
  rw [dist_sq_eq, h.size_sq_opt, obj]
  linarith only [h.support hx]

lemma obj_le (hx : d.Adm x) : d.obj x ≤ d.s :=
  sub_nonneg.mp (le_trans (by positivity) (h.gap hx))

lemma dist_opt_le (hx : d.Adm x) : dist d.opt x ≤ √(2 * (d.s - d.obj x)) :=
  Real.le_sqrt_of_sq_le (by linarith only [h.gap hx])

/-- Near-support estimate. -/
lemma near_support (hx : d.Adm x) (hy : d.Adm y) :
    d.fd y ≤ pair x y + √(2 * (d.s - d.obj x)) * size y := by
  apply (h.support hy).trans
  rw [add_comm, ← sub_le_iff_le_add]
  exact (le_of_abs_le (abs_pair_sub_left ..)).trans
    (mul_le_mul_of_nonneg_right (h.dist_opt_le hx) (size_nonneg _))

lemma tendsto_opt {ι : Type*} {l : Filter ι} {f : ι → F L}
    (hf : ∀ᶠ i in l, d.Adm (f i))
    (ht : Tendsto (fun i => d.obj (f i)) l (𝓝 d.s)) :
    Tendsto f l (𝓝 d.opt) := by
  have hr : Tendsto (fun i => √(2 * (d.s - d.obj (f i)))) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := d.s)).sub ht).const_mul 2 |>.sqrt
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hr
  filter_upwards [hf] with i hi
  rw [dist_comm]
  exact h.dist_opt_le hi

lemma tendsto_fd {ι : Type*} {l : Filter ι} {f : ι → F L}
    (hf : ∀ᶠ i in l, d.Adm (f i))
    (ht : Tendsto (fun i => d.obj (f i)) l (𝓝 d.s)) :
    Tendsto (fun i => d.fd (f i)) l (𝓝 (2*d.s)) := by
  have ha := ht.add (((h.tendsto_opt hf ht).size.pow 2).div_const 2)
  rw [h.size_sq_opt, show d.s + 2*d.s/2 = 2*d.s by ring] at ha
  simpa only [obj, sub_add_cancel] using ha

lemma exists_approx : ∃ x : ℕ → F L, (∀ n, d.FinReg (x n)) ∧
    Tendsto x atTop (𝓝 d.opt) ∧ Tendsto (fun n => d.fd (x n)) atTop (𝓝 (2*d.s)) := by
  obtain ⟨x,hx,ht⟩ := h.exists_seq
  have ha : ∀ᶠ n in atTop, d.Adm (x n) := .of_forall fun n => h.adm (hx n)
  exact ⟨x,hx,h.tendsto_opt ha ht,h.tendsto_fd ha ht⟩

lemma fd_le (hx : d.Adm x) : d.fd x ≤ d.sigma * size x := by
  rw [← h.size_opt]
  exact (h.support hx).trans (pair_le ..)

lemma deg_le {U : L} (hr : d.Reg U) : d.deg U ≤ d.sigma * √(len U) := by
  rw [← h.fd_indic U, ← size_indic U]
  exact h.fd_le (h.adm_indic hr)

lemma growth : d.Growth :=
  real_growth_iff.mpr ⟨d.sigma, fun _ hx => h.fd_le (h.adm hx)⟩

lemma deg_le_uniform {U : L} (hr : d.Reg U) :
    d.deg U ≤ d.sigma * √(total L) :=
  (h.deg_le hr).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (len_le_total _)) d.sigma_nonneg)

lemma bdd : ∃ C : ℝ, ∀ ⦃U⦄, d.Reg U → d.deg U ≤ C :=
  ⟨_, fun _ => h.deg_le_uniform⟩

lemma sub_deg_top_le {U : L} (hr : d.Reg U) :
    d.deg U - d.deg ⊤ ≤ d.sigma * √(dist U ⊤) := by
  rw [h.deg_top_eq_pair, ← h.size_opt, ← dist_sq_indic, Real.sqrt_sq dist_nonneg]
  exact (sub_le_sub (h.deg_le_pair hr) le_rfl).trans (le_of_abs_le (abs_pair_sub_right ..))

lemma abs_deg_top_le : |d.deg ⊤| ≤ d.sigma * √(total L) := by
  rw [h.deg_top_eq_pair, ← h.size_opt, show total L = len (⊤ : L) from rfl, ← size_indic]
  exact abs_pair_le ..

lemma sigma_le_iff {c : ℝ} (hc : 0 ≤ c) :
    d.sigma ≤ c ↔ ∀ x, d.FinReg x → d.fd x ≤ c * size x := by
  refine ⟨fun hle x hx => (h.fd_le (h.adm hx)).trans
    (mul_le_mul_of_nonneg_right hle (size_nonneg _)), fun hb => ?_⟩
  have ha := energy_le_of_growth hb
  rw [← h.coe_s, EReal.coe_le_coe_iff] at ha
  refine Real.sqrt_le_iff.mpr ⟨hc, ?_⟩
  linarith only [ha]

lemma opt_eq_of_support {p : F L} (hp : size p ≤ d.sigma)
    (hs : ∀ x, d.FinReg x → d.fd x ≤ pair p x) : d.opt = p := by
  obtain ⟨x,hx,hxt,hfd⟩ := h.exists_approx
  have ha := le_of_tendsto_of_tendsto' hfd
    ((tendsto_const_nhds (x := p)).pair hxt) (fun n => hs _ (hx n))
  rw [OAI.NumberTheory.HeckeWeil.AR.pair_comm, ← h.size_sq_opt] at ha
  rw [← h.size_opt] at hp
  exact eq_of_pair ha ((pow_le_pow_left₀ (size_nonneg _) hp 2).trans ha)

/-- Check the optimizer just on cuts. -/
lemma opt_eq_of_support_deg {p : F L} (hp : size p ≤ d.sigma)
    (hs : ∀ ⦃U⦄, d.Reg U → d.deg U ≤ pair p (indic U))
    (ht : d.deg ⊤ = len p) : d.opt = p := by
  refine h.opt_eq_of_support hp (fun x hx => ?_)
  rw [← fd_pairDeg]
  refine (h.adm hx).fd_mono (adm_pairDeg ..) hs ?_
  rw [ht, deg_pairDeg, indic_top, pair_anchor]
  ring

lemma isOpt_iff : d.IsOpt x ↔ d.Adm x ∧ d.obj x = d.s :=
  ⟨fun hopt => ⟨hopt.adm, EReal.coe_eq_coe_iff.mp (hopt.eq.symm.trans h.coe_s.symm)⟩,
    fun ⟨ha,he⟩ => ⟨ha, by rw [he, h.coe_s]⟩⟩

lemma isOpt_of_le (hx : d.Adm x) (hle : d.s ≤ d.obj x) : d.IsOpt x :=
  h.isOpt_iff.mpr ⟨hx, le_antisymm (h.obj_le hx) hle⟩

lemma isOpt_opt_iff :
    d.IsOpt d.opt ↔ d.Adm d.opt ∧ d.fd d.opt = 2 * d.s := by
  rw [h.isOpt_iff, obj, h.size_sq_opt]
  exact and_congr_right fun _ => by constructor <;> intro <;> linarith

lemma opt_eq (hx : d.IsOpt x) : d.opt = x := by
  have ha := h.dist_opt_le hx.adm
  rw [(h.isOpt_iff.mp hx).2, sub_self, mul_zero, Real.sqrt_zero] at ha
  exact dist_le_zero.mp ha

end EFin

namespace EBase

variable (h : d.EBase)
include h

lemma small_iff : d.Small ↔ d.Growth :=
  ⟨fun hf => EFin.growth ⟨h,hf⟩, Growth.small⟩

lemma eFin_of_growth {c : ℝ} (hg : ∀ x, d.FinReg x → d.fd x ≤ c * size x) :
    d.EFin := ⟨h, small_of_growth hg⟩

lemma obj_le_energy (hx : d.Adm x) : (d.obj x : EReal) ≤ d.energy := by
  by_cases hh : d.energy = ⊤
  · rw [hh]; exact le_top
  have hf : d.EFin := ⟨h, hh⟩
  rw [← hf.coe_s]
  exact EReal.coe_le_coe (hf.obj_le hx)

lemma isOpt_of_max (hx : d.Adm x)
    (hm : ∀ y, d.FinReg y → d.obj y ≤ d.obj x) : d.IsOpt x :=
  ⟨hx, (energy_le_coe_iff.mpr hm).antisymm (h.obj_le_energy hx)⟩

lemma growth_of_unit {c : ℝ} (hc : ∀ x, d.FinReg x → size x ≤ 1 → d.fd x ≤ c)
    (x) (hx : d.FinReg x) : d.fd x ≤ c * size x := by
  rcases (size_nonneg x).eq_or_lt with he|hp
  · have hx0 : x = 0 := dist_eq_zero.mp he.symm
    rw [← he, mul_zero, hx0, h.fd_zero]
  have hi := inv_pos.mpr hp
  have hi' : size (dil (size x)⁻¹ x) ≤ 1 := by rw [size_dil hi.le, inv_mul_cancel₀ hp.ne']
  have ha := hc _ (hx.dil _) hi'
  rw [h.fd_dil hi.le, smul_eq_mul, ← div_eq_inv_mul] at ha
  exact (div_le_iff₀ hp).mp ha

end EBase

lemma EFin.sigma_le_iff_unit (h : d.EFin) {c : ℝ} :
    d.sigma ≤ c ↔ ∀ x, d.FinReg x → size x ≤ 1 → d.fd x ≤ c := by
  constructor
  · intro hle x hx hx'
    exact (h.fd_le (h.adm hx)).trans
      ((mul_le_of_le_one_right d.sigma_nonneg hx').trans hle)
  · intro hc
    have ha := hc _ h.finReg_zero (by simp)
    rw [h.fd_zero] at ha
    exact (h.sigma_le_iff ha).mpr (h.growth_of_unit hc)

lemma IsOpt.small (hx : d.IsOpt x) : d.Small := small_of_le hx.eq.le

lemma IsOpt.obj_eq (hx : d.IsOpt x) : d.obj x = d.s := by
  rw [s, hx.eq]
  exact (EReal.toReal_coe _).symm

lemma Full.eBase (h : d.Full) : d.EBase := ⟨h.toLaw, h.top⟩

lemma Full.eGood (h : d.Full) (hs : d.Small) : d.EGood := ⟨⟨h.eBase, hs⟩, h.closed⟩

lemma EGood.full (h : d.EGood) : d.Full where
  toLaw := h.toLaw
  closed := h.closed
  bdd := h.bdd
  top := h.top

end OAI.NumberTheory.BSD.RADCOM.Deg

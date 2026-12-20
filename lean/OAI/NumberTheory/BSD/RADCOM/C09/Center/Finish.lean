module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.CenterLaw
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Secant
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Potential
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Attain
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Centering
import OAI.NumberTheory.BSD.RADCOM.C09.Center.SolveBase
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.MiddleService

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky
namespace Tangent

open Filter
open scoped Topology

variable {G : QGroup} {a : ℕ} {ι : Type}

structure Series (r : ι → ℕ) (p : ℕ → ι → Packet) (x : QCol ι) : Prop where
  q (n : ℕ) (i : ι) : star (p n i).q = x i ()
  error (i : ι) : Tendsto (fun n => (p n i).δ) atTop (𝓝 0)
  charge (i j : ι) : Tendsto (fun n => (p n i).b * (p n j).δ) atTop (𝓝 0)
  cross (i j : ι) (h : r i < r j) :
    Tendsto (fun n => (p n i).comass * (p n j).mass) atTop (𝓝 0)

lemma series_exists (G : QGroup) (r : ι → ℕ) (x : QCol ι) :
    ∃ p, Series r p x := by
  let s (n : ℕ) := (n:ℝ) + 2
  have hs n : 1 < s n := by unfold s; linarith [(n.cast_nonneg (α := ℝ))]
  have ht : Tendsto s atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let u n (i : ι) := (r i:ℝ) * s n
  let v n i := u n i + s n
  choose p hq hb he hm hc _ using fun n i =>
    packetWindow G (x i ()) (u n i) (v n i) (hs n) (by unfold v; ring)
  have hd i : Tendsto (fun n => (p n i).δ) atTop (𝓝 0) := by
    simp_rw [he]
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ht)
  refine ⟨p,hq,hd,fun i j => ?_,fun i j h => ?_⟩
  · simp_rw [hb]
    simpa using (hd j).const_mul (8 * ‖x i ()‖)
  · have hlim : Tendsto (fun n =>
        (16/s n * ‖x i ()‖) * (16/s n * ‖x j ()‖)) atTop (𝓝 0) := by
      have hh := (tendsto_const_nhds (x := (16:ℝ))).div_atTop ht
      simpa using (hh.mul_const (‖x i ()‖)).mul (hh.mul_const (‖x j ()‖))
    refine squeeze_zero (fun _ => mul_nonneg (Packet.comass_nonneg _) (Packet.mass_nonneg _))
      (fun n => ?_) hlim
    have hs' : 0 < s n := zero_lt_one.trans (hs n)
    have hgap : v n i ≤ u n j := by
      have h' : (r i : ℝ) + 1 ≤ r j := by exact_mod_cast h
      unfold v u
      simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h' hs'.le
    calc
      _ ≤ _ := mul_le_mul (hc n i) (hm n j) (Packet.mass_nonneg _) (by positivity)
      _ = Real.exp (v n i/2 + -u n j/2) *
          ((16/s n * ‖x i ()‖) * (16/s n * ‖x j ()‖)) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith))

def opposite (p : ι → Packet) (i : ι) := (p i).oppo

variable {r : ι → ℕ} {p : ℕ → ι → Packet} {x : QCol ι}

lemma Series.empty (r : ι → ℕ) : Series r (fun _ => 0) 0 := by
  constructor <;> simp

lemma Series.cancel (hp : Series r p x) :
    Series r (fun n => p n + opposite (p n)) 0 := by
  constructor
  · simp [opposite]
  · intro i
    simpa [opposite] using (hp.error i).add (hp.error i)
  · intro i j
    let h := hp.charge i j
    simpa [opposite,add_mul,mul_add] using (h.add h).add (h.add h)
  · intro i j hij
    let h := hp.cross i j hij
    simpa [opposite,add_mul,mul_add] using (h.add h).add (h.add h)

variable [Fintype ι]

lemma Series.tendsto_reserve (hp : Series r p x) :
    Tendsto (fun n => reserve (p n) r) atTop (𝓝 0) := by
  have hpair (i j : ι) : Tendsto (fun n => pairCost (p n) r i j) atTop (𝓝 0) := by
    by_cases h : i = j
    · simp [pairCost,h]
    by_cases hr : r i < r j
    · simpa [pairCost,h,hr] using (hp.charge i j).add (hp.cross i j hr)
    · simpa [pairCost,h,hr] using hp.charge i j
  unfold reserve
  simpa using tendsto_finsetSum Finset.univ
    (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => hpair i j))

lemma Series.tendsto_energyMat (hp : Series r p x) (S : Sky G a) [S.BaseLaw]
    (W : ℕ → ℝ) (hw : ∀ n, 0 < remW (W n) (p n)) :
    Tendsto (fun n => energyMat S (W n) (p n)) atTop (𝓝 x.cov) := by
  have hq n i : (p n i).q = star (x i ()) := by rw [← hp.q n i,star_star]
  refine HMat.tendsto_iff_apply.mpr fun i j => ?_
  by_cases hij : i = j
  case neg =>
    simp [energyMat_apply,hij,hq,QMat.col_mul_row_apply]
  subst j
  have he (n : ℕ) : selfE S (W n) (p n i) - a * ‖x i ()‖ ^ 2 ∈
      Set.Icc 0 (S.C * (p n i).δ ^ 2) := by
    simpa [energy, selfE, pr,hq] using S.energy_est (p n i)
      (sub_pos.mpr (mass_lt_pos _ _ (hw n) i))
  have ht : Tendsto (fun n => selfE S (W n) (p n i)) atTop (𝓝 (a * ‖x i ()‖ ^ 2)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero (fun n => (he n).1) (fun n => (he n).2)
      (by simpa using ((hp.error i).pow 2).const_mul S.C)
  have hd := ht.div_const a
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast S.pos.ne')] at hd
  simpa [energyMat_apply,QMat.col_mul_row_apply,Function.comp_def, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self, sq] using
    (Quaternion.continuous_coe.tendsto _).comp hd

variable {S : Sky G a} {B : Edges ι Packet}
    (T : Tangent S B r)

lemma shrink_q (p : ι → Packet) (n : ℕ) (i : ι) :
    (T.shrinkProbe p n i).q = (p i).q := by simp [shrinkProbe]

lemma shrink_δ (p : ι → Packet) (n : ℕ) (i : ι) :
    (T.shrinkProbe p n i).δ = (p i).δ := by simp [shrinkProbe]

lemma shrink_comass (p : ι → Packet) (i : ι) :
    Tendsto (fun n => (T.shrinkProbe p n i).comass) atTop (𝓝 0) := by
  simpa [shrinkProbe,T.exp_loge] using T.step_lim.mul_const (p i).comass

lemma offsetW_lim (W : ℝ) (p : ι → Packet) (hw : 0 < remW W p) :
    Tendsto (T.offsetW W p) atTop atTop :=
  by
    unfold offsetW
    simp only [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨T.step_lim, .of_forall T.step_pos⟩)).const_mul_atTop hw

lemma coeff_offsetK (b : ι → ℝ) (p : ι → Packet) :
    Tendsto (fun n => (T.x n).1.coeff a (T.offsetK b p n)) atTop (𝓝 T.point) := by
  simpa [offsetK,k,Edges.coeff_shift] using
    T.coeff_lim.add (T.step_lim.smul (tendsto_const_nhds (x := wdiag a (adjust b p))))

lemma series_floor {D : HMat ι} {σ c α : ℝ} (hα : 0 < α) (hp : Series r p x)
    (hf : S.FloorAt B r D x σ c α) (hd : dist T.point D < α) (he : T.err < α) :
    ∀ᶠ m in atTop, ∀ W b, 0 < remW W (p m) →
      ∀ᶠ n in atTop, c ≤ σ * T.tildeLoss W b (p m) n := by
  filter_upwards [eventually_all.mpr (fun i => (hp.error i).eventually_lt_const hα)]
    with m hm W b hw
  filter_upwards [
    ((T.coeff_offsetK b (p m)).dist tendsto_const_nhds).eventually_lt_const hd,
    T.err_lim.eventually_lt_const he,
    eventually_all.mpr (fun i => (T.shrink_comass (p m) i).eventually_lt_const hα),
    (T.offsetW_lim W (p m) hw).eventually (eventually_gt_atTop α⁻¹)] with n hdn hen hcn hwn
  exact hf _ _ _ _ hdn hen
    (fun i => by rw [T.shrink_q]; exact hp.q m i)
    (fun i => by rw [T.shrink_δ]; exact hm i) hcn hwn

variable [S.BaseLaw]

lemma lin_bound (hr : r.Injective) {q : ℕ → ι → Packet} {y : QCol ι} {c : ℝ}
    (hp : Series r p x) (hq : Series r (fun m => p m + q m) y)
    (h : ∀ᶠ m in atTop, ∀ W b, 0 < remW W (p m + q m) →
      ∀ᶠ n in atTop,
        c ≤ T.tildeLoss W b (p m + q m) n - T.tildeLoss W b (p m) n) :
    c ≤ T.lin (y.cov - x.cov) := by
  let W m := (∑ i, ((p m + q m) i).mass) + 1
  have hw m : 0 < remW (W m) (p m + q m) := by unfold remW W; linarith
  have hw' m := lt_of_lt_of_le (hw m) (remW_add ..)
  have hm := ((T.lin.continuous.tendsto _).comp
    ((hq.tendsto_energyMat S W hw).sub (hp.tendsto_energyMat S W hw'))).add
      ((hq.tendsto_reserve.sub hp.tendsto_reserve).const_mul T.N)
  rw [sub_zero,mul_zero,add_zero] at hm
  apply ge_of_tendsto hm
  filter_upwards [h] with m hm
  let b i := (p m i).comass
  exact ((ALE.of_eventually (hm _ b (hw m))).trans
    (T.loss_jump (W m) b (p m) (q m) hr rfl (hw m))).le_const

lemma endpoint_bound (hr : r.Injective) {σ c α : ℝ} {D : HMat ι}
    (hσ : σ = 1 ∨ σ = -1)
    (hα : 0 < α) (hf : S.FloorAt B r D x σ c α)
    (hd : dist T.point D < α) (he : T.err < α) :
    c ≤ T.lin (σ • x.cov) := by
  obtain ⟨p,hp⟩ := series_exists G r x
  have hu := T.series_floor hα hp hf hd he
  have hz : (0 : QCol ι).cov = 0 := by apply HMat.ext; simp
  rcases hσ with rfl|rfl
  · suffices c ≤ T.lin (x.cov - (0 : QCol ι).cov) by simpa [hz] using this
    refine T.lin_bound hr (q := p) (Series.empty r) (by simpa) ?_
    filter_upwards [hu] with m hm W b hw
    have hw' := lt_of_lt_of_le hw (remW_add ..)
    rw [zero_add] at hw
    filter_upwards [hm W b hw] with n hn
    rw [zero_add,T.tilde_empty W b hw',sub_zero]
    rwa [one_mul] at hn
  · suffices c ≤ T.lin ((0 : QCol ι).cov - x.cov) by simpa [hz] using this
    refine T.lin_bound hr hp hp.cancel ?_
    filter_upwards [hu] with m hm W b hw
    filter_upwards [hm W b (lt_of_lt_of_le hw (remW_add ..))] with n hn
    linarith only [hn,T.tilde_nonneg W b _ hw n]

end Tangent

lemma localSlope {G : QGroup} {a : ℕ} (S : Sky G a) [S.LossLaw] : S.LocalSlope := by
  intro ι _ B D x σ c hs
  let := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ := exists_injective_rank ι
  apply (S.centered B hr).ale_secant
  intro b hb
  obtain ⟨b', hbb, hb'⟩ := exists_between hb
  obtain ⟨α,hα,hf⟩ := hs.floorAt r hb'
  have hσ : σ = 1 ∨ σ = -1 := hs.imp And.left And.left
  refine ⟨α,hα,fun t hd he => ?_⟩
  exact lt_of_lt_of_le hbb ((show Tangent S B r from ⟨t⟩).endpoint_bound hr hσ hα hf hd he)

public theorem finish [MiddleService] : CenterService where
  proveCenter S _ := by
    let := S.base
    let := MiddleService.proveMiddle S
    let := S.solveLoss
    exact S.localSlope.solve

end OAI.NumberTheory.BSD.RADCOM.C09.Sky

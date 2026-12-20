module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Backend
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Supply
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxCopy
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Density
public import OAI.NumberTheory.RankCircuits.Prism
public import OAI.NumberTheory.RankCircuits.WAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Panorama.Rates

/-!
# Panorama: asymptotic estimates
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau

open OAI.NumberTheory.RankCircuits DeskTheory Spectrum Sharp Real NumberField Fan
open Filter Topology
open scoped RealInnerProductSpace

variable {F : Type} [Field F] [NumberField F]

open Dusk Tape
local notation "d" => OAI.NumberTheory.HeckeWeil.absDeg F
private abbrev N (i : ℕ) := (Tape.n i : ℝ)

variable {a : ℕ → Ap} {g : ℕ → Grid}

private def m (B : Box) (i : ℕ) := ⌈N i * B.h⌉₊

private lemma tendsto_m (B : Box) :
    Tendsto (fun i => (m B i : ℝ) / N i) limFilter (𝓝 B.h) := by
  have h := (tendsto_const_div_n 1).const_add B.h
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => (le_div_iff₀' (n_pos_real i)).mpr (Nat.le_ceil _)) (fun i => ?_)
  have hi : 0 < N i := n_pos_real i
  change (⌈N i * B.h⌉₊ : ℝ) / N i ≤ B.h + 1 / N i
  rw [div_le_iff₀' hi, mul_add, mul_one_div_cancel hi.ne']
  exact (Nat.ceil_lt_add_one (by positivity)).le

private lemma tendsto_fee
    (hg : Tendsto (fun i => log (g i).n / N i) limFilter (𝓝 0)) :
    Tendsto (fun i => fee (g i) / N i) limFilter (𝓝 0) := by
  have h := (tendsto_const_div_n (log 2)).add
    (((tendsto_const_div_n (log 4)).add hg).const_mul 4)
  rw [add_zero,mul_zero,add_zero] at h
  refine h.congr (fun i => ?_)
  have := (g i).pos
  dsimp only [fee,N]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

section
variable (B : Box) (ha : Tendsto (fun i => (a i).v) limFilter (𝓝 0))
include ha

private lemma tendsto_hi : Tendsto (fun i => (a i).hi) limFilter (𝓝 (1/2)) := by
  simpa only [mul_zero, add_zero, Ap.hi] using (ha.const_mul 2).const_add (1/2)
private lemma tendsto_lo : Tendsto (fun i => (a i).lo) limFilter (𝓝 (1/2)) := by
  simpa only [mul_zero, sub_zero, Ap.lo] using (ha.const_mul 2).const_sub (1/2)

private lemma tendsto_ell : Tendsto (fun i => (band (a i) B).ell) limFilter (𝓝 B.ell) := by
  simp_rw [band_ell]
  simpa using (((tendsto_hi ha).log (by norm_num)).const_add B.ell).sub
    ((tendsto_lo ha).log (by norm_num))

private lemma narrow : ∀ᶠ i in limFilter, (band (a i) B).b ≤ 2*(band (a i) B).a := by
  have hl : B.ell < log 2 := B.ell_le.trans_lt (by linarith [Real.log_two_gt_d9])
  filter_upwards [(tendsto_ell B ha).eventually (ge_mem_nhds hl)] with i hi
  let b := band (a i) B
  exact (div_le_iff₀ b.pos).mp
    ((Real.log_le_log_iff (div_pos b.pos' b.pos) (by norm_num)).mp hi)

private lemma tendsto_mu : Tendsto (fun i => (band (a i) B).mu) limFilter (𝓝 (2*B.dNu)) := by
  have h := (((tendsto_lo ha).mul_const B.nuHi⁻¹).inv₀ (by positivity)).sub
    (((tendsto_hi ha).mul_const B.nuLo⁻¹).inv₀ (by positivity))
  convert h using 2
  · rfl
  simp only [Band.dNu, mul_inv_rev, inv_inv]
  ring

private def surcharge (F : Type) [Field F] [NumberField F] (C : ℝ) (B : Box) : ℝ :=
  2*rdLog F + C * log (2/B.ell)

variable (F) in
private lemma tendsto_overhead (C t : ℝ) :
    Tendsto (fun i => overhead F C t (log (N i)) (band (a i) B) (m B i) / N i)
      limFilter (𝓝 (B.h * surcharge F C B)) := by
  have hl := tendsto_ell B ha
  have h₁ : Tendsto (fun i => log (N i)^6 / N i) limFilter (𝓝 0) :=
    Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_n_real
  have h₂ := (tendsto_m B).mul
    (((((tendsto_const_nhds (x := (2:ℝ))).div hl B.ell_pos.ne').log (by positivity)).const_mul C).const_add (2*rdLog F))
  have h := ((tendsto_const_div_n t).add h₂).add
    ((h₁.const_mul C).div hl B.ell_pos.ne')
  rw [zero_add, mul_zero, zero_div, add_zero] at h
  unfold surcharge
  refine h.congr (fun i => ?_)
  dsimp only [overhead,N,Pi.div_apply]
  ring

variable (F) in
private lemma tendsto_loss :
    Tendsto (fun i => loss F (log (N i)) (band (a i) B) (m B i) / N i)
      limFilter (𝓝 (B.h * B.ell)) := by
  have h := ((tendsto_m B).mul (tendsto_ell B ha)).add
    (((tendsto_m B).const_mul d).mul (tendsto_const_div_n 1))
  rw [mul_zero, add_zero] at h
  refine h.congr (fun i => ?_)
  dsimp only [loss,N]
  rw [Real.exp_neg, Real.exp_log (n_pos_real i)]
  ring

end

private def coeff (C : ℝ) := 4*(3+C)

variable (F) in
private lemma surcharge_le (B : Box) {C : ℝ} (hC : 1 ≤ C) :
    surcharge F C B + B.ell/d ≤ (3+C)*(rdLog F + log (2/B.ell)) := by
  have hl : log 2 ≤ log (2/B.ell) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ B.ell_pos).mpr (by linarith [B.ell_le]))
  have hd : (1:ℝ) ≤ d := by
    unfold OAI.NumberTheory.HeckeWeil.absDeg
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have he := div_le_self B.ell_pos.le hd
  have hr := rdLog_nonneg F
  unfold surcharge
  nlinarith [B.ell_le,Real.log_two_gt_d9]

/-- Isolate three small errors (one with nonpositive limit), allowing
the last to be multiplied by a possibly oscillating factor. -/
private lemma tiny {x y z : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto x limFilter (𝓝 0)) (hy : Tendsto y limFilter (𝓝 c))
    (hc : c ≤ 0) (hz : Tendsto z limFilter (𝓝 0)) :
    ∃ δ, (∀ i, 0 ≤ δ i) ∧ Tendsto δ limFilter (𝓝 0) ∧
      ∀ i, x i ≤ δ i ∧ ∀ r ∈ Set.Icc (0:ℝ) 2, y i + r * z i ≤ δ i := by
  refine ⟨fun i => max (x i) 0 + max (y i) 0 + 2 * max (z i) 0, fun _ => by positivity, ?_, ?_⟩
  · have h := ((hx.max (tendsto_const_nhds (x := 0))).add
      (hy.max (tendsto_const_nhds (x := 0)))).add
      ((hz.max (tendsto_const_nhds (x := 0))).const_mul 2)
    rwa [max_eq_right hc,max_self, zero_add, mul_zero, zero_add] at h
  intro i
  refine ⟨(le_max_left ..).trans ((le_add_of_nonneg_right
    (le_max_right ..)).trans (le_add_of_nonneg_right (by positivity))), ?_⟩
  rintro r ⟨hr,hr'⟩
  exact add_le_add ((le_max_left ..).trans (le_add_of_nonneg_left (le_max_right ..)))
    ((mul_le_mul_of_nonneg_left (le_max_left ..) hr).trans
      (mul_le_mul_of_nonneg_right hr' (le_max_right ..)))

variable (F) in
private lemma errors (B : Box) {C G : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G)
    (ha : Tendsto (fun i => (a i).v) limFilter (𝓝 0))
    (hg : Tendsto (fun i => log (g i).n / N i) limFilter (𝓝 0))
    (M : Modulus)
    {E H : ℕ → ℝ}
    (he : Tendsto (fun i => E i / N i) limFilter (𝓝 (B.h * B.ell)))
    (hh : Tendsto (fun i => H i / N i) limFilter (𝓝 (B.h * surcharge F C B))) :
    ∃ δ, (∀ i, 0 ≤ δ i) ∧ Tendsto δ limFilter (𝓝 0) ∧
      ∀ i,
        G*(E i + d*fee (g i) - m B i * B.ell) ≤ N i * δ i ∧
        2*G*(1 + m B i * (band (a i) B).mu * (H i + E i/d))
          + (1+3*(a i).eps) * ((a i).hi*(m B i * (band (a i) B).mu)*log (M.val i))
          ≤ N i ^ 2 * (ceiling F (coeff C * G) B (a i).eps M.width + δ i) := by
  have hu := (tendsto_m B).mul (tendsto_mu B ha)
  have hx := ((he.add ((tendsto_fee hg).const_mul d)).sub
    ((tendsto_m B).mul_const B.ell)).const_mul G
  rw [mul_zero,add_zero,sub_self,mul_zero] at hx
  let target := B.vol * (coeff C * G * B.h * (rdLog F + log (2/B.ell)))
  have hy := ((((tendsto_const_div_n 1).pow 2).add
    (hu.mul (hh.add (he.div_const d)))).const_mul (2*G)).sub_const target
  rw [zero_pow (by norm_num : 2 ≠ 0), zero_add] at hy
  have hz := (((tendsto_hi ha).mul hu).mul M.tendsto_width).sub_const (B.vol * M.width)
  rw [show 1/2 * (B.h * (2*B.dNu)) = B.vol by unfold Box.vol; ring, sub_self] at hz
  obtain ⟨δ,h0,hδ,h⟩ := tiny hx hy (by
    rw [sub_nonpos]
    convert mul_le_mul_of_nonneg_left (surcharge_le F B hC)
      (show 0 ≤ 4*G*B.h^2*B.dNu by positivity) using 1 <;> try rfl
    · ring
    · unfold target coeff Box.vol
      ring) hz
  refine ⟨δ,h0,hδ,fun i => ⟨?_, ?_⟩⟩
  · rw [← div_le_iff₀' (show 0 < N i from n_pos_real _)]
    convert (h i).1 using 1
    ring
  · rw [← div_le_iff₀' (show 0 < N i ^ 2 from pow_pos (n_pos_real _) _),
      ← sub_le_iff_le_add']
    convert (h i).2 (1+3*(a i).eps) ⟨by have := (a i).eps_pos; positivity,
      by linarith [(a i).eps_le]⟩ using 1
    unfold ceiling target N
    ring

public theorem panorama
    [PrismAPI] [WAPI] [DigitAPI] [BranchAPI] [BoxCopyAPI] [Density]
    (supply : Supplied) : Panorama := by
  obtain ⟨C,hC,hs⟩ := supply
  refine ⟨coeff C, by unfold coeff; linarith, ?_⟩
  intro K _ _ _ D μ A P law o F _ _ _ _ σ B M a g G hG fit hg ha hd
  obtain ⟨harvest,s⟩ := hs D.tripods A law
  obtain ⟨t,ht⟩ := axial s σ
  let E i := loss F (log (N i)) (band (a i) B) (m B i) + OAI.NumberTheory.HeckeWeil.absDeg F * fee (g i)
  have he : Tendsto (fun i => E i / N i) limFilter (𝓝 (B.h * B.ell)) := by
    have h := (tendsto_loss F B ha).add ((tendsto_fee hg).const_mul (OAI.NumberTheory.HeckeWeil.absDeg F))
    rw [mul_zero,add_zero] at h
    simpa only [E, add_div, mul_div_assoc] using h
  obtain ⟨δ,h0,hδ,h⟩ := errors F B hC hG ha hg M he (tendsto_overhead F B ha C t)
  refine ⟨δ,h0,hδ,?_⟩
  filter_upwards [fit, hd, narrow B ha,
    (Real.tendsto_log_atTop.comp tendsto_n_real).eventually (eventually_ge_atTop 1)] with i hf hd hb hl
  obtain ⟨y,hy,tag,ye,yh⟩ := ht _ hb (m B i) _ (M.pos i) (log (N i)) hl
  apply finite_terms o hG hf rfl hb (M.pos i) hd hy tag _ yh (h i).1 (h i).2
  unfold E
  rw [← sub_sub]
  exact sub_le_sub ye le_rfl

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Prod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Digit


@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Det.Impl

open _root_.CategoryTheory CategoryTheory Filter BSD.P3.Vol BSD.Bound
open scoped ENNReal Topology

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z W : Ban 𝕜 P}

open Ban Real MeasureTheory

/-! ## From uniform to average -/

private theorem diff_le {p : Radius.Pair} {R ε L : ℝ} (hs : Monotone p.src)
    (ht : Monotone p.tgt) (hR : 0 ≤ R)
    (h : ∀ x ∈ Set.Icc (1:ℝ) 2, ‖p.tgt (R*x) - p.src (R*x) - L‖ ≤ ε) :
    dist (p.diff R) L ≤ ε := by
  have hm : Monotone (fun x => R * x) := fun _ _ h => mul_le_mul_of_nonneg_left h hR
  have Is : IntervalIntegrable (fun x => p.src (R*x)) volume 1 2 := (hs.comp hm).intervalIntegrable
  have It : IntervalIntegrable (fun x => p.tgt (R*x)) volume 1 2 := (ht.comp hm).intervalIntegrable
  rw [dist_eq_norm, Radius.Pair.diff, avg, avg, ← intervalIntegral.integral_sub It Is,
    show L = ∫ _ in (1:ℝ)..2, L by norm_num,
    ← intervalIntegral.integral_sub (It.sub Is) intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans (by norm_num)
  rw [Set.uIoc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  exact fun x hx => h x ⟨hx.1.le,hx.2⟩

private theorem eventually_forall {ι α : Type*} {S : Set α} {F : ι → α → Prop}
    {l : Filter ι} (hS : S.Nonempty)
    (h : ∀ u : ι → α, (∀ i, u i ∈ S) → ∀ᶠ i in l, F i (u i)) :
    ∀ᶠ i in l, ∀ a ∈ S, F i a := by
  have hex (i : ι) : ∃ a ∈ S, F i a → ∀ a' ∈ S, F i a' := by
    by_contra! hc
    obtain ⟨a,ha⟩ := hS
    obtain ⟨b,hb,hb'⟩ := (hc a ha).2
    exact hb' (hc b hb).1
  choose u hu hu' using hex
  exact (h u hu).mono hu'

open Probe.RAb (Part)
open NuclearDisk

private abbrev patch (k : Z ⟶ X) := (Z.ball 1).image k.hom

private theorem tendsto_diff_of_widths {f : X ⟶ X} {K : ℕ → Ban 𝕜 P} {k : ∀ n, K n ⟶ X}
    {t : ℕ → ℝ} {L : ℝ}
    (hk : ∀ n, Qualifies f (patch (k n)))
    (hw : ∀ u : ℕ → ℝ, (∀ n, u n ∈ Set.Icc (t n) (t n + log 2)) →
      Tendsto (fun n => (ocost (k n ≫ f) (-u n)).toReal - (ocost (k n) (-u n)).toReal)
        atTop (𝓝 L)) :
    Tendsto (fun n => (widths f (patch (k n))).diff (exp (t n))) atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  suffices ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (1:ℝ) 2,
      ‖(widths f (patch (k n))).tgt (exp (t n) * x) -
        (widths f (patch (k n))).src (exp (t n) * x) - L‖ ≤ ε/2 by
    filter_upwards [this] with n hn
    obtain ⟨_,hp⟩ := (hk n).good
    exact (diff_le hp.mono_src hp.mono_tgt (exp_pos _).le hn).trans_lt (half_lt_self hε)
  refine eventually_forall ⟨1, le_rfl, by norm_num⟩ fun x hx => ?_
  let u n := log (exp (t n) * x n)
  have xpos (n) : 0 < x n := lt_of_lt_of_le zero_lt_one (hx n).1
  have hu (n) : u n ∈ Set.Icc (t n) (t n + log 2) := by
    rw [show u n = t n + log (x n) by
      simp only [u, log_mul (exp_pos _).ne' (xpos n).ne', log_exp]]
    exact ⟨le_add_of_nonneg_right (log_nonneg (hx n).1),
      add_le_add le_rfl (log_le_log (xpos n) (hx n).2)⟩
  filter_upwards [Metric.tendsto_nhds.mp (hw u hu) (ε/2) (by positivity)] with n hn
  simp only [widths, patch, ← Part.image_comp, ← Ban.comp_hom,
    μ_image_ball _ (mul_pos (exp_pos _) (xpos n))]
  exact hn.le

/-! ## Mass of padding -/

lemma ocost_contract_rank {k : Z ⟶ X} (hk : ocost k 0 = 0) (t : ℝ) :
    ocost k (-t) ≤ Z.rank * ENNReal.ofReal (1+t) := by
  have h := ocost_comp (𝟙 Z) k (-t) 0
  rw [add_zero, hk, add_zero, Category.id_comp] at h
  exact h.trans (ocost_id_shrink Z t)

lemma nuclear_of_rank {k : Z ⟶ X} (hr : Z.rank ≠ ⊤) : Nuclear k := by
  have hi : Nuclear (𝟙 Z) := by
    refine ⟨Growth.const Z.rank.toReal * (1 + Growth.id), fun s hs => ?_⟩
    simpa [max_eq_right hs, abs_of_nonneg, ENNReal.ofReal_mul, ENNReal.ofReal_toReal hr]
      using ocost_id_shrink Z s
  simpa using hi.comp k

private lemma massCost_contract_rank {k : Z ⟶ X} (hk : ocost k 0 = 0)
    {v : ℝ} (hv : 0 ≤ v) :
    massCost k v ≤ Z.rank * ENNReal.ofReal (smooth (1 + Growth.id) v) := by
  refine massCost_smooth ?_ hv
  intro s hs
  simpa [max_eq_right hs] using ocost_contract_rank hk s

private lemma massCost_desc (u : Y ⟶ X) (k : Z ⟶ X) (v : ℝ) :
    massCost (desc u k) v ≤ 2 * (massCost u v + massCost k v) := by
  unfold desc
  simpa only [massCost, ocost_fst_comp, ocost_snd_comp] using
    massCost_add (fst Y Z ≫ u) (snd Y Z ≫ k) v

open Dyad

private lemma nuc_ref {f : X ⟶ X} [IsIso f] (hf : Pivot f) : Nuclear (𝟙 X - inv f) := by
  simpa using hf.inv.nuclear.neg

private lemma massCost_pad_env {f : X ⟶ X} [IsIso f] (hf : Pivot f) (p : Envelope) :
    ∃ q : Envelope, ∀ (Z : Ban 𝕜 P) (k : Z ⟶ X), ocost k 0 = 0 →
      ∀ t, Z.rank ≤ ENNReal.ofReal (p t) →
        (massCost (desc (𝟙 X - inv f) k ≫ f) 0).toReal ≤ q t := by
  obtain ⟨v, hv, hfv⟩ := ((eventually_ge_atTop 0).and
    ((ocost_tendsto f).eventually (ge_mem_nhds zero_lt_one))).exists
  let c := (massCost (𝟙 X - inv f) v).toReal
  let d := smooth (1 + Growth.id) v
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := Growth.nonneg _ _
  refine ⟨Envelope.const 2 * (Envelope.const c + p * Envelope.const d) + Envelope.const 1, ?_⟩
  intro Z k hk t hr
  refine ENNReal.toReal_le_of_le_ofReal (Envelope.nonneg ..)
    ((massCost_comp_le_left _ _ _ v).trans ?_)
  simp only [zero_add, Envelope.add_apply, Envelope.mul_apply, Envelope.const_apply,
    abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num), abs_one, abs_of_nonneg hc, abs_of_nonneg hd]
  have hp := p.nonneg t
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hc (by positivity),
    ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal ((nuc_ref hf).massCost_ne_top v)]
  norm_num
  gcongr
  refine (massCost_desc ..).trans ?_
  gcongr
  exact (massCost_contract_rank hk hv).trans (by gcongr)

private lemma tendsto_error (q : Envelope) :
    Tendsto (fun n => 126 * q n / Radius.root (exp (2*2^n))) atTop (𝓝 0) := by
  have h := (q.tendsto (show 0 < (1:ℝ)/2 by norm_num)).const_mul 126
  have e (n : ℕ) : (2*(2:ℝ)^n)/4 = (1:ℝ)/2 * 2^n := by ring
  simpa only [exp_neg, mul_zero, Radius.root_exp, e, div_eq_mul_inv (_ * q _), mul_assoc] using h

/-- A representative padded-width formula identifies D. -/
theorem D_of_widths {f : X ⟶ X} [IsIso f] (hf : Pivot f)
    (p : Envelope) {K : ℕ → Ban 𝕜 P} {k : ∀ n, K n ⟶ X} {L : ℝ}
    (hr : ∀ n, (K n).rank ≤ ENNReal.ofReal (p n))
    (hk : ∀ n, ocost (k n) 0 = 0)
    (hw : ∀ u : ℕ → ℝ, (∀ n, u n ∈ Set.Icc (2*2^n) (2*2^n + log 2)) →
      Tendsto (fun n => (ocost (desc (𝟙 X - inv f) (k n) ≫ f) (-u n)).toReal
        - (ocost (desc (𝟙 X - inv f) (k n)) (-u n)).toReal)
        atTop (𝓝 L)) :
    D f = (L : EReal) := by
  have ha (n) : Qualifies f (patch (desc (𝟙 X - inv f) (k n))) := by
    unfold patch
    refine Qualifies.of_le ((image_ball_nuclearDisk _).mpr
      (((nuc_ref hf).precomp _).add
        ((nuclear_of_rank (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hr n))).precomp _))) ?_
    let d := desc (𝟙 X - inv f) (k n)
    have hd : inl X (K n) ≫ d = 𝟙 X - inv f := inl_desc ..
    change canonicalTest f ≤ ((X.prod (K n)).ball 1).image d.hom
    rw [canonicalTest, ← hd, Ban.comp_hom, Part.image_comp]
    refine Part.image_mono _ (Part.image_le_iff.mpr ?_)
    exact fun _ _ hx => ⟨hx, ((K n).ball 1).zero⟩
  obtain ⟨q,hq⟩ := massCost_pad_env hf p
  suffices |(D f).toReal - L| ≤ 0 from
    (coe_toReal_D f).symm.trans (congrArg _ (sub_eq_zero.mp (by simpa using this)))
  have hl := tendsto_diff_of_widths ha hw
  refine le_of_tendsto_of_tendsto (hl.const_sub _).abs (tendsto_error q) (.of_forall fun n => ?_)
  have hn : 0 ≤ 2*(2:ℝ)^n := by positivity
  refine ((ha n).mass_error hf (desc _ (k n) ≫ f)
    (by rw [patch, Ban.comp_hom, Part.image_comp]) (one_le_exp hn)).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hq _ _ (hk n) _ (hr n)) (by norm_num)) (Radius.root_nonneg _)

end BSD.P3.Det.Impl
namespace BSD.P3.Det.Impl

open _root_.CategoryTheory CategoryTheory Filter BSD.P3.Vol BSD.Bound
open scoped ENNReal Topology

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z W : Ban 𝕜 P}

open Dyad Ban

private lemma transfer (f g : X ⟶ Y) (t : ℝ) :
    ocost f (t+1) ≤ ocost g t + ocost (f-g) t := by
  have h : Real.exp t + Real.exp t ≤ Real.exp (t+1) := by
    rw [Real.exp_add, ← mul_two]
    gcongr
    linarith [Real.add_one_le_exp 1]
  simpa using ocost_add g (f-g) h

theorem ocost_poly
    {ι : Type*} {X Y : ι → Ban 𝕜 P} {f : ∀ i, X i ⟶ Y i} (hf : Rapid f) :
    ∃ p : Growth, ∀ i t, 0 ≤ t → ocost (f i) (-t) ≤ ENNReal.ofReal (p t) := by
  obtain ⟨p,c,hc,happrox⟩ := hf.approximation
  obtain ⟨v,hv,hv'⟩ := hf.tight.real.exists_one
  let d := Growth.const c.toReal
  have hd (t : ℝ) : ENNReal.ofReal (d t) = c := by simp [d,hc]
  refine ⟨(1 + d + p.comp (Growth.id+1) *
      (1 + (Growth.const v + 1 + (Growth.id+1)))) + d, fun i t ht => ?_⟩
  obtain ⟨Z,a,b,hz,he⟩ := happrox i (t+1) (by linarith)
  have hr := (rk_comp_le_left a b).trans ((rk_le a).trans hz)
  have hc' : ocost (a ≫ b) (v+1) ≤ 1 + c := by
    refine (transfer _ _ _).trans (add_le_add (hv' i) ?_)
    rw [← neg_sub, ocost_neg]
    exact (ocost_mono _ (by linarith)).trans he
  simp only [Growth.add_apply, Growth.mul_apply, Growth.comp_apply,
    Growth.one_apply,Growth.id_apply,Growth.const_apply,max_eq_right ht,abs_of_nonneg hv]
  have hdt := d.nonneg t
  have hp := p.nonneg (t+1)
  rw [ENNReal.ofReal_add (by positivity) hdt, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add zero_le_one hdt, ENNReal.ofReal_one, hd, ENNReal.ofReal_mul hp,
    ← ocost_real, show -t = -(t+1)+1 by ring]
  refine (transfer _ _ _).trans (add_le_add ((ocost_shrink _ _ (v+1+(t+1))).trans ?_) he)
  rw [show -(t+1)+(v+1+(t+1)) = v+1 by ring]
  exact add_le_add hc' (by gcongr)

theorem L_eq_D_trim {f : X ⟶ X} [IsIso f] (hf : Trim (f - 𝟙 X)) (hp : Pivot f) :
    (L f : EReal) = D f := by
  rw [← D_real, ← L_real]
  replace hf : Trim (f.real - 𝟙 X.real) := by simpa using hf.real
  obtain ⟨p,K,k,hr,hk,hw⟩ := L_comparison hf
  have hrp : Pivot f.real := by
    unfold Pivot Nuclear
    change ∃ q : Growth, ∀ s, 0 ≤ s → ocost (f - 𝟙 X).real (-s) ≤ ENNReal.ofReal (q s)
    simp only [ocost_real]
    exact hp
  exact (D_of_widths hrp p hr hk hw).symm

theorem L_eq_D {f : X ⟶ X} [IsIso f] (hf : Fast (f - 𝟙 X)) :
    (L f : EReal) = D f := by
  obtain ⟨q,hq⟩ := ocost_poly hf
  exact L_eq_D_trim hf.tame ⟨q,hq ()⟩

end BSD.P3.Det.Impl

end OAI.NumberTheory.BirchSwinnertonDyer

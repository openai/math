module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.BandData
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Ribbon.Channel
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Band.Extraction
import OAI.Analysis.Calculus.JetBounds.Taylor
import Mathlib.Analysis.Normed.Operator.Prod


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.LayerGeneration

open VortexLayer Spec Filter Metric Set Purify.Counting
open scoped Topology Real FastVector

namespace Ribbon

/-! ## Extension and evaluation

We obtain global `Spec.Vert` bounds from cylinder-wide `Ribbon`
bounds (`extend_vert`) by horizontal windowing. A vertical cutoff
then gives the extension theorem for data in a box.
For substitution, we cut off and extend the **evaluator** separately
before evaluating on the extension.
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {p : TierBudgets} {w v : Weight} {q i : ℕ} {A d : ℝ}
variable {X : R2} {x : R3}

lemma extend_eq {f : R3 → E} (hx : dist (hor x) X ≤ 3) :
    extend X f x = f x := by rw [extend, window_eq _ hx, slice, put_hor]

@[expose] public def Smooth (q : ℕ) (f : R3 → E) :=
  ∀ Y, ContDiff ℝ q (fun t => f (put Y t))

lemma extend_vert [CompleteSpace E] (h : Beam p 1) (hw : Regular p w)
    {f : R3 → E} (hf : ∀ z Y, dist X Y ≤ 6 → Ribbon w q d f (put Y z) A) :
    Smooth q (extend X f) ∧ (Vert w d q).Bounds (extend X f) (p.tierBudget 157000 * A) := by
  have hs : Smooth q (extend X f) := fun Y =>
    contDiff_iff_contDiffAt.mpr fun z =>
      extend_cd (fun y hy => (hf z y hy).smooth _ (by simp [disc])) Y
  refine ⟨hs, (vert_iter hs).mpr fun i hi z => ?_⟩
  change (Hor w).Bounds (verticalRow d (extend X f) i z) _
  rw [extend_row]
  exact stencil_bound h hw (near_row (hf z) hi)

variable {B : ℝ}

private lemma cutoff_ribbon (hd : d ∈ Ioc (0 : ℝ) B) (z : ℝ) :
    Ribbon w q d (fun y => cutBall z (B*3) (B*4) (y 2)) x
      (36 * (q.factorial : ℝ)^2 * 8192^q) := by
  have hb := hd.1.trans_le hd.2
  have hj : JetBoundAt q 2 (d/8192) (cutBall z (B*3) (B*4)) (x 2) 36 :=
    (jetAt_cutBall (by positivity) (by linarith)).shrink (by linarith [hd.2])
  refine ⟨fun _ _ => hj.smooth, fun i hi => ?_⟩
  unfold verticalRow
  simp only [put_2]
  refine ((Purify.sheet ..).const _).mono ?_
  have high := hj.one_of_two.scale (show 1 ≤ (8192 : ℝ) by norm_num)
  rw [show 8192 * (d / 8192) = d by ring] at high
  exact (row_term hd.1 high hi).trans_eq (by ring)

/-- Fill in a local field globally, paying a small factor. -/
public lemma Budget.fill [CompleteSpace E] (hr : Budget p q)
    (hw : Regular p w) (hd : d ∈ Ioc (0 : ℝ) B) {f : R3 → E}
    (hf : RibbonOn w q d f (box x B 12) A) :
    ∃ g, EqOn g f (box x B 3) ∧ Smooth q g ∧ (Vert w d q).Bounds g (p.tierBudget 172000 * A) := by
  have hb := hd.1.trans_le hd.2
  have hA := (hf x (center_mem_box.mpr (by norm_num))).nonneg
  let g (y : R3) := cutBall (x 2) (B*3) (B*4) (y 2) • f y
  have hgap : B * 3 < B * 4 := by gcongr; norm_num
  have band (z Y) (hy : dist (hor x) Y ≤ 6) :
      Ribbon w q d g (put Y z) (p.tierBudget 0 * A) := by
    by_cases hz : dist z (x 2) ≤ B*4
    · refine ((cutoff_ribbon hd (x 2)).bilin (hf _ (tube hb hy hz))
        (ContinuousLinearMap.lsmul ℝ ℝ (E := E))).mono ?_
      apply mul_le_mul_of_nonneg_right _ hA
      apply le_trans _ hr.cutoff
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.opNorm_lsmul_le ..)

    · have hi := mul_nonneg (p.pos 0).le hA
      refine ((const (0 : E)).mono ((norm_zero ..).le.trans hi)).congr_vertical fun X _ => ?_
      rw [put_2]
      filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem
        (show z ∉ closedBall _ _ from hz)] with t ht
      change ¬ dist t (x 2) ≤ B * 4 at ht
      simp only [g, put_2, cutBall_zero (by positivity) hgap (lt_of_not_ge ht).le, zero_smul]
  obtain ⟨hs, hg⟩ := extend_vert hr.window hw band
  refine ⟨_, ?_, hs, hg.mono (by payfund [hA])⟩
  intro y hy
  rw [extend_eq (by rw [dist_eq_norm, ← map_sub]; exact hor_le_of_mem_box hy)]
  dsimp only [g]
  have hz : dist (y 2) (x 2) ≤ B * 3 := vert_le_of_mem_box hb hy
  rw [cutBall_one hgap hz, one_smul]

/-- The substituted field is still smooth along every vertical line. -/
private lemma smooth_eval {K : ℝ} {J : R3 → E → F} (hd : 0 < d)
    (h : EvalData 2 K d J A) {g : R3 → E}
    (hs : Smooth q g) (hg : ∀ y, ‖g y‖ < K⁻¹) :
    Smooth q (fun y => J y (g y)) := by
  intro Y
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  let y := put Y t
  let r (z : ℝ) := (vertScale d⁻¹ (put Y z - y), g (put Y z) - g y)
  have hr : ContDiffAt ℝ q r t :=
    ((vertScale d⁻¹).contDiff.comp
      ((contDiff_put.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const)).contDiffAt.prodMk
      ((hs Y).sub contDiff_const).contDiffAt
  have hj := (h.jet q y _ (hg y)).smooth
  rw [show (0:R3 × E) = r t by simp [r, y]; rfl] at hj
  simpa only [Function.comp_def, r, vertScale_cancel_inv hd.ne', add_sub_cancel]
    using hj.comp t hr

/-- Substitute a small field into a Gevrey evaluator. -/
public lemma Budget.eval [CompleteSpace E] [CompleteSpace F] (hr : Budget p q)
    {J : R3 → E → F} {f : R3 → E}
    (hw : Regular p w) (hd : 0 < d)
    (hj : ∀ y ∈ box x d 16, ∀ z, ‖z‖ ≤ 1 → ∀ k, JetBoundAt k 2 (p.tierBudget 152000)⁻¹
      (fun h : R3 × E => J (y + vertScale d h.1) (z + h.2)) 0 A)
    (hf : RibbonOn w q d f (box x d 16) (p.tierBudget 179000)⁻¹) :
    Ribbon w q d (fun y => J y (f y)) x (p.tierBudget 172000 * A) := by
  have hA := (hj _ (center_mem_box.mpr (by norm_num)) 0 (by simp) 0).nonneg
  obtain ⟨g, heq, hs, hg⟩ := hr.fill hw (right_mem_Ioc.mpr hd)
    (fun y hy => hf y (box_mono (by norm_num) hy))
  -- Extend the evaluator.
  let j y z := bcut x d 3 5 y • J y z
  let T y z := j (represent x y) z
  have hT : EvalData 2 (p.tierBudget 152000) d T (36*A) := by
    refine ⟨fun z _ => (hPer_represent x).post (fun y => j y z), fun k y z hz => ?_⟩
    have supp z : ∀ t ∉ box x d 5, j t z = 0 := fun t ht => by
      unfold j
      rw [bcut_zero (by norm_num) (by norm_num) ht, zero_smul]

    refine jet_represent_joint (by norm_num) (.of_forall supp) (by positivity)
      (fun t ht => JetBoundAt.smul ?_ (hj t (box_mono (by norm_num) ht) z
        (hz.le.trans (by payfund [])) k)) y
    refine (jet_bcut (w := x) (x := t) (a := 3) (b := 5)
      (by norm_num) (by norm_num) hd.le le_rfl k).precomp (z := 0) (ContinuousLinearMap.fst ℝ R3 E) ?_
    norm_num
    payfund [ContinuousLinearMap.norm_fst_le ℝ R3 E]
  -- Evaluate globally, then restrict.
  obtain ⟨C, hc, hC⟩ := hr.evaluator
  have hp := pow_pos (p.pos 152000) C
  have sep : EvalSep C w (p.tierBudget 152000) :=
    ⟨by payfund [], hw.cap.trans (by payfund []),
      hw.allows.mono (hC.trans (by payfund []))⟩
  refine (of_vert ((hc.base sep hd hT
    (hg.mono (by payfund [hp, hC]))).mono (by payfund [hp, hC, hA]))
    (smooth_eval hd hT hs (fun y => (hg.norm_le y).trans_lt (by payfund [])))).congr_box (B := d)
    (show 1 < (3 : ℝ) by norm_num) (fun y hy => ?_)
  dsimp only [T, j]
  rw [heq hy, represent_eq hy (by norm_num), bcut_one (by norm_num) hy, one_smul]

end

/-! ## Extraction

Same projection and interpolation as for the standalone bounds.
Here we have horizontal windowing directly from the localized gauge;
we need jet estimates only on a slightly enlarged cylinder.
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E] {p : TierBudgets} {P : Plan}
  {q k : ℕ} {Λ : Carriers} {A K : ℝ}

/-- With a cheap global presentation in all patches of interest,
read off finite waves (here `g` is the field to analyze locally
on `P.core`; we need the global information only on `f`). -/
public lemma Budget.extract (hc : Budget p q)
    {f g : R3 → E}
    (hd : 0 < P.d p) (hk : 2*k ≤ q) (hA : 1 ≤ A) (hK : K ∈ Icc p.reg p.loose)
    (hper : ZPer P.T.per f)
    (hj : DJetOn q (P.d p) f univ (K / p.tierBudget 172000))
    (hr : ∀ b : Bool, ∃ w, Windows p Λ b A w ∧
      ∀ y, (b = true → ∃ z ∈ P.B, dist (hor y) (hor z) ≤ 6) →
        Ribbon w q (P.d p) f y (K / p.tierBudget 172000))
    (he : ∀ x ∈ P.core, g =ᶠ[𝓝 x] f) :
    Bands p P Λ k A K g := by
  classical
  intro X
  let b := decide (cylinder X ⊆ P.B)
  obtain ⟨w, hw, ribbon⟩ := hr b
  have data (z Y) (hy : dist X Y ≤ 6) :=
    ribbon (put Y z) (fun hb => ⟨put X z,
      (of_decide_eq_true hb : cylinder X ⊆ P.B) (by change dist _ _ ≤ _; simp),
      by rwa [hor_put, hor_put, dist_comm]⟩)
  obtain ⟨hs, hg⟩ := extend_vert hc.window hw.toRegular data
  let u := extend X f
  have hdeg : (10*w.size)^q ≤ p.tierBudget 171500 :=
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) w.size_pos.le)
      (show _ ≤ p.tierBudget 171100 by payfund [hw.size, w.size_pos]) q).trans hc.degree
  have hk' : k ≤ q := by omega
  choose! center hc₁ hc₂ hc₃ hc₄ using hw.window
  refine ⟨w.low, center, Band.tab w u, w.card_le_size.trans (hw.size.trans (by payfund [])),
    (fun i hi => ⟨hc₁ i hi, hc₃ i hi⟩),
    (fun hX i hi => hc₂ i hi (decide_eq_true hX)), ?_, ?_, ?_⟩
  · intro i _ z
    have eq : slice u (z + P.T.per) = slice u z := by
      ext Y
      simp only [u, slice, extend_put]
      rw [put_add_right, hper _]
    rw [Band.tab, Band.tab, eq]
  · intro i hi z _
    have H := pow_pos (zero_lt_one.trans_le hA) (Λ.probe (center i)).natAbs
    refine ((Band.coeff hg hs hd hi H (hc₄ i hi) z trivial).order hk').weaken ?_
    rw [Function.comp_apply, Band.rate]
    have hkcost := (Band.moment hi hk').trans hdeg
    payfund [hkcost, hc.num, hK.1, H, pow_pos (show 0 < 1+‖i‖ by positivity) k]

  · rw [Band.synth]
    intro x hx
    let s := {y | dist (hor y) X ≤ 3}
    have inside y (hy : ‖y‖ ≤ 0.1) : x + vertScale (P.d p) y ∈ s := by
      have hx' : dist (hor x) X ≤ 1 := hx.2
      change dist (hor _) X ≤ 3
      rw [map_add, hor_vertScale]
      apply (dist_triangle _ (hor x) X).trans
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (add_le_add ((norm_hor_le _).trans hy) hx').trans (by norm_num)
    have fast y (hy : y ∈ s) :
        ‖f y - lowpass w u y‖ ≤
          w.size * Real.exp (-w.cap) * (p.tierBudget 157000 * (K / p.tierBudget 172000)) := by
      rw [← extend_eq (f := f) hy]
      exact hg.vert_residual y
    have high := (hj.subset (t := s) (subset_univ _)).sub
      (fun y _ => hg.vert_lowpass.dJet (low_lowpass ..) (lowpass_contDiff w hs) y)
    have bound := (high.order hk).interp_at fast inside
    refine (bound.congr (EventuallyEq.sub (he x hx.1) .rfl)).weaken ?_
    payfund [hc.tail k hk', one_le_dInterpCost k, hw.size, w.size_pos, hK.1, hK.2,
      hdeg, pow_pos (mul_pos (by norm_num : (0 : ℝ)<10) w.size_pos) q,
      p.bond_eq 141000, lin% hw.large]

end

/-!
## Fee schedule

All eight weights read off the *same* high-cost carrier windows.
We scale their prices linearly in the requested probe exponent,
then cap, independently prescribing the caps.
-/

private def aux (p : TierBudgets) : Param where
  G := p.tierBudget 150000 ^ (0.05 : ℝ)
  κ := p.κ
  P := p.P
  Rf := p.Rf
  S := p.Rs
  V := p.V
  A := p.Λ ^ (1e36 : ℝ)
  two_G := by payfund []
  G_κ := by payfund []
  κ_P := by payfund []
  P_Rf := by payfund []
  one_A := by payfund []
  Rf_S := by payfund []
  two_V := by payfund []
  S_Vpow := by payfund []

variable {p : TierBudgets} {Λ : Carriers} {quiet : Bool} {w : Weight}

private lemma length : (aux p).length = p.rows := by
  unfold Param.length TierBudgets.rows
  change ⌈((p.tierBudget 150000) ^ (0.05 : ℝ)) ^ (20 : ℝ)⌉₊ = _
  rw [← Real.rpow_mul (p.pos _).le, show (0.05 : ℝ) * 20 = 1 by norm_num, Real.rpow_one]

/-- Weight on offer at cap tier `i`, paying probe exponent `e`. -/
private structure Offer (p : TierBudgets) (Λ : Carriers) (quiet : Bool)
    (w : Weight) (i : ℕ) (e : ℝ) where
  v : Weight
  cost (k) : v.cost k = min (e / 1e36 * w.cost k) (p.tierBudget i)
  cap : v.cap = p.tierBudget i
  window : Windows p Λ quiet (p.Λ ^ e) v
  base (a) : a ∈ Λ.base → (quiet = true → a = 0) →
    ∀ j, ‖perFreq 16 j - a • unitVec 0‖ ≤ 2 →
      Real.exp (v.cost (perFreq 16 j)) ≤ 100 * (p.Λ ^ e) ^ (Λ.probe a).natAbs

private lemma gap {i j : ℕ} (h : i < j) {d : ℝ} (hd : 1e-38 ≤ d) :
    p.tierBudget i ≤ d * p.tierBudget j := by
  have hh : (p.tierBudget i) ^ (1e30 : ℝ) ≤ p.tierBudget j := p.guaranty.steep h
  payfund [hd, hh]

private lemma Offer.discount {i j : ℕ} {e e' d : ℝ}
    (x : Offer p Λ quiet w i e) (y : Offer p Λ quiet w j e')
    (h : j < i) (hd : 1e-38 ≤ d) (he : e' ≤ d * e) : Discount x.v y.v d where
  cost k := by
    rw [x.cost, y.cost, mul_min_of_nonneg _ _ (le_trans (by norm_num) hd)]
    apply min_le_min _ (gap h hd)
    rw [← mul_assoc, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (by norm_num))
      (w.cost_nonneg _)
  cap := by rw [x.cap, y.cap]; exact gap h hd

private lemma offer (h : Matches (aux p) Λ quiet w)
    (i : ℕ) (e : ℝ) (hi : 141000 ≤ i ∧ i ≤ 149900) (he : 0.4 ≤ e ∧ e ≤ 1e36) :
    Nonempty (Offer p Λ quiet w i e) := by
  let c := e / 1e36
  have hc₀ : 1e-38 ≤ c := by dsimp [c]; linarith [he.1]
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) hc₀
  have hc₁ : c ≤ 1 := (div_le_one (by norm_num)).mpr he.2
  have pay (n : ℕ) : (p.Λ ^ e) ^ n = ((aux p).A ^ n) ^ c := by
    change _ = ((p.Λ ^ (1e36 : ℝ)) ^ n) ^ c
    have hΛ₀ := (p.pos 200000).le
    rw [← Real.rpow_mul_natCast hΛ₀, ← Real.rpow_mul_natCast hΛ₀, ← Real.rpow_mul hΛ₀]
    exact congrArg (p.Λ ^ ·) (by dsimp [c]; ring)
  let u := scale w c hc
  have cap : p.tierBudget i ≤ u.cap := by
    change _ ≤ c * w.cap
    apply (gap (show i < 149901 from Nat.lt_succ_of_le hi.2) hc₀).trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [h.cap]
    change _ ≤ (p.tierBudget 150000 ^ (0.05 : ℝ)) ^ (10 : ℝ)
    payfund []
  obtain ⟨v, hv, hcap⟩ := u.clip _ (p.pos i).le cap
  have le (k) : v.cost k ≤ c * w.cost k :=
    (hv.cost k).trans_le (min_le_left ..)
  have mem {k} (hk : k ∈ v.low) : k ∈ w.low := (hv.mem hk).1
  refine ⟨⟨v, fun k => hcap ▸ hv.cost k, hcap, ?_, ?_⟩⟩
  · refine {
      cap := hcap.trans_le (cashMono p hi.2)
      large := hcap.symm ▸ cashMono p hi.1
      lattice := fun hk => h.lattice (mem hk)
      size := ?_
      allows := ?_
      window := ?_
    }
    · intro j hj
      exact (le _).trans ((mul_le_of_le_one_left (w.cost_nonneg _) hc₁).trans
        (h.allows j (hj.trans (by change _ ≤ p.κ ^ (0.985 : ℝ); payfund []))))
    · exact hv.size.trans (h.size.trans (by change p.P ^ 100 ≤ _; payfund []))
    · intro k hk
      obtain ⟨a, ha, hq, hk', hp⟩ := h.center (mem hk)
      refine ⟨a, by rwa [← length], hq, ?_, ?_⟩
      · rwa [show !₂[a, 0] = a • unitVec 0 by ext j; fin_cases j <;> simp [unitVec],
          show (0.990 : ℝ) = 0.99 by norm_num]
      · rw [pay, (hv.mem hk).2]
        change _ ≤ Real.exp (c * w.cost k)
        rw [mul_comm, Real.exp_mul]
        exact Real.rpow_le_rpow (pow_nonneg (aux p).A_pos.le _) hp hc.le

  · intro a ha hq j hj
    rw [pay]
    refine (Real.exp_le_exp.mpr (le _)).trans ?_
    rw [mul_comm, Real.exp_mul]
    apply (Real.rpow_le_rpow (Real.exp_pos _).le (h.carrier ha hq hj) hc.le).trans
    rw [Real.mul_rpow (by norm_num) (pow_nonneg (aux p).A_pos.le _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hc₁)
      (Real.rpow_nonneg (pow_nonneg (aux p).A_pos.le _) _)

/-- A fee schedule for any palette and quiet-bit. -/
public theorem fees (hΛ : Palette p Λ) (quiet : Bool) :
    Nonempty (Fees p Λ quiet) := by
  have hκ : 2 ^ 200 * (aux p).G ^ 40 ≤ (aux p).κ ^ (0.001 : ℝ) := by
    change 2 ^ 200 * (p.tierBudget 150000 ^ (0.05 : ℝ)) ^ 40 ≤ p.κ ^ (0.001 : ℝ)
    payfund []
  obtain ⟨w, h⟩ := exists_matches (Λ := Λ) hκ (by rw [length]; exact hΛ) quiet
  obtain ⟨release⟩ := offer h 149900 1e36 (by decide) (by norm_num)
  obtain ⟨fast⟩ := offer h 149000 1e35 (by decide) (by norm_num)
  obtain ⟨early⟩ := offer h 148000 1e35 (by decide) (by norm_num)
  obtain ⟨after⟩ := offer h 147500 1e35 (by decide) (by norm_num)
  obtain ⟨late⟩ := offer h 147000 0.5 (by decide) (by norm_num)
  obtain ⟨endpt⟩ := offer h 144000 0.5 (by decide) (by norm_num)
  obtain ⟨first⟩ := offer h 143000 0.45 (by decide) (by norm_num)
  obtain ⟨second⟩ := offer h 142000 0.4 (by decide) (by norm_num)
  refine ⟨{
    release := release.v
    fast := fast.v
    early := early.v
    after := after.v
    late := late.v
    endpt := endpt.v
    first := first.v
    second := second.v
    release_reg := release.window.toRegular
    fast_reg := fast.window.toRegular
    early_reg := early.window.toRegular
    after_reg := after.window.toRegular
    late_reg := late.window.toRegular
    first_reg := first.window.toRegular
    fast_cap := fast.cap
    early_cap := early.cap
    after_cap := after.cap
    late_cap := late.cap
    endpt_cap := endpt.cap
    to_fast := release.discount fast (by decide) (by norm_num) (by norm_num)
    to_early := fast.discount early (by decide) (by norm_num) (by norm_num)
    to_after := early.discount after (by decide) (by norm_num) (by norm_num)
    to_late := after.discount late (by decide) (by norm_num) (by norm_num)
    to_endpt := late.discount endpt (by decide) (by norm_num) (by norm_num)
    to_first := endpt.discount first (by decide) (by norm_num) (by norm_num)
    to_second := first.discount second (by decide) (by norm_num) (by norm_num)
    unit := endpt.window
    cheap := second.window
    late_cost := late.base
    release_cost := ?_
  }⟩
  intro a ha hq j hj
  apply (release.base a ha hq j hj).trans
  have hn : (Λ.probe a).natAbs ≤ 1 := by have := abs_le.mp (hΛ.probe_base ha); omega
  have hm : (p.Λ ^ (1e36 : ℝ)) ^ (Λ.probe a).natAbs ≤ p.Λ ^ (1e36 : ℝ) :=
    (pow_le_pow_right₀ (aux p).one_A hn).trans_eq (pow_one _)
  apply (mul_le_mul_of_nonneg_left hm (by norm_num)).trans
  payfund [p.pos 200001]

end Ribbon

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes

module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.BandData
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.EvalLift
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Price
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Extracting bands and their comparisons

We cut off and wrap `f` horizontally. For the approximants in the
local hypothesis `HH` (chosen separately at each height), wrapping only
acts on the cutoff, which we can control by spectral evaluation.
We obtain a gauge bound on the wrapped field itself with clipped weight.
To allow `eps 4` errors we clip the weight at `G^3`. Project by the
finite sampling projector, getting tiny residuals and fully weighted
coefficients. To estimate coefficient differences, interpolate with
the sup-norm estimate before projection. This gives both a comparison
gain and a slightly reduced weight. Interpolation also upgrades the
tiny residual estimate to jets.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.VortexLayer.Spec.Band
open Filter Analysis.AsymptoticField
open scoped Topology FastVector Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : R3 → E} {X k : R2} {x : R3} {d M A B : ℝ} {q h : ℕ}
variable {w v : Weight}

/-! ## The coefficient filters -/

@[expose] public def tab (w : Weight) (f : R3 → E) : WaveTable E :=
  fun k z => (w.testCoeff k 0 (slice f z), w.testCoeff k (π / 2) (slice f z))

public theorem synth (w : Weight) (f : R3 → E) :
    (tab w f).synth w.low = lowpass w f := by
  funext x
  simp [tab, WaveTable.synth, lowpass, project, Weight.mode, wave]

theorem tab_bound (w : Weight) (hf : ∀ x, ‖f x - g x‖ ≤ A) (hk : k ∈ w.low) (z : ℝ) :
    ‖(tab w f - tab w g) k z‖ ≤ A := by
  rw [Prod.norm_def]
  simp only [tab, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
  have h (φ) := (Channel.coeff k hk φ).distance (f := slice f z)
    (g := slice g z) (fun _ => hf _)
  exact max_le (h _) (h _)

@[expose] public def rate (q : ℕ) (A : ℝ) := 2 * (q + 1 : ℝ) * A

/-- Frequency moment retained to cheaply differentiate the synthesis. -/
public theorem moment (hk : k ∈ w.low) (hq : h ≤ q) :
    (1 + ‖k‖) ^ h ≤ (10 * w.size) ^ q := by
  have : 1 + ‖k‖ ≤ 10 * w.size := by pay [Weight.norm_le_size hk, w.one_le_size]
  exact (pow_le_pow_left₀ (by positivity) this h).trans
    (pow_le_pow_right₀ (by pay [w.one_le_size]) hq)

public theorem coeff (hf : (Vert w d q).Bounds f A)
    (hs : ∀ X, ContDiff ℝ q (fun t => f (put X t))) (hd : 0 < d)
    (hk : k ∈ w.low) (hB : 0 < B) (hle : B ≤ Real.exp (w.cost k)) :
    JetBoundOn q 1 d (tab w f k) Set.univ (rate q A / B) := by
  intro z _
  have h (φ z) := (Channel.coeff k hk φ).high hf hd hs z
  simp only [Channel.cost] at h
  refine ((h 0 z).prodMk (h (π / 2) z)).weaken ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc, Real.exp_neg, ← div_eq_mul_inv]
  have := hf.nonneg
  exact div_le_div_of_nonneg_left (by positivity) hB hle

/-! ## Localization in the horizontal plane -/

def χ (X : R2) (x : R3) : ℝ :=
  bcut (put X 0) 0 (5 / 4) (3 / 2) x

def rep (X : R2) := represent (put X 0)

def χp (X : R2) (x : R3) := χ X (rep X x)

def loc (X : R2) (f : R3 → E) (x : R3) : E := χp X x • f (rep X x)

theorem cyl (X : R2) (r : ℝ) : cylinder X r = box (put X 0) 0 r := by
  simp [cylinder, box, vertScale_apply]

theorem loc_eq (f : R3 → E) (hx : x ∈ cylinder X 1) : loc X f =ᶠ[𝓝 x] f := by
  rw [cyl] at hx
  filter_upwards [box_nhds hx (by norm_num : (1 : ℝ) < 5 / 4)] with y hy
  rw [loc, χp, rep, represent_eq hy (by norm_num), χ, bcut_one (by norm_num) hy, one_smul]

theorem loc_sub (X : R2) (f g : R3 → E) (x : R3) :
    loc X (fun y => f y - g y) x = loc X f x - loc X g x :=
  smul_sub ..

theorem χ_zero (h : x ∉ box (put X 0) 0 (3 / 2)) : χ X x = 0 :=
  bcut_zero (by norm_num) (by norm_num) h

theorem loc_le (hM : 0 ≤ M) (hf : ∀ y ∈ cylinder X (3 / 2), ‖f y‖ ≤ M) (x : R3) :
    ‖loc X f x‖ ≤ M := by
  rw [cyl] at hf
  rw [loc, χp]
  by_cases h : rep X x ∈ box (put X 0) 0 (3 / 2)
  · rw [norm_smul, χ, Real.norm_of_nonneg bcut_nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) bcut_le_one).trans (hf _ h)
  · rw [χ_zero h, zero_smul, norm_zero]
    exact hM

theorem jetχ : JetBoundAt q 2 32768⁻¹ (fun y => χ X (x + vertScale d y)) 0 36 := by
  simp only [χ, bcut, inv_zero, map_add, vertScale_comp_apply, zero_mul]
  rw [show (32768 : ℝ)⁻¹ = (3 / 2 - 5 / 4) / 8192 by norm_num]
  apply (jetAt_cutBall (by norm_num) (by norm_num)).pull
  exact mul_le_of_le_one_left (by norm_num) ((norm_vertScale_le 0).trans (by norm_num))

theorem jetχp : JetBoundAt q 2 32768⁻¹ (fun y => χp X (x + vertScale d y)) 0 36 :=
  jet_represent (by norm_num) (fun _ h => χ_zero h) (by norm_num) (fun _ _ => jetχ) x

def J (q : ℕ) : ℝ := 32768 ^ q * (q.factorial * 36)

theorem J_nonneg (q : ℕ) : 0 ≤ J q := by unfold J; positivity

theorem djetχ : DJetAt q d (χ X) x (J q) :=
  (jetχ.one_of_two.scale (by norm_num)).shrink (by norm_num)

theorem loc_djet (hM : 0 ≤ M)
    (hf : ∀ y ∈ cylinder X (3 / 2), y 2 = x 2 → DJetAt q d f y M) :
    DJetAt q d (loc X f) x (J q * M) := by
  rw [cyl] at hf
  let g (y : R3) := χ X y • f y
  have hz (y : R3) (hy : y ∉ box (put X 0) 0 (3 / 2)) : g y = 0 := by
    unfold g
    rw [χ_zero hy, zero_smul]
  refine JetBoundAt.congr ?_ (eventually_represent_add (by norm_num)
    x (tendsto_vertScale_zero d) (f := fun _ => g) (.of_forall fun _ => hz))
  change DJetAt q d g (rep X x) _
  by_cases h : rep X x ∈ box (put X 0) 0 (3 / 2)
  · exact JetBoundAt.smul djetχ (hf _ h rfl)
  · have h0 : DJetAt q d (fun _ => (0 : E)) (rep X x) 0 := JetBoundAt.zero
    exact (h0.congr ((isClosed_box.isOpen_compl.eventually_mem h).mono hz)).weaken
      (mul_nonneg (J_nonneg q) hM)

theorem loc_per (X : R2) (hf : HPer 16 f) :
    loc X f = fun x => χp X x • f x := by
  funext x; rw [loc, rep, hf.represent]

theorem χp_smooth (q : ℕ) (X : R2) : ContDiff ℝ q (χp X) :=
  contDiff_represent (by norm_num) (fun _ h => χ_zero h)
    (contDiff_bcut.of_le (by exact_mod_cast le_top))

theorem χp_vert {C : ℕ} (hc : EvalCriterion 2 q C) {K : ℝ}
    (he : EvalSep C w K) (hK : 32768 ≤ K) (hd : 0 < d) (X : R2) :
    (Vert w d q).Bounds (χp X) (K ^ C * 36) :=
  hc.vert he hd ((hPer_represent _).post (χ X))
    (fun _ _ => jetχp.shrink (inv_anti₀ (by norm_num) hK))

/-! ### The coefficient filters in horizontal space -/

def reader (v : Weight) (X : R2) : Analyzer X where
  ι := v.quad.Index
  point i := hor (rep X (put (v.quad.pt i) 0))
  weight k b i := wave k (if b then π / 2 else 0) (v.quad.pt i) *
    χp X (put (v.quad.pt i) 0)
  bound k b i := by
    rw [abs_mul, χp, χ, abs_of_nonneg bcut_nonneg]
    exact ProductBound.le_one (Real.abs_cos_le_one _) bcut_nonneg bcut_le_one
  localize k b i h := by
    have hp := right_ne_zero_of_mul h
    change rep X _ ∈ cylinder X (3 / 2)
    rw [cyl]
    exact not_not.mp fun hf => hp (χ_zero hf)

lemma rep_put (X p : R2) (z : ℝ) :
    put (hor (rep X (put p 0))) z = rep X (put p z) := by
  simp [rep, represent, map_sub]

lemma reader_table (v : Weight) (X : R2) (f : R3 → E) :
    (reader v X).table f = tab v (loc X f) := by
  funext k z
  have hz (p : R2) : χp X (put p 0) = χp X (put p z) := by
    have ev : vertScale 0 (rep X (put p 0)) = vertScale 0 (rep X (put p z)) := by
      rw [← rep_put X p z, vertScale_put, vertScale_apply, zero_mul, zero_mul]
    simp only [χp, χ, bcut_eq, inv_zero, ev]
  have entry (φ : ℝ) :
      (Fintype.card v.quad.Index : ℝ)⁻¹ •
        (∑ i,
          let p := v.quad.pt i
          (wave k φ p * χp X (put p 0)) • f (put (hor (rep X (put p 0))) z)) =
        v.testCoeff k φ (slice (loc X f) z) := by
    simp only [Weight.testCoeff, slice, loc, rep_put, hz, mul_smul]
  exact Prod.ext (entry 0) (entry (π / 2))

/-!
## Localized spectral and jet bounds

Use one currency K that will absorb all the fixed costs and a high
frequency moment.
-/

variable {p : Param} {K : ℝ}

structure Fixed (h : ℕ) (K : ℝ) : Prop where
  big : 32768 ≤ K
  cutoff : J (h + 1) ≤ K
  fac : ((h + 1).factorial : ℝ) ≤ K
  loss : (2 : ℝ) ^ ((h + 1) + 1) ≤ K
  order : ((h + 1 : ℕ) : ℝ) + 1 ≤ K
  interp : interpCost 1 ^ (h + 1) ≤ K
  trade : tradeCost h ≤ K

structure Regime (p : Param) (h : ℕ) (K : ℝ) : Prop extends Fixed h K where
  box : 10 * p.P ^ 100 ≤ K
  moment : (10 * p.P ^ 100) ^ (h + 1) ≤ K
  tail : K ^ 50 * p.eps 3 ^ interpShare h ≤ p.eps 2.01

/-- Both ordinary jets and vertically differentiated spectral bounds. -/
structure Both (w : Weight) (d : ℝ) (h : ℕ) (K : ℝ) (f : R3 → E) : Prop where
  jet : DJetOn (h + 1) d f Set.univ (K ^ 10)
  vert : (Vert w d (h + 1)).Bounds f (K ^ 10)

theorem regular (hf : DJetOn q d f Set.univ A) (hd : 0 < d) :
    ContDiff ℝ q f :=
  contDiff_iff_contDiffAt.mpr (fun x => (hf x trivial).smooth hd.ne')

section
variable (r : Regime p h K)
include r

theorem localize (hf : HH p w X (h + 1) d K f)
    (hd : 0 < d) (ht : (Vert w d (h + 1)).Bounds (χp X) (K ^ 2))
    (hv : Clip w v) (he : p.eps 4 < Real.exp (-v.cap)) :
    Both v d h K (loc X f) := by
  have hj : DJetOn (h + 1) d (loc X f) Set.univ (K ^ 10) :=
    fun _ _ => (loc_djet (by pay [r.big]) (fun _ hy _ => hf.jet _ hy)).weaken
      (by pay [r.cutoff, r.big, J_nonneg (h + 1)])
  have hc : (2 : ℝ) ^ ((h + 1) + 1) * K ^ 2 * K + (h + 1).factorial * J (h + 1) ≤ K ^ 10 := by
    pay [r.cutoff, r.fac, r.loss, r.big, J_nonneg (h + 1)]
  refine ⟨hj, (vert_approx hd (regular hj hd) ?_).mono hc⟩
  intro z
  obtain ⟨g, hp, hg, hb, herr⟩ := hf.approx z _ he
  refine ⟨loc X g, ?_, ?_, fun Y => ?_⟩
  · exact loc_per X hp ▸ (χp_smooth ..).smul hg
  · rw [loc_per X hp, ← vert_loss (w := w) (d := d)]
    exact (ht.smul hb).vert_clip hv
  · simp only [← loc_sub]
    exact loc_djet (by positivity) herr

/-! ## Residual and comparison estimates -/

theorem degree (hs : w.size ≤ p.P ^ 100) : (10 * w.size) ^ (h + 1) ≤ K := by
  have := w.size_pos
  exact le_trans (by gcongr) r.moment

/-- Projection controls higher derivatives by cheap frequency moments;
turn the sup accuracy into jet accuracy, losing one order. -/
theorem residual (hf : Both w d h K f) (hd : 0 < d) (hs : w.size ≤ p.P ^ 100)
    (hc : Real.exp (-w.cap) = p.eps 3) (x : R3) :
    DJetAt h d (fun y => f y - (tab w f).synth w.low y) x (p.eps 2.01) := by
  rw [synth]
  have hm := degree r hs
  have hj : DJetOn (h + 1) d (fun y => f y - lowpass w f y) Set.univ (K ^ 20) := by
    have hsmooth := lowpass_contDiff w (vertical_contDiff (regular hf.jet hd))
    have low := hf.vert.vert_lowpass.dJet (low_lowpass ..) hsmooth
    refine (hf.jet.sub (fun x _ => low x)).weaken ?_
    pay [r.big, w.size_pos, hm, hs, r.box]
  refine (hj.trade (p.eps_pos 3).le ?_ (fun _ _ => trivial)).weaken ?_
  · intro y _
    refine (hf.vert.vert_residual y).trans ?_
    rw [hc]
    pay [hs, w.size_pos, r.box, r.big]
  · pay [r.trade, r.tail, r.big, tradeCost_nonneg h]

theorem coefficient (hf : Both w d h K f) (hd : 0 < d)
    (hk : k ∈ w.low) (hb : 1 ≤ B) (hle : B ≤ Real.exp (w.cost k)) :
    JetBoundOn (h + 1) 1 d (tab w f k) Set.univ (K ^ 20 / B) := by
  refine (coeff hf.vert (vertical_contDiff (regular hf.jet hd)) hd hk
    (zero_lt_one.trans_le hb) hle).weaken ?_
  unfold rate
  pay [r.big, r.order, hb]

theorem coeff_diff (hf : Both w d h K f) (hg : Both w d h K g) (hd : 0 < d)
    (hk : k ∈ w.low) (hb : 1 ≤ B) (hle : B ≤ Real.exp (w.cost k))
    {ε : ℝ} (he : 0 ≤ ε) (hh : ∀ x, ‖f x - g x‖ ≤ ε) :
    JetBoundOn h 1 d ((tab w f - tab w g) k) Set.univ
      (ε ^ interpShare h * K ^ 30 / B ^ (0.96 : ℝ)) := by
  intro z _
  have hj := (coefficient r hf hd hk hb hle).sub (coefficient r hg hd hk hb hle)
  refine (interp_one (hj.subset (Set.subset_univ _)) hd
    (fun y _ => tab_bound w hh hk y)).weaken ?_
  have h1 : 1 ≤ 2 * K ^ 20 := by pay [r.big]
  rw [← two_mul, ← mul_div_assoc,
    Real.div_rpow (zero_le_one.trans h1) (zero_le_one.trans hb)]
  pay [r.big, hb, Real.rpow_nonneg he (interpShare h), r.interp,
    pow_nonneg (interpCost_pos 1).le (h + 1),
    Real.rpow_nonneg (zero_le_one.trans h1) (1 - interpShare h),
    Real.rpow_le_self_of_one_le h1 (sub_le_self _ (interpShare_pos h).le),
    Real.rpow_le_rpow_of_exponent_le hb (carrier_fraction h)]

end

section

/-! ### Local comparison to final bands -/

variable {Λ : Carriers} {silent : Bool} {a : ℝ}

theorem centers (hw : Matches p Λ silent w) (hv : Clip w v) :
    ∃ b : R2 → ℝ, ∀ k ∈ v.low,
      (silent = true → b k = 0) ∧
      (b k ∈ Λ.sums p.length ∧ ‖k - !₂[b k, 0]‖ ≤ p.κ ^ (0.99 : ℝ)) ∧
      p.A ^ (Λ.probe (b k)).natAbs ≤ Real.exp (v.cost k) := by
  have h (k : R2) (hk : k ∈ v.low) := hw.center (hv.mem hk).1
  choose! b hb hz hdist hwt using h
  have he (x : ℝ) : !₂[x, 0] = (x • unitVec 0 : R2) := by
    ext i
    fin_cases i <;> simp [unitVec_apply]
  exact ⟨b, fun k hk => ⟨hz k hk, ⟨hb k hk, by rw [he]; exact hdist k hk⟩, by
    rw [(hv.mem hk).2]; exact hwt k hk⟩⟩

theorem compare_loc (r : Regime p h K) (hw : Matches p Λ silent w) (hv : Clip w v)
    (hd : 0 < d) (hc : Real.exp (-v.cap) = p.eps 3)
    (hf : Both v d h K (loc X f)) (hg : Both v d h K (loc X g))
    (hh : ∀ x ∈ cylinder X (3 / 2), ‖f x - g x‖ ≤ p.S ^ (-a)) :
    BandComparison Λ silent p.κ p.length d h p.A (K ^ 50)
      (p.eps 2.01) (p.S ^ (-a * interpShare h)) X f g := by
  obtain ⟨b, hb⟩ := centers hw hv
  have hs := hv.size.trans hw.size
  have hm {k} (hk : k ∈ v.low) : 0 < (1 + ‖k‖) ^ h ∧ (1 + ‖k‖) ^ h ≤ K :=
    ⟨by positivity, (moment hk (Nat.le_succ h)).trans (degree r hs)⟩
  have one (k) := one_le_pow₀ (n := (Λ.probe (b k)).natAbs) p.one_A
  have co {u : R3 → E} (hu : Both v d h K u) :
      (tab v u).Bounds v.low (Λ.probe ∘ b) d h p.A (K ^ 50) :=
    fun k hk =>
      ((coefficient r hu hd hk (one k) (hb k hk).2.2).order (by omega)).weaken (by
        simp only [Function.comp_apply]
        pay [one k, hm hk, r.big])
  have res {u : R3 → E} (hu : Both v d h K (loc X u)) :
      DJetOn h d (fun x => u x - (tab v (loc X u)).synth v.low x) (cylinder X 1) (p.eps 2.01) :=
    fun _ hx => (residual r hu hd hs hc _).congr
      ((loc_eq u hx).mono fun _ he => congrArg (· - _) he.symm)
  refine ⟨v.low, b, reader v X, ?_⟩
  simp only [reader_table]
  refine ⟨?_, (fun hs k hm => (hb k hm).1 hs), (fun k hm => (hb k hm).2.1),
    co hf, co hg, ?_, res hf, res hg⟩
  · pay [v.card_le_size, hs, v.size_pos, r.big, r.box]
  · intro k hk
    rw [Real.rpow_mul p.S_pos.le]
    rw [← Real.rpow_mul_natCast p.A_pos.le, mul_comm (0.96 : ℝ), Real.rpow_natCast_mul p.A_pos.le]
    have hu (x) : ‖loc X f x - loc X g x‖ ≤ p.S ^ (-a) := by
      rw [← loc_sub]; exact loc_le (by positivity) hh x
    exact (coeff_diff r hf hg hd hk (one k) (hb k hk).2.2 (by positivity) hu).weaken (by
      simp only [Function.comp_apply]
      pay [one k, hm hk, r.big,
        Real.rpow_nonneg (Real.rpow_nonneg p.S_pos.le (-a)) (interpShare h)])

theorem estimate {C : ℕ} (hc : EvalCriterion 2 (h + 1) C)
    (hk : 32768 ≤ p.cap)
    (hw : p.cap ^ C ≤ p.κ ^ (0.985 : ℝ)) (r : Regime p h K) (hM : M ≤ K) :
    1 ≤ K ^ 50 ∧ BandEstimate E h p a M (K ^ 50) := by
  refine ⟨by pay [r.big], ?_⟩
  intro w Λ silent X d f g hd hm hf hg hh
  have hχ := χp_vert hc (w := w)
    ⟨le_trans (by norm_num) hk, hm.cap.le, hm.allows.mono hw⟩ hk hd X

  have hG : 1 ≤ p.G := le_trans (by norm_num) p.two_G
  obtain ⟨v, hv, hcap⟩ := w.clip (p.G ^ (3 : ℝ)) (by positivity)
    ((Real.rpow_le_rpow_of_exponent_le hG (by norm_num : (3 : ℝ) ≤ 10)).trans hm.cap.ge)
  have he : p.eps 4 < Real.exp (-v.cap) := by
    rw [hcap, Param.eps, Real.exp_lt_exp, neg_lt_neg_iff]
    exact Real.rpow_lt_rpow_of_exponent_lt (one_lt_two.trans_le p.two_G) (by norm_num)

  have hT : p.cap ^ C * 36 ≤ K ^ 2 := by pay [hw, p.κ_P, p.two_κ, r.box, r.big]
  have both {u : R3 → E} (hu : HH p w X (h + 1) d M u) : Both v d h K (loc X u) :=
    localize r (hu.mono hM) hd (hχ.mono hT) hv he
  exact compare_loc r hm hv hd (by rw [hcap]; rfl) (both hf) (both hg) hh

end

/-! ### Scale comparisons -/

open SoftCost (pow mul)

section
variable [Scale] {p : RepresentativeSequence Param} {a : RepresentativeSequence ℝ}

theorem absorb (hs : Scales p) (h : ℕ) (ha : a ≼ 1) :
    Ev i, a i * (p i).eps 3 ^ interpShare h ≤ (p i).eps 2.01 := by
  have hr := hs.rich
  have ht := hs.traded h (by norm_num : (2.5 : ℝ) < 3)
  have ha := ha _ zero_lt_one
  internal i
  rw [Pi.one_apply, abs_one, mul_one, scalePower_one] at ha
  pay [ha, Real.rpow_nonneg ((p i).eps_pos 3).le (interpShare h), ht,
    Rich.eps_gap (p i) (by norm_num : (2.01 : ℝ) + 0.001 ≤ 2.5),
    Rich.eps_gap (p i) (by norm_num : (2 : ℝ) + 0.001 ≤ 2.01)]

theorem cap_allow (hs : Scales p) (C : ℕ) :
    Ev i, 32768 ≤ (p i).cap ∧ (p i).cap ^ C ≤ (p i).κ ^ (0.985 : ℝ) := by
  filter_upwards [hs.huge_G_pow (by norm_num : (0 : ℝ) < 10) 32768,
    hs.G_pow 10 C (by norm_num : (0 : ℝ) < 0.985)] with _ hg hk using ⟨hg, hk⟩

omit [Scale] in
theorem fixed (h : ℕ) {K : RepresentativeSequence ℝ} (hi : ∀ C : ℝ, Ev i, C ≤ K i) :
    Ev i, Fixed h (K i) := by
  filter_upwards [hi 32768, hi (J (h + 1)), hi (h + 1).factorial, hi (2 ^ ((h + 1) + 1)),
    hi (((h + 1 : ℕ) : ℝ) + 1), hi (interpCost 1 ^ (h + 1)), hi (tradeCost h)] with
    i h₁ h₂ h₃ h₄ h₅ h₆ h₇ using ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

theorem currency (hs : Scales p) (h : ℕ) (ha : a ≼ 1) :
    ∃ K : RepresentativeSequence ℝ, K ≼ 1 ∧ Ev i, Regime (p i) h (K i) ∧ a i ≤ K i := by
  let L : RepresentativeSequence ℝ := fun i => 10 * (p i).P ^ 100
  let K : RepresentativeSequence ℝ := fun i => L i ^ (h + 1) + |a i|
  have hK : K ≼ 1 := (pow (mul (.const _) (pow hs.P _)) _).add ha.mag
  have hm (i) : L i ^ (h + 1) ≤ K i := le_add_of_nonneg_right (abs_nonneg _)
  have hb (i) : L i ≤ K i :=
    le_trans (le_self_pow₀ (by unfold L; pay [(p i).two_P]) (by omega)) (hm i)
  have hi (C) : Ev i, C ≤ K i := by
    filter_upwards [hs.huge_G C] with i hi
    refine le_trans (hi.trans ?_) (hb i)
    unfold L
    pay [(p i).G_κ, (p i).κ_P, (p i).two_G]
  refine ⟨K, hK, ?_⟩
  filter_upwards [fixed h hi, absorb hs h (pow hK 50)] with i hf ht
  exact ⟨⟨hf, hb i, hm i, ht⟩, le_add_of_nonneg_of_le (by unfold L; positivity) (le_abs_self _)⟩

end

/-- Extract bands at the endpoint. Uniform soft budget. -/
public theorem compare [Scale] {p : RepresentativeSequence Param} (hs : Scales p) (h : ℕ) (a : ℝ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : RepresentativeSequence ℝ} (hM : M ≼ 1) :
    ∃ P : RepresentativeSequence ℝ, P ≼ 1 ∧ Ev i, 1 ≤ P i ∧ BandEstimate E h (p i) a (M i) (P i) := by
  obtain ⟨C, -, hc⟩ := EvalAux.criterion 2 (h + 1)
  obtain ⟨K, hK, hr⟩ := currency hs h hM
  refine ⟨_, pow hK 50, ?_⟩
  filter_upwards [hr, cap_allow hs C] with i hr hk
  exact estimate hc hk.1 hk.2 hr.1 hr.2

end VorticityPreparation.VortexLayer.Spec.Band

end

end OAI.MathematicalPhysics.NavierStokes

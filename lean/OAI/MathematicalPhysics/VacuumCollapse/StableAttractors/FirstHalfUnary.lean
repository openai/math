module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tile
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ToneBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierKernel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamFT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Prices: linear PDO and derivatives

First work on the torus; then pass to the punctured space via LP localization.

A PDO in an admissible regime respects packets, directly by
tracking the frequency band through the scale of Sobolev bounds.

For standard symbols we also have tone estimates. Split the symbol
(not the input) dyadically. On each shell use the integral kernel as
a weighted integral representation through translations of the
input, with the expected cost by decay. We can ignore shells outside
the input's band. We only need a subpower number of shells, as the
high tail is negligible.

Principal APIs at the end:
* `PriceT.op`, `Price.op`; `Price.op_comp` and `Price.comm`
* `PriceT.pd`, `PriceT.of_jet`, `Price.pds`
* `Packet.op_any` (also nonstandard regime), `Packet.op_upper`, `Packet.op_lower`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

noncomputable section
open scoped Dominance

set_option autoImplicit false

section
namespace Scale

open DSS (level index)

/-- Dyadic cut realizing the frequency d (as a scale exponent);
its index has subpower size. -/
public theorem dyadic_index (K : Scale) {d : ℝ} (hd : 0 ≤ d) :
    K.Mag d (level (index (K.val ^ d))) ∧
      K.Bd 0 (Nat.cast (R := ℝ) (index (K.val ^ d))) := /-impl-/ by
  let j : ℋ ℕ := index (K.val ^ d)
  have hp : Ev (1 ≤ level j) := Ev.all (DSS.level_one j)
  have hlo : Ev (level j ≤ K.val ^ d) :=
    Ev.all (DSS.index_le (Real.one_le_rpow K.one_lt.le hd))
  have hhi : Ev (K.val ^ d < level j * 2) := Ev.all (DSS.index_large _)
  change K.Mag d (level j) ∧ K.Bd 0 (Nat.cast (R := ℝ) j)
  constructor
  · dominance only [hp, hlo, hhi]
  · have h : Ev (j * Real.log 2 ≤ d * Real.log K.val) := by
      evt [hp, hlo]
      simpa [level, Real.log_rpow K.pos] using Real.log_le_log (zero_lt_one.trans_le hp) hlo
    dominance! only [h, K.log_mag, Ev.all (Nat.cast_nonneg (α := ℝ) j),
      Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

/-- Every index below a dyadic cut still has a frequency. -/
public theorem dyadic_le {K : Scale} {j k : ℋ ℕ} {d : ℝ}
    (hk : K.Mag d (level k)) (hj : Ev (j ≤ k)) :
    ∃ i : ℝ, 0 ≤ i ∧ i ≤ d ∧ K.Mag i (level j) := /-impl-/ by
  have hlo : Ev (1 ≤ level j) := Ev.all (DSS.level_one j)
  have hhi : Ev (level j ≤ level k) := hj.mono fun h => DSS.level_mono.monotone h
  have l : K.Lo 0 (level j) := by dominance only [hlo]
  have u : K.Bd d (level j) := by dominance only [hk, hlo, hhi]
  obtain ⟨i, hi⟩ := u.modt.mag l.not_negl
  exact ⟨i, l.le hi.bd, hi.lo.le u, hi⟩

end Scale
end

section
namespace First.Unary

open Stat Torus PDO Filter MeasureTheory
open scoped Real ContDiff Topology

variable {K : Scale} {a b r s : ℝ} {u : ℋ (Symb 4)} {c : ℋ ℝ} {f : ℋ (X 4 → ℂ)}

/-! ## Reading the frequency band off the Sobolev envelope -/
variable {v : ℋ (D 4)}

/-- Sobolev norm (index s) has price at most e. -/
@[expose] public def Bound (K : Scale) (s e : ℝ) (v : ℋ (D 4)) :=
  ∃ c : ℋ ℝ, K.Bd e c ∧ Ev ((tor 4).Bd s v c)

/-- Sobolev norm price has upper slope b for high positive indices. -/
@[expose] public def Upper (K : Scale) (b : ℝ) (v : ℋ (D 4)) :=
  ∃ e : ℝ, ∀ᶠ t in atTop, Bound K t (e+b*t) v

/-- Sobolev norm price is bounded by an affine function of slope a
for high negative indices. -/
@[expose] public def Lower (K : Scale) (a : ℝ) (v : ℋ (D 4)) :=
  ∃ e : ℝ, ∀ᶠ t in atTop, Bound K (-t) (e-a*t) v

-- begin internal

lemma pos_wt (k : ℋ (Z 4)) : Ev (0 < wt k) := Ev.all (wt_pos k)

lemma Bound.coord (h : Bound K s a v) (k : ℋ (Z 4)) : K.Bd a (wt k ^ s * ‖v k‖) := by
  obtain ⟨c, hc, h⟩ := h
  have hh : Ev (‖v k‖ ≤ wt k ^ (-s) * c) := h.mono fun h => h.coord_le k
  dominance only [hc, hh, pos_wt k]

lemma bound_of {e : ℝ} (he : e < a)
    (h : ∀ k : ℋ (Z 4), K.Bd e (wt k ^ (s+4) * ‖v k‖)) :
    Bound K s a v := by
  obtain ⟨C, _, hb⟩ := bd_of_decay 4 (r := 4) (by norm_num)
  refine ⟨C*K.val^a, by dominance only, ?_⟩
  have hh : Ev (∀ k, ‖v k‖ ≤ K.val ^ a * wt k ^ (-s-4)) :=
    Ev.forall_iff.mpr fun k => by dominance only [h k, pos_wt k, he]
  exact hh.mono fun h => hb s h

lemma Upper.bound (h : Upper K b v) (s : ℝ) : ∃ e, Bound K s e v := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, ⟨_, hc, ht⟩, hs⟩ := (h.and (eventually_ge_atTop s)).exists
  exact ⟨_, _, hc, ht.mono fun h => h.lower hs⟩

lemma Upper.has (h : Upper K b v) (s : ℝ) : Ev ((tor 4).Has s v) := by
  obtain ⟨_, _, _, h⟩ := h.bound s
  exact h.mono fun h => h.has

lemma slope {c d : ℝ} (h : ∀ᶠ t in atTop, a*t+c ≤ d+b*t) : a ≤ b := by
  by_contra! h'
  obtain ⟨t, ht, ht'⟩ := (h.and (eventually_gt_atTop ((d-c)/(a-b)))).exists
  have := (div_lt_iff₀ (by linarith : 0 < a-b)).mp ht'
  linarith

-- end internal

/-- Upper/Lower envelopes imply a band (`envelope` in reverse for functions). -/
public lemma band (ha : Lower K a v) (hb : Upper K b v) : K.BandT a b (syn v) := /-impl-/ by
  obtain ⟨hr, he⟩ := Scale.RegT.of_coeff (K := K) (u := v) fun s k =>
    let ⟨_, hs⟩ := hb.bound s; (hs.coord k).modt
  refine .of_freq hr ?_
  intro k hn
  obtain ⟨p, hp⟩ := (hr.modt_fc k).mag hn
  have hw : Ev (1 ≤ wt k) := Ev.all (one_le_wt k)
  obtain ⟨q, hq⟩ := (hr.modt_of_fc hn).mag (by dominance only [hw])
  have he' : Ev (fc (syn v) k = v k) := he.mono fun he => congrFun he.2 _
  have H : ∀ {s e}, Bound K s e v → q*s+p ≤ e := by
    intro s e h
    dominance only [hp, he', hq, pos_wt k, h.coord k]
  obtain ⟨_, hb⟩ := hb
  have hb' := slope (hb.mono fun _ h => H h)
  obtain ⟨d, ha⟩ := ha
  have ha' : -q ≤ -a := slope (c := p) (d := d) (ha.mono fun _ h => by linarith only [H h])
  constructor <;> dominance only [ha', hb', hq]

public lemma envelope (h : K.BandT a b f) :
    Lower K a (fc f) ∧ Upper K b (fc f) := /-impl-/ by
  obtain ⟨d, hd⟩ := Tile.uniform (u := fun k => wt k ^ (4:ℝ) * ‖fc f k‖) (h.reg.modt_wt_fc 4)
  constructor
  · refine ⟨d+1, (eventually_ge_atTop 0).mono fun t ht => ?_⟩
    refine bound_of (e := d-a*t) (by linarith) fun k => ?_
    by_cases hn : K.Negl (fc f k)
    · dominance only [h.reg.negl_wt_fc (-t+4) hn]
    · dominance only [h.freq hn, pos_wt k, hd k, ht]
  · refine ⟨d+1, (eventually_ge_atTop 0).mono fun t ht => ?_⟩
    refine bound_of (e := d+b*t) (by linarith) fun k => ?_
    by_cases hn : K.Negl (fc f k)
    · dominance only [h.reg.negl_wt_fc (t+4) hn]
    · dominance only [h.freq hn, pos_wt k, hd k, ht]

-- begin internal

section

variable {R : DSS.Regime}

lemma Bound.op (h : Bound K b a v) (hR : R.g = K.g) (hu : R.plan.S r c u) (hc : K.Bd s c) :
    Bound K (b-r) (s+a) (PDO.op 0 u v) := by
  obtain ⟨_, hb, h⟩ := h
  obtain ⟨C, hC, hop⟩ := hu.op_bound 0 b
  change R.g.Dom C c at hC
  rw [hR] at hC
  refine ⟨_, (show K.Bd s C from by dominance only [hc, hC]).mul hb, ?_⟩
  evt [hop, h]
  rw [show R.plan.R = 1 from rfl, torR_one] at hop
  exact hop.bd h

lemma band_op (h : K.BandT a b f) (hR : R.g = K.g)
    (hu : R.plan.S r c u) (hc : K.Modt c) :
    K.BandT a b (syn (PDO.op 0 u (fc f))) := by
  obtain ⟨s, hc⟩ := hc
  apply band
  · obtain ⟨e, he⟩ := (envelope h).1
    refine ⟨s+e+a*r, ?_⟩
    filter_upwards [(tendsto_atTop_add_const_right atTop (-r) tendsto_id).eventually he]
      with t ht
    convert ht.op hR hu hc using 1 <;> ring!
  · obtain ⟨e, he⟩ := (envelope h).2
    refine ⟨s+e+b*r, ?_⟩
    filter_upwards [(tendsto_atTop_add_const_right atTop r tendsto_id).eventually he]
      with t ht
    convert ht.op hR hu hc using 1 <;> ring!

end

/-! ## Convenient multiplier-at-the-observation-point presentation -/

abbrev std (K : Scale) : Plan 4 := (DSS.standard K.g).plan

def act (u : Symb 4) (f : X 4 → ℂ) (x : X 4) : ℂ :=
  syn ((fun k => u (x, lat k)) * fc f) x

variable {x : ℋ (X 4)}

lemma act_sum (hu : (std K).S r c u) (h : K.BandT a b f) :
    Ev (∀ x, HasSum (fun k => wave (lat k) x * u (x, lat k) * fc f k)
      (syn (PDO.op 0 u (fc f)) x)) := by
  refine hu.syn_op (k := r+3) ?_ (by push_cast; linarith)
  change Ev ((torR 4 1).Has _ _)
  simpa only [torR_one] using (envelope h).2.has (r+3)

lemma act_eq (hu : (std K).S r c u) (h : K.BandT a b f) :
    Ev (syn (PDO.op 0 u (fc f)) = act u f) := by
  evt [act_sum hu h] with he
  funext x
  simp only [act, syn, Pi.mul_apply, ← mul_assoc]
  exact (he x).tsum_eq.symm

lemma band_act (hu : (std K).S r c u) (hc : K.Modt c) (h : K.BandT a b f) :
    K.BandT a b (act u f) :=
  (band_op h rfl hu hc).congr (act_eq hu h)

lemma act_hasSum (hu : (std K).S r c u) (h : K.BandT a b f) :
    Ev (∀ x, HasSum (fun k => wave (lat k) x * u (x, lat k) * fc f k) (act u f x)) := by
  evt [act_sum hu h, act_eq hu h] with hs he
  rwa [he] at hs

lemma negl_act (hu : (std K).S r c u) (hc : K.Modt c) (h : K.BandT a b f)
    (hz : ∀ k : ℋ (Z 4), K.Lo a (wt k) → K.Bd b (wt k) → Ev (u (x, lat k) = 0)) :
    K.Negl (act u f x) := by
  have hm (k : ℋ (Z 4)) : K.Modt (‖u (x, lat k)‖ / wt k ^ r) := by
    have hd : K.g.Dom (u (x, lat k)) (c * wt k ^ r) := hu.val _
    dominance only [hc, hd, pos_wt k]
  obtain ⟨hr, he⟩ := h.reg.multiplier (fun k => u (x, lat k)) r hm
  refine hr.negl_iff_fc.mpr (fun k => of_not_not fun hn => ?_) x
  obtain ⟨hk, hk'⟩ := h.reg.multiplier_freq (he.mono And.right) ⟨r, hm⟩ hn
  exact hk' (Scale.Negl.zero.congr ((hz k (h.freq hk).1 (h.freq hk).2).mono Eq.symm))

/-! ## The shell estimate -/

variable {T : ℋ ℝ} {e : ℝ}

structure Shell (K : Scale) (T : ℋ ℝ) (e : ℝ) (u : ℋ (Symb 4)) : Prop where
  pos : Ev (0 < T)
  per : Ev (∀ ξ, Per fun x => u (x, ξ))
  supp : Ev (∀ x ξ, u (x, ξ) ≠ 0 → br ξ ≤ 2*T)
  jet (x ξ : ℋ (X 4)) :
    K.g.Sym ⊤ u (x, ξ) (Sum.elim (fun _ => 1) (fun _ => T⁻¹)) (K.val ^ e)

lemma shell_of (hu : (std K).S r c u) (ht : Ev (0 < T))
    (hs : Ev (∀ x ξ, u (x, ξ) ≠ 0 → br ξ ∈ Set.Icc (T/2) (2*T)))
    (he : K.Bd e (c * T ^ r)) :
    Shell K T e u := by
  refine ⟨ht, hu.per, hs.mono fun hs x ξ h => (hs x ξ h).2, ?_⟩
  intro x ξ
  by_cases h : Ev (br ξ ∈ Set.Icc (T/2) (2*T))
  · have hl := h.mono fun h => h.1
    have hh := h.mono fun h => h.2
    refine ((hu.jet (x, ξ)).cost ?_).mono ?_
    · rintro (i|i)
      · change K.g.Dom (br ξ ^ (0:ℝ)) (1:ℋ ℝ)
        dominance only [hl, ht]
      · change K.g.Dom (br ξ ^ (-1:ℝ)) T⁻¹
        dominance only [hl, ht]
    · change K.g.Dom (c * br ξ ^ r) (K.val ^ e)
      dominance only [hl, hh, ht, he]
  · apply Gauge.Sym.zero.congr
    evt [Ev.not_iff.mpr h, hs] with hn hs
    filter_upwards [(continuous_br.comp continuous_snd).continuousAt.eventually
      (isClosed_Icc.isOpen_compl.mem_nhds hn)] with z hz
    exact not_ne_iff.mp (mt (hs _ _) hz)

def weight (T : ℝ) (y : X 4) : ℝ :=
  T ^ 4 * br (T • y) ^ (-5:ℝ)

lemma weight_pos {T : ℝ} (ht : 0 < T) (y : X 4) : 0 < weight T y := by
  have := br_pos (T • y)
  unfold weight; positivity

lemma weight_mass :
    ∃ C : ℝ, ∀ T, 0 < T → Integrable (weight T) ∧ (∫ y, |weight T y|) ≤ C := by
  obtain ⟨C, _, h⟩ := mass_br 4 (s := -5) (by norm_num)
  refine ⟨C, fun T hT => ?_⟩
  have hh := h 0 (inv_pos.mpr hT)
  simp only [inv_inv, sub_zero] at hh

  refine ⟨hh.1.const_mul _, ?_⟩
  simp only [weight, abs_mul, integral_const_mul]
  rw [abs_of_pos (pow_pos hT 4)]
  apply (mul_le_mul_of_nonneg_left hh.2 (by positivity)).trans
  exact le_of_eq (by field_simp)

/-- Integral kernel, normalized by a positive weight of bounded mass. -/
def kernelW (T : ℝ) (u : Symb 4) (y x : X 4) :=
  (weight T y)⁻¹ • ift (fun ξ => u (x, ξ)) y

namespace Shell

lemma kern (h : Shell K T e u) (x y : ℋ (X 4)) :
    Ev (ContinuousAt (fun z : X 4 × X 4 => ift (fun ξ => u (z.1, ξ)) z.2) (x, y)) ∧
    K.Bd e (kernelW T u y x) := by
  have ht := h.pos
  have H := sym_param_ift (G := K.g) (m := ⊤) (p := x)
    (fun _ => 2*T) (fun _ => T⁻¹)
    (ht.mono fun ht _ => by positivity)
    (ht.mono fun ht _ => by positivity)
    (fun _ => by dominance only [ht])
    (h.supp.mono fun hs => Eventually.of_forall fun q ξ hz i =>
      (norm_le_pi_norm ξ i).trans ((norm_le_br ξ).trans (hs q ξ hz)))
    (fun ξ => (h.jet x ξ).mask le_top) y 5
  refine ⟨H.uc.continuous, ?_⟩
  have he : ∀ [Cur], y / (fun _ => T⁻¹) = T • y := by
    intro; ext i; simp [mul_comm]
  have hv := H.val
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, he] at hv

  have hp : Ev (0 < br (T • y)) := Ev.all (br_pos _)
  unfold kernelW weight
  dominance only [hv, hp, ht]

lemma cont_weight (T : ℝ) : Continuous (weight T) := by
  unfold weight
  apply Continuous.mul continuous_const
  exact Continuous.rpow_const (continuous_br.comp' (continuous_id'.const_smul T))
    (fun _ => .inl (br_pos _).ne')

lemma cont_kern (h : Shell K T e u) :
    Ev (Continuous (fun z : X 4 × X 4 => kernelW T u z.1 z.2)) := by
  simp only [continuous_iff_continuousAt]
  refine Ev.forall_iff.mpr fun z => ?_
  evt [h.pos, (h.kern z.2 z.1).1] with ht hc
  refine ContinuousAt.smul
    (((cont_weight T).comp continuous_fst).continuousAt.inv₀ (weight_pos ht _).ne') ?_
  exact hc.comp (f := Prod.swap) continuous_swap.continuousAt

lemma curry_cont (g : X 4 → X 4 → ℂ) (h : Continuous (fun z : X 4 × X 4 => g z.1 z.2)) (y : X 4) :
    Continuous (g y) :=
  h.comp ((continuous_const (y := y)).prodMk continuous_id')

lemma cper_kern (h : Shell K T e u) (y : ℋ (X 4)) :
    Ev (CPer (kernelW T u y)) := by
  evt [h.per, h.cont_kern] with hp hc
  refine ⟨curry_cont _ hc _, ?_⟩
  intro x k
  unfold kernelW
  rw [show (fun ξ => u (x+step k, ξ)) = (fun ξ => u (x, ξ)) from funext fun ξ => hp ξ x k]

lemma integral (h : Shell K T e u) :
    Ev (∀ f, CPer f → ∀ x,
      (∫ y, weight T y • (kernelW T u y x * f (x-y))) = act u f x) := by
  have hc : Ev (∀ z, CAt ↑(5 : ℕ) u z) :=
    Ev.forall_iff.mpr fun z => (h.jet z.1 z.2).uc 5 le_top
  evt [hc, h.pos, h.supp] with hc ht hs
  intro f hf x
  have hc' : ContDiff ℝ ↑(5 : ℕ) u := contDiff_iff_contDiffAt.mpr hc
  have hp : HasCompactSupport (fun ξ => u (x, ξ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*T)) ?_
    intro ξ hx
    exact Metric.mem_closedBall.mpr (by simpa using (norm_le_br ξ).trans (hs x ξ hx))
  refine Eq.trans ?_ (syn_multiplier hp
    (hc'.comp (contDiff_const.prodMk contDiff_id)) hf.2 hf.1 x).symm
  simp only [kernelW, smul_mul_assoc, smul_inv_smul₀ (weight_pos ht _).ne']

end Shell

variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B] {m : Mode}
variable {g : ℋ (P → A → B → X 4 → ℂ)}

lemma tone_kernel (hg : ToneT K m e g)
    (ht : Ev (0 < T)) (k : ℋ (X 4 → X 4 → ℂ))
    (hc : Ev (Continuous (fun z : X 4 × X 4 => k z.1 z.2)))
    (hk : ∀ y : ℋ (X 4), Ev (CPer (k y)))
    (hb : ∀ x y : ℋ (X 4), K.Bd s (k y x)) :
    ToneT K m (s+e) (fun p i j x => ∫ y, weight T y • (k y x * g p i j (x-y))) := by
  obtain ⟨C, hw⟩ := weight_mass
  rw [← zero_add (s+e)]
  refine ToneT.integral (s := Set.univ)
    (u := fun y p i j x => k y x * g p i j (x-y)) (Ev.all (Eventually.of_forall fun _ => trivial))
    (ht.mono fun ht => (hw _ ht).1) ?_ ?_ ?_ ?_
  · have hp : Ev (‖∫ y, |weight T y|‖ ≤ C) :=
      ht.mono fun ht => by
        rw [Real.norm_of_nonneg (integral_nonneg fun y => abs_nonneg _)]
        exact (hw _ ht).2
    dominance! only [hp]
  · evt [hc, hg.cper] with hc hg
    intro p i j x
    exact ((Shell.cont_weight T).smul ((hc.comp'
      (continuous_id.prodMk (continuous_const (y := x)))).mul
        ((hg p i j).1.comp' ((continuous_const (y := x)).sub continuous_id)))).aestronglyMeasurable
  · have hu : Ev (∀ y x, ‖k y x‖ ≤ K.val ^ (s+1)) :=
      Ev.forall_iff.mpr fun y => Ev.forall_iff.mpr fun x => by dominance only [hb x y]
    evt [hu, ht, hg.cper] with hu ht hg
    intro p i j
    obtain ⟨D, _, hd⟩ := (hg p i j).2.bounded (hg p i j).1
    refine ⟨_, (hw _ ht).1.norm.mul_const (K.val ^ (s+1) * D), Eventually.of_forall fun y x => ?_⟩
    rw [norm_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hu y x) (hd _) (norm_nonneg _) ((norm_nonneg _).trans (hu y x))) (norm_nonneg _)
  · intro y _
    simp only [sub_eq_add_neg]
    let L := ContinuousLinearMap.mul ℝ ℂ
    refine (hg.translate (-y)).clmField (L := fun x => L (k y x)) ?_ ?_
    · exact (hk y).mono fun h => ⟨L.continuous.comp h.1,
        fun x i => congrArg L (h.2 x i)⟩
    intro x
    have hh : Ev (‖L (k y x)‖ ≤ ‖L‖ * ‖k y x‖) := Ev.all (L.le_opNorm _)
    dominance only [hb x y, hh]

lemma Shell.tone (h : Shell K T s u) (hg : ToneT K m e g) :
    ToneT K m (s+e) (fun p i j => act u (g p i j)) := by
  refine (tone_kernel hg h.pos _ h.cont_kern h.cper_kern (fun x y => (h.kern x y).2)).congr ?_
  evt [h.integral, hg.cper] with hi hg
  funext p i j x
  exact hi _ (hg p i j) _

/-! ## Dyadic summation -/

def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

def low (T : ℝ) : Symb 4 :=
  fun z => bump (T⁻¹ * br z.2)

/-- The shell of radius T. -/
def piece (u : Symb 4) (T : ℝ) : Symb 4 :=
  u * (low T - low (T/2))

def tail (u : Symb 4) (T : ℝ) : Symb 4 :=
  u * (1 - low T)

lemma s_low (K : Scale) (T : ℋ ℝ) : (std K).S 0 1 (low T) := by
  simpa only [Real.rpow_one] using!
    ((std K).s_cutoff bump.contDiff bump.hasCompactSupport (T⁻¹) 1).ofReal

lemma s_piece (hu : (std K).S r c u) (T : ℋ ℝ) :
    (std K).S r c (piece u T) := by
  simpa only [add_zero, mul_one] using! hu.mul ((s_low K T).sub (s_low K (T/2)))

lemma s_tail (hu : (std K).S r c u) (T : ℋ ℝ) :
    (std K).S r c (tail u T) := by
  simpa only [add_zero, mul_one] using! hu.mul (Plan.S.one.sub (s_low K T))

section

variable {T : ℝ} {z : X 4 × X 4} {u : Symb 4}

lemma low_one (h : br z.2 ≤ T) : low T z = 1 := by
  have hp := br_pos z.2
  have ht := hp.trans_le h
  simp only [low, Complex.ofReal_eq_one]
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ ht).mpr (by simpa [bump])

lemma low_zero (ht : 0 < T) (h : 2*T ≤ br z.2) : low T z = 0 := by
  simp only [low, Complex.ofReal_eq_zero]
  apply bump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  exact (le_inv_mul_iff₀ ht).mpr (by simpa [bump, mul_comm] using h)

lemma piece_supp (ht : 0 < T) (h : piece u T z ≠ 0) : br z.2 ∈ Set.Icc (T/2) (2*T) := by
  simp only [piece, Pi.mul_apply, Pi.sub_apply] at h
  constructor
  · by_contra! hl
    simp [low_one hl.le, low_one (hl.le.trans (half_le_self ht.le))] at h
  · by_contra! hl
    simp [low_zero ht hl.le, low_zero (z := z) (half_pos ht) (by linarith)] at h

lemma expansion (u : Symb 4) (j : ℕ) (z : X 4 × X 4) :
    (∑ i ∈ Finset.range (j+1), piece u (2^i) z) + tail u (2^j) z = u z := by
  induction j with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, piece, tail,
      Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    rw [low_zero (z := z) (T := 1/2) (by norm_num) (by linarith [one_le_br z.2])]
    ring
  | succ j ih =>
    rw [Finset.sum_range_succ, add_assoc, show piece u (2^(j+1)) z + tail u (2^(j+1)) z
      = tail u (2^j) z from ?_, ih]
    simp only [piece, tail, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, pow_succ]
    rw [mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    ring

end

lemma act_expansion (hu : (std K).S r c u) (h : K.BandT a b f) (j : ℋ ℕ) :
    Ev (∀ x,
      (∑ i ∈ Finset.range (j+1), act (piece u (2^i)) f x) +
      act (tail u (2^j)) f x = act u f x) := by
  have hp : Ev (∀ T x, HasSum (fun k => wave (lat k) x * piece u T (x, lat k) * fc f k)
      (act (piece u T) f x)) :=
    Ev.forall_iff.mpr fun T => act_hasSum (s_piece hu T) h
  evt [hp, act_hasSum hu h, act_hasSum (s_tail hu (2^j)) h] with hp ha ht
  intro x
  have E := (hasSum_sum (s := Finset.range (j+1)) (fun i _ => hp (2^i) x)).add (ht x)
  simp only [← Finset.sum_mul, ← Finset.mul_sum, ← add_mul, ← mul_add, expansion] at E
  exact E.unique (ha x)

variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

lemma tone_negl (hg : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), K.BandT a b (g p i j))
    (hA : Few K A) (hB : Few K B)
    (hu : (std K).S r c u) (hc : K.Modt c)
    (hz : ∀ (x : ℋ (X 4)) (k : ℋ (Z 4)), K.Lo a (wt k) → K.Bd b (wt k) → Ev (u (x, lat k) = 0))
    (s : ℝ) :
    ToneT K m s (fun p i j => act u (g p i j)) :=
  PriceT.tone (PriceT.negl hA hB (fun p i j => band_act hu hc (hg p i j))
    fun p i j x => negl_act hu hc (hg p i j) (hz x))

variable {d : ℝ}

/-- Acceptance criterion at the relevant endpoint of the band. This formulation
saves assumptions of nonempty band when we know the sign of `r`. -/
def Pays (s r a b d : ℝ) :=
  (0 ≤ r ∧ s+r*b ≤ d) ∨ (r ≤ 0 ∧ s+r*a ≤ d)

lemma pays_max (s r a b : ℝ) : Pays s r a b (s + max (r*a) (r*b)) :=
  (le_total 0 r).imp
    (fun h => ⟨h, add_le_add le_rfl (le_max_right _ _)⟩)
    (fun h => ⟨h, add_le_add le_rfl (le_max_left _ _)⟩)

lemma tone_piece (hg : PriceT K a b m e g) (hA : Few K A) (hB : Few K B)
    (hu : (std K).S r c u) (hc : K.Bd s c)
    (hd : Pays s r a b d) (ht : Ev (0 < T)) :
    ToneT K m (d+e) (fun p i j => act (piece u T) (g p i j)) := by
  by_cases h : K.Lo a T ∧ K.Bd b T
  · have hcost : K.Bd d (c * T ^ r) := by
      rcases hd with hd|hd <;> dominance only [hc, h, ht, hd]
    have hs := shell_of (s_piece hu T) ht (ht.mono fun ht _ _ => piece_supp ht) hcost
    exact hs.tone hg.tone
  refine tone_negl hg.band hA hB (s_piece hu T) hc.modt ?_ _
  intro x k ha hb
  by_contra hh
  have hp : Ev (T/2 ≤ wt k ∧ wt k ≤ 2*T) := by
    evt [ht, Ev.not_iff.mpr hh] with ht hh
    exact piece_supp (z := (x, lat k)) ht hh
  apply h
  constructor <;> dominance only [hp.mono And.left, hp.mono And.right, ht, ha, hb]

lemma tone_act (hg : PriceT K a b m e g) (hA : Few K A) (hB : Few K B)
    (hu : (std K).S r c u) (hc : K.Bd s c)
    (hd : Pays s r a b d) :
    ToneT K m (e+d) (fun p i j => act u (g p i j)) := by
  obtain ⟨ht, hj⟩ := K.dyadic_index (d := max (b+1) 0) (le_max_right _ _)
  let j : ℋ ℕ := DSS.index (K.val ^ (max (b+1) 0))
  have ht : K.Lo (b+1) ((2:ℝ)^j) := ht.lo.mono (le_max_left _ _)
  have hs : ToneT K m (e+d) (fun p i l x =>
      ∑ t ∈ Finset.range (j+1), act (piece u (2^t)) (g p i l) x) := by
    rw [add_comm, ← zero_add (d+e)]
    refine ToneT.finsetSum
      (u := fun t p i l => act (piece u (2^t)) (g p i l)) ?_
      (fun t _ => tone_piece hg hA hB hu hc hd (Ev.all (pow_pos (by norm_num) _)))
    simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
    exact hj.add (by dominance only)
  refine (hs.add (tone_negl hg.band hA hB (s_tail hu (2^j)) hc.modt ?_ _)).congr ?_
  · intro x k _ hb
    have ht' : Ev (0 < (2:ℝ)^j) := Ev.all (pow_pos (by norm_num) _)
    have hz : Ev (wt k ≤ (2:ℝ)^j) := by dominance only [ht, ht', hb]
    evt [hz]
    simp [tail, low_one (z := (x, lat k)) hz]
  · exact array_ext fun p i l => (act_expansion hu (hg.band p i l) j).mono funext

/-! ## First partials and recovery -/

def grad (i : Fin 4) : Symb 4 := fun z => Complex.I * z.2 i

lemma grad_sym (K : Scale) (i : Fin 4) : (std K).S 1 1 (grad i) := by
  simpa only [zero_add, mul_one] using! (Plan.S.const Complex.I).mul ((std K).s_coord i).ofReal

lemma grad_fc (h : K.BandT a b f) :
    Ev (∀ i x k, fc (pd i f) k = grad i (x, lat k) * fc f k) := by
  evt [h.reg.per, h.reg.contDiff 1] with hp hc
  intro i x k
  rw [fc_pd hp (by simpa using hc)]
  simp [dp, grad, lat]

lemma act_grad (h : K.BandT a b f) (i : Fin 4) :
    Ev (act (grad i) f = pd i f) := by
  evt [(h.pd i).reg.syn_fc, grad_fc h] with hs he
  funext x
  rw [act, show (fun k => grad i (x, lat k)) * fc f = fc (pd i f)
    from funext fun k => (he i x k).symm, hs.2]

-- Recover from the full first jet: use (1,-iξ)/⟨ξ⟩² on (1,iξ).

def baseDual : Symb 4 :=
  fun z => Complex.ofReal (br z.2 ^ (-2:ℝ))

def dualGrad (i : Fin 4) : Symb 4 := baseDual * (-grad i)

lemma base_sym (K : Scale) : (std K).S (-2) 1 baseDual :=
  ((std K).s_weight (-2)).ofReal

lemma dual_sym (K : Scale) (i : Fin 4) : (std K).S (-1) 1 (dualGrad i) := by
  have h := (base_sym K).mul (grad_sym K i).neg
  norm_num only [mul_one] at h
  exact h

lemma duality (z : X 4 × X 4) :
    ∑ i, dualGrad i z * grad i z + baseDual z = 1 := by
  simp only [dualGrad, grad, Pi.mul_apply, Pi.neg_apply]
  have he (u : ℂ) : baseDual z * -(Complex.I*u) * (Complex.I*u) = baseDual z * (u*u) := by
    linear_combination -baseDual z * u * u * Complex.I_sq
  simp only [he, ← Finset.mul_sum]
  rw [add_comm, ← mul_one_add]
  unfold baseDual
  have h : (1 + ∑ i, (z.2 i : ℂ) * z.2 i) = ((br z.2 ^ 2 : ℝ) : ℂ) := by
    simp [sq_br, dotProduct]
  rw [h, ← Complex.ofReal_mul, Real.rpow_neg (br_pos _).le, Real.rpow_two,
    inv_mul_cancel₀ (pow_ne_zero 2 (br_pos _).ne'), Complex.ofReal_one]

lemma duality_act (h : K.BandT a b f) :
    Ev (∀ x, (∑ i, act (dualGrad i) (pd i f) x) + act baseDual f x = f x) := by
  have hs (i : Fin 4) := act_hasSum (dual_sym K i) (h.pd i)
  evt [grad_fc h, act_hasSum (base_sym K) h, Ev.forall_finite.mpr hs, h.reg.syn_fc] with he hr hs hf
  intro x
  rw [show f x = syn (fc f) x from congrFun hf.2.symm x]
  have E := (hasSum_sum (s := Finset.univ) (fun i _ => hs i x)).add (hr x)
  have hei (k : Z 4) (i : Fin 4) :
      wave (lat k) x * dualGrad i (x, lat k) * fc (pd i f) k =
      wave (lat k) x * (dualGrad i (x, lat k) * grad i (x, lat k)) * fc f k := by
    rw [he i x k]; ring
  simp only [hei, ← Finset.sum_mul, ← Finset.mul_sum, ← add_mul, ← mul_add, duality, mul_one] at E
  exact E.tsum_eq.symm

lemma tone_recover (hg : PriceT K a b m e g) (hA : Few K A) (hB : Few K B)
    (hd : ∀ l, PriceT K a b m e (fun p i j => pd l (g p i j))) :
    ToneT K m (e-a) g := by
  rw [sub_eq_add_neg]
  have hone : K.Bd 0 (1 : ℋ ℝ) := by dominance only
  have pay : Pays 0 (-1) a b (-a) := .inr ⟨by norm_num, by simp⟩
  have hs := ToneT.sum (u := fun l p i j => act (dualGrad l) (pd l (g p i j)))
    (fun l => tone_act (hd l) hA hB (dual_sym K l) hone pay)
  have hr := tone_act hg hA hB ((base_sym K).order (by norm_num)) hone pay
  exact (hs.add hr).congr (array_ext fun p i j => (duality_act (hg.band p i j)).mono funext)

-- end internal

end First.Unary
end

public section
namespace First
open scoped StableAttractors.Price

open Stat

variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {a b : ℝ} {m : Mode} {e : ℝ} {f : ℋ (P → A → B → X 4 → E)}
variable {r s : ℝ} {c : ℋ ℝ} {u : ℋ (PDO.Symb 4)}

namespace PriceT
open Torus

variable {K : Scale}

-- begin internal

open Unary

-- end internal

/-- A standard torus PDO of order r has (additional) cost max (ra) (rb),
plus symbol price s. -/
theorem op {f : ℋ (P → A → B → X 4 → ℂ)}
    (hf : PriceT K a b m e f) (hA : Few K A) (hB : Few K B)
    (hu : (DSS.standard K.g).plan.S r c u) (hc : K.Bd s c) :
    PriceT K a b m (e + s + max (r*a) (r*b))
      (fun p i j => syn (PDO.op 0 u (fc (f p i j)))) := /-impl-/ by
  refine ⟨fun p i j => band_op (hf.band p i j) rfl hu hc.modt, ?_⟩
  rw [add_assoc]
  exact (tone_act hf hA hB hu hc (pays_max s r a b)).congr
    (array_ext fun p i j => (act_eq hu (hf.band p i j)).mono Eq.symm)

-- begin internal

omit [FiniteDimensional ℝ E] in
private lemma pd_clm_event {f : ℋ (X 4 → E)} (hf : K.BandT a b f)
    (L : E →L[ℝ] ℂ) (l : Fin 4) :
    Ev (pd l (fun y => L (f y)) = (fun x => L (pd l f x))) := by
  evt [hf.reg.contDiff 1] with hc
  exact funext fun x => pd_clm _ _ (hc.differentiable (by simp) x)

-- end internal

/-- Partial derivative price cost ≤ upper frequency label. -/
theorem pd (hf : PriceT K a b m e f) (hA : Few K A) (hB : Few K B) (l : Fin 4) :
    PriceT K a b m (e + b) (fun p i j => pd l (f p i j)) := /-impl-/ by
  refine ⟨fun p i j => (hf.band p i j).pd l, ToneT.of_scalar fun L => ?_⟩
  refine (tone_act (s := 0) (hf.clm L) hA hB (grad_sym K l)
    (by dominance only) (.inl ⟨by norm_num, by simp⟩)).congr ?_
  refine array_ext fun p i j => ?_
  evt [act_grad ((hf.clm L).band p i j) l, pd_clm_event (hf.band p i j) L l] with ha he
  exact ha.trans he

/-- From full first jet at price e, recover with gain a. -/
theorem of_jet (hf : PriceT K a b m e f) (hA : Few K A) (hB : Few K B)
    (hp : ∀ l : Fin 4, PriceT K a b m e (fun p i j => StableAttractors.pd l (f p i j))) :
    PriceT K a b m (e - a) f := /-impl-/ by
  refine ⟨hf.band, ToneT.of_scalar fun L =>
    tone_recover (hf.clm L) hA hB (fun l => ((hp l).clm L).congr ?_)⟩
  exact array_ext fun p i j => (pd_clm_event (hf.band p i j) L l).mono Eq.symm

end PriceT

variable [Run]
attribute [local instance] Run.curr

-- begin internal

open Unary Torus

omit [Run] in
private lemma ready (r : ℝ) : DSS.Ready 4 r (9+max r 0) := by
  unfold DSS.Ready; norm_num

private lemma op_loc {R : DSS.Regime} {f : ℋ (X 4 → E)} (hf : Packet a b f)
    (hu : R.S r c u) (hre : Ev (DSS.realSym u))
    (t : ℋ ℤ) (L : E →L[ℝ] ℂ) :
    Ev (fc (L ∘ DSS.loc DSS.χ t (DSS.op u f)) =
      PDO.op 0 (DSS.model DSS.χ t u) (fc (L ∘ DSS.loc DSS.χBig t f))) := by
  evt [hu.loc_χ (E := E) hre (ready r), hf.has (9+max r 0)] with hl hf
  exact hl t per _ L hf

private lemma band_loc_output {R : DSS.Regime} {f : ℋ (X 4 → E)} (hf : Packet a b f)
    (hR : R.g = N.g) (hu : R.S r c u) (hc : N.Modt c)
    (hre : Ev (DSS.realSym u)) (he : Ev (DSS.echoSym per u)) (t : ℋ ℤ) :
    N.BandT a b (DSS.loc DSS.χ t (DSS.op u f)) := by
  refine .of_scalar fun L => ?_
  have hb := (hf.loc DSS.window_χBig t).clm L
  have hm := hu.model DSS.window_χ t
  have hs := hm.op_has 0 (k := 3+r) (u := fc (L ∘ DSS.loc DSS.χBig t f)) (by
    change Ev ((torR 4 1).Has _ _)
    simpa only [torR_one] using! (envelope hb).2.has (3+r))
  have ho := (hu.bound hre he (ready r) (hf.has _) (hf.has 0)).1
  change N.BandT a b (L ∘ _)
  change N.BandT a b (L ∘ _) at hb
  refine (band_op hb hR hm hc).congr ?_
  evt [hs, ho, op_loc hf hu hre t L] with hs ho eq
  rw [show R.plan.R = 1 from rfl, torR_one, ← eq] at hs
  have hl := (ho.loc DSS.window_χ t).clm L
  rw [← eq]
  exact syn_fc hl.per hl.cont (hs.tor_summable (by push_cast; linarith))

-- end internal

/-- A (real, DSS-compatible) PDO in any admissible regime preserves packet bands. -/
theorem Packet.op_any {f : ℋ (X 4 → E)} (hf : Packet a b f)
    {R : DSS.Regime} (hR : R.g = N.g)
    (hu : R.S r c u) (hc : N.Modt c)
    (hre : Ev (DSS.realSym u)) (he : Ev (DSS.echoSym per u)) :
    Packet a b (DSS.op u f) := /-impl-/ by
  refine ⟨band_loc_output hf hR hu hc hre he, ?_, Ev.all (DSS.op_zero _ _)⟩
  evt [hf.echo, he] with hf he
  exact hf.op he

theorem Packet.op {f : ℋ (X 4 → E)} (hf : Packet a b f)
    (hu : (DSS.standard N.g).S r c u) (hc : N.Modt c)
    (hre : Ev (DSS.realSym u)) (he : Ev (DSS.echoSym per u)) :
    Packet a b (DSS.op u f) := /-impl-/ hf.op_any rfl hu hc hre he

-- begin internal

open Filter

private lemma op_coeff_bound {f : ℋ (X 4 → E)} {T : ℋ ℝ}
    (hf : Packet a b f) (ht : Ev (0 < T)) (hs : N.Mag s T)
    (hre : Ev (DSS.realSym u)) (t : ℋ ℤ) (L : E →L[ℝ] ℂ) :
    ∃ d, ∀ r : ℝ, (DSS.standard N.g).S r (T ^ (-r)) u →
      Bound N (-r) (d-s*r) (fc (L ∘ DSS.loc DSS.χ t (DSS.op u f))) := by
  obtain ⟨d, hd⟩ := (envelope ((hf.loc DSS.window_χBig t).clm L)).2.bound 0
  refine ⟨d, fun r hu => ?_⟩
  change Bound _ _ _ (fc (L ∘ _)) at hd
  obtain ⟨C, hc, h⟩ := hd.op (s := -(s*r)) rfl (hu.model DSS.window_χ t) (by dominance only [hs, ht])
  refine ⟨C, ?_, ?_⟩
  · rw [sub_eq_add_neg, add_comm]
    exact hc
  · evt [h, op_loc hf hu hre t L] with h eq
    simpa only [zero_sub, ← eq] using h

-- end internal

/-- Lower the upper packet label via a PDO smoothing above a scale. -/
theorem Packet.op_upper {f : ℋ (X 4 → E)} {T : ℋ ℝ}
    (hf : Packet a b f) (ht : Ev (0 < T)) (hs : N.Mag s T)
    (hu : ∀ r ≤ 0, (DSS.standard N.g).S r (T ^ (-r)) u)
    (hre : Ev (DSS.realSym u)) (he : Ev (DSS.echoSym per u)) :
    Packet a (min b s) (DSS.op u f) := /-impl-/ by
  have h := hf.op (hu 0 le_rfl) (by dominance only [ht]) hre he
  rcases le_total b s with hbs|hbs
  · rwa [min_eq_left hbs]
  rw [min_eq_right hbs]
  refine ⟨fun t => .of_scalar fun L => ?_, h.echo, h.zero⟩
  have hb := (h.band t).clm L
  obtain ⟨d, hd⟩ := op_coeff_bound hf ht hs hre t L
  refine (Unary.band (envelope hb).1 ⟨d, ?_⟩).congr (hb.reg.syn_fc.mono And.right)
  exact (eventually_ge_atTop 0).mono fun r hr => by
    simpa using! hd (-r) (hu _ (neg_nonpos.mpr hr))

/-- Raise the lower packet label via a PDO cheap as an operator of arbitrary
positive order. -/
theorem Packet.op_lower {f : ℋ (X 4 → E)} {T : ℋ ℝ}
    (hf : Packet a b f) (ht : Ev (0 < T)) (hs : N.Mag s T)
    (hu : ∀ r, 0 ≤ r → (DSS.standard N.g).S r (T ^ (-r)) u)
    (hre : Ev (DSS.realSym u)) (he : Ev (DSS.echoSym per u)) :
    Packet (max a s) b (DSS.op u f) := /-impl-/ by
  have h := hf.op (hu 0 le_rfl) (by dominance only [ht]) hre he
  rcases le_total s a with has|has
  · rwa [max_eq_left has]
  rw [max_eq_right has]
  refine ⟨fun t => .of_scalar fun L => ?_, h.echo, h.zero⟩
  have hb := (h.band t).clm L
  obtain ⟨d, hd⟩ := op_coeff_bound hf ht hs hre t L
  exact (Unary.band ⟨d, (eventually_ge_atTop 0).mono fun r hr => hd r (hu r hr)⟩
    (envelope hb).2).congr (hb.reg.syn_fc.mono And.right)

-- begin internal

private lemma via_loc (hf : Price a b m e f) (hA : Few N A) (hB : Few N B)
    (hc : N.Bd s c) {d : ℝ}
    (hd : Pays s r a b d)
    {g : ℋ (P → A → B → X 4 → E)}
    (hg : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), Packet a b (g p i j))
    (hl : ∀ t : ℋ ℤ, ∃ v : ℋ (PDO.Symb 4), (std N).S r c v ∧
      ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B) (L : E →L[ℝ] ℂ),
        Ev (fc (L ∘ DSS.loc DSS.χ t (g p i j)) =
          PDO.op 0 v (fc (L ∘ DSS.loc DSS.χBig t (f p i j))))) :
    Price a b m (e+d) g := by
  refine ⟨hg, fun t => ToneT.of_scalar fun L => ?_⟩
  obtain ⟨v, hv, hl⟩ := hl t
  have hy := (hf.loc DSS.window_χBig t).clm L
  refine (tone_act hy hA hB hv hc hd).congr (array_ext fun p i j => ?_)
  evt [act_eq hv (hy.band p i j), hl p i j L,
    (((hg p i j).band t).clm L).reg.syn_fc] with hx hl hr
  rw [← hx]
  simp only [Function.comp_def] at hl
  rw [← hl, hr.2]

private lemma Price.op_endpoint (hf : Price a b m e f) (hA : Few N A) (hB : Few N B)
    (hu : (DSS.standard N.g).S r c u) (hc : N.Bd s c)
    (hre : Ev (DSS.realSym u)) (he : Ev (DSS.echoSym per u))
    {d : ℝ} (hd : Pays s r a b d) :
    Price a b m (e+d) (fun p i j => DSS.op u (f p i j)) :=
  via_loc hf hA hB hc hd (fun p i j => (hf.packet p i j).op hu hc.modt hre he)
    fun t => ⟨_, hu.model DSS.window_χ t,
      fun p i j L => op_loc (hf.packet p i j) hu hre t L⟩

-- end internal

/-- Price for a standard DSS PDO, as on the torus. -/
theorem Price.op (hf : Price a b m e f) (hA : Few N A) (hB : Few N B)
    (hu : (DSS.standard N.g).S r c u) (hc : N.Bd s c)
    (hre : Ev (DSS.realSym u)) (he : Ev (DSS.echoSym per u)) :
    Price a b m (e + s + max (r*a) (r*b)) (fun p i j => DSS.op u (f p i j)) := /-impl-/ by
  rw [add_assoc]
  exact hf.op_endpoint hA hB hu hc hre he (pays_max s r a b)

/-- Price for the composition formula error, saving an order. -/
theorem Price.op_comp (hf : Price a b m e f) (hA : Few N A) (hB : Few N B)
    {r' s' : ℝ} {c' : ℋ ℝ} {u' : ℋ (PDO.Symb 4)}
    (hu : (DSS.standard N.g).S r c u) (hc : N.Bd s c)
    (hre : Ev (DSS.realSym u)) (he : Ev (DSS.echoSym per u))
    (hu' : (DSS.standard N.g).S r' c' u') (hc' : N.Bd s' c')
    (hre' : Ev (DSS.realSym u')) (he' : Ev (DSS.echoSym per u')) :
    Price a b m (e + s + s' + max ((r+r'-1)*a) ((r+r'-1)*b))
      (fun p i j => DSS.op u (DSS.op u' (f p i j)) - DSS.op (u * u') (f p i j)) := /-impl-/ by
  rw [add_assoc e s s', add_assoc]
  refine via_loc hf hA hB (hc.mul hc') (pays_max _ (r+r'-1) a b) ?_ ?_
  · intro p i j
    have h := hf.packet p i j
    refine ((h.op hu' hc'.modt hre' he').op hu hc.modt hre he).sub
      (h.op (hu.mul hu') (hc.mul hc').modt ?_ ?_)
    · evt [hre, hre']
      exact hre.mul hre'
    · evt [he, he']
      exact he.mul he'
  intro t
  let s₀ := 9 + max r 0 + max r' 0
  have hrdy : DSS.Ready 4 r' s₀ ∧ DSS.Ready 4 r (s₀-r') := by
    unfold DSS.Ready s₀
    push_cast
    constructor <;> price only
  obtain ⟨v, hv, h⟩ := hu.loc_rem (E := E) hu' hre hre' hrdy.1 hrdy.2 t
  rw [show (DSS.standard N.g).ρ - (DSS.standard N.g).δ = 1 from sub_zero _] at hv
  refine ⟨v, hv, fun p i j L => ?_⟩
  evt [h, (hf.packet p i j).has s₀] with h hf
  exact h _ _ _ hf

theorem Price.comm (hf : Price a b m e f) (hA : Few N A) (hB : Few N B)
    {r' s' : ℝ} {c' : ℋ ℝ} {u' : ℋ (PDO.Symb 4)}
    (hu : (DSS.standard N.g).S r c u) (hc : N.Bd s c)
    (hre : Ev (DSS.realSym u)) (he : Ev (DSS.echoSym per u))
    (hu' : (DSS.standard N.g).S r' c' u') (hc' : N.Bd s' c')
    (hre' : Ev (DSS.realSym u')) (he' : Ev (DSS.echoSym per u')) :
    Price a b m (e + s + s' + max ((r+r'-1)*a) ((r+r'-1)*b))
      (fun p i j => DSS.op u (DSS.op u' (f p i j)) - DSS.op u' (DSS.op u (f p i j))) := /-impl-/ by
  have h := hf.op_comp hA hB hu hc hre he hu' hc' hre' he'
  have h' := hf.op_comp hA hB hu' hc' hre' he' hu hc hre he
  rw [add_right_comm e s' s, add_comm r' r] at h'
  refine (h.sub h').congr (Ev.all ?_)
  intro
  funext p i j x
  rw [mul_comm u' u]
  exact sub_sub_sub_cancel_right _ _ _

open TopologicalSpace

theorem op_continuous [∀ [Cur], TopologicalSpace P] (hp : Ev (FirstCountableTopology P))
    {u : ℋ (P → PDO.Symb 4)} {f : ℋ (P → X 4 → E)}
    (r : ℝ) (hu : ∀ p : ℋ P, ∃ c : ℋ ℝ, N.Modt c ∧ (DSS.standard N.g).S r c (u p))
    (huc : Ev (∀ x, x ≠ 0 → ∀ ξ, Continuous (fun p => u p (x, ξ))))
    (hf : ∀ p : ℋ P, N.Reg (f p)) (hfc : Ev (Continuous f)) :
    Ev (Continuous (fun p => DSS.op (u p) (f p))) := /-impl-/ by
  have ht : Ev (∀ p, DSS.Temper r (N.val ^ N.val) (u p)) := by
    refine Ev.forall_dep.mpr fun p => ?_
    obtain ⟨c, ⟨b, hc⟩, hu⟩ := hu p
    obtain ⟨C, hC, h⟩ := hu.temper
    change N.g.Dom C c at hC
    have hh : Ev (C ≤ N.val ^ (b+1)) := by dominance only [hc, hC]
    evt [hh, h, N.large (b+1)] with hh h hl
    refine ⟨h.cont, fun z hz => (h.bound z hz).trans (mul_le_mul_of_nonneg_right
      (hh.trans (Real.rpow_le_rpow_of_exponent_le N.one_lt.le hl))
      (Real.rpow_nonneg (br_pos _).le _))⟩
  obtain ⟨d, _, hb⟩ := Tile.uniformUb hf (9+max r 0)
  evt [hp, huc, ht, hfc, hb]
  refine continuous_iff_continuousAt.mpr fun p => DSS.op_tendsto _ (ready r)
    (fun x hx ξ => (huc x hx ξ).continuousAt)
    (fun x _ => (continuous_pi_iff.mp hfc x).continuousAt)
    (Eventually.of_forall ht) ⟨d, Eventually.of_forall hb⟩

/-- Price for length-scaled partial derivative words. -/
theorem Price.pds (hf : Price a b m e f) (hA : Few N A) (hB : Few N B) (w : List (Fin 4)) :
    Price a b m (e + b*w.length)
      (fun p i j x => len x ^ w.length • pds w (f p i j) x) := /-impl-/ by
  refine (hf.op_endpoint (s := 0) hA hB ((DSS.standard N.g).s_pds w) (by dominance only)
    (Ev.all fun _ _ ξ => (conj_pdsSymbol w ξ).symm)
    (Ev.all (fun _ _ => rfl)) (.inl ⟨by positivity, by rw [zero_add, mul_comm]⟩)).congr ?_
  refine array_ext fun p i j => ?_
  evt [(hf.packet p i j).has (9+max (w.length:ℝ) 0), (hf.packet p i j).zero] with hh hz
  funext x
  by_cases hx : x = 0
  · subst x
    rw [DSS.op_zero]
    cases w <;> simp [hz, len]
  exact DSS.op_freq w (ready _) hh hx (pdsSymbol_eq w)

end First

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

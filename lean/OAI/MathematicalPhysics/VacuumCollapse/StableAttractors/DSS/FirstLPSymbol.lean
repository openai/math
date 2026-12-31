module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPTemper
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPMask -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriodize -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierEuclid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Symbols for punctured-space quantization

Three basic families here:
* Dyadic cutoff symbols. Estimates with variable order costed at
  the cutoff frequency.
* Drawing a symbol to a torus patch. Main point: the joint
  position-frequency coordinate change respects the derivative
  costs; see `unrolled`.
* Masking. Main result `Regime.S.masked_sub`: convolution with the
  Fourier transform of the kernel cutoff changes the symbol by
  a smoothing symbol. Thus `model` on the torus is close to `draw`.

The `LPCore` namespace is auxiliary
(`hat` = Fourier transform of `mask`, needed in the next file).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

set_option autoImplicit false

open scoped Dominance

open scoped Accelerate FastAdditive
open PDO (Symb)
open Torus (br cvol ft)
open Filter MeasureTheory Set
open scoped Topology ContDiff

variable {d : ℕ} {m : ℝ} {r : Regime} {c : ℋ ℝ} {a : ℋ (Symb d)} {φ : X d → ℝ}

/-! ### Dyadic cutoffs -/

/- Basic facts on level, index, low pass, dyadic cutoff. -/

public theorem level_one (j : ℕ) : 1 ≤ level j := /-impl-/
  one_le_pow₀ (by norm_num)

public theorem level_succ (j : ℕ) : level (j+1) = level j * 2 := /-impl-/
  pow_succ ..

public theorem level_mono : StrictMono level := /-impl-/
  pow_right_strictMono₀ (by norm_num)

public theorem index_le {p : ℝ} (hp : 1 ≤ p) : level (index p) ≤ p := /-impl-/ by
  exact Nat.findGreatest_spec (P := fun j => level j ≤ p) (Nat.zero_le _) (by simpa [level])

public theorem index_large (p : ℝ) : p < level (index p) * 2 := /-impl-/ by
  rw [← level_succ]
  by_contra! h
  have h' : index p + 1 ≤ ⌊p⌋₊ := by
    apply Nat.le_floor
    apply le_trans _ h
    unfold level
    exact_mod_cast (Nat.lt_two_pow_self (n := index p + 1)).le
  exact Nat.not_succ_le_self (index p)
    (Nat.le_findGreatest (P := fun j => level j ≤ p) h' h)

public lemma low_inner {p : ℝ} (hp : 1 ≤ p) {z : X d × X d} (hz : len z.2 ≤ p) :
    lowSym p z = 1 := /-impl-/ by
  rw [lowSym, bump_one ((div_le_one (by positivity)).mpr hz), Complex.ofReal_one]

public lemma low_outer {p : ℝ} (hp : 1 ≤ p) {z : X d × X d} (hz : 2 * p ≤ len z.2) :
    lowSym p z = 0 := /-impl-/ by
  rw [lowSym, bump_zero ((le_div_iff₀ (by positivity)).mpr hz), Complex.ofReal_zero]

/-- Polynomial growth (in fact bounded). We state it in the low-pass
regime p ≥ 1 like other operator results, though this holds for any p. -/
public theorem low_temp (p : ℝ) (_hp : 1 ≤ p) : Temper 0 1 (lowSym p : Symb d) := /-impl-/ by
  constructor
  · intro z _
    exact Complex.continuous_ofReal.continuousAt.comp
      (bump_smooth.continuous.continuousAt.comp (by fun_prop))
  · intro z _
    rw [lowSym, bump, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
      Real.rpow_zero, one_mul]
    exact Real.smoothTransition.le_one _

public theorem dy_temp (j : ℕ) : Temper 0 1 (dySym j : Symb d) := /-impl-/ by
  cases j with
  | zero => exact low_temp _ le_rfl
  | succ j =>
    refine ⟨fun z hz => ((low_temp _ (level_one (j+1))).cont z hz).sub
      ((low_temp _ (level_one j)).cont z hz), fun z _ => ?_⟩
    rw [dySym, Pi.sub_apply, lowSym, lowSym, ← Complex.ofReal_sub, Complex.norm_real,
      Real.rpow_zero, one_mul, Real.norm_eq_abs]
    have h (s t : ℝ) : bump s - bump t ≤ 1 :=
      sub_le_iff_le_add.mpr ((Real.smoothTransition.le_one _).trans
        (le_add_of_nonneg_right (Real.smoothTransition.nonneg _)))
    exact abs_sub_le_iff.mpr ⟨h .., h ..⟩

public theorem low_real (p : ℝ) : realSym (lowSym p : Symb d) := /-impl-/
  fun _ _ ξ => by simp [lowSym]

public theorem dy_real (j : ℕ) : realSym (dySym j : Symb d) := /-impl-/ by
  cases j
  · exact low_real _
  · exact (low_real _).sub (low_real _)

public theorem low_echo (k : ℕ) (p : ℝ) : echoSym k (lowSym p : Symb d) := /-impl-/
  fun _ _ => rfl

public theorem dy_echo (k j : ℕ) : echoSym k (dySym j : Symb d) := /-impl-/
  by cases j <;> exact fun _ _ => rfl

/- The order estimates. -/

section

variable {p : ℋ ℝ}

public theorem Regime.low (r : Regime) (hp : Ev (1 ≤ p)) (hm : m ≤ 0) :
    r.S m (p ^ (-m)) (lowSym (d := d) p) := /-impl-/ by
  intro z _
  by_cases hz : Ev (len z.2 ≤ 2*p)
  · have hq : Ev (br z.2 ≤ 3*p) := by
      evt [hp, hz]; exact (Torus.br_le _).trans (by linarith)
    have h : r.g.Sym ⊤ (fun y => p⁻¹ • y.2) z (r.cap z) 1 :=
      ((Gauge.Sym.const .refl).smul (r.sym_k z)).mono
        (by dominance only [hp, hq, br_facts z])
    have hs : r.g.Safe (Metric.closedBall 0 2) (p⁻¹ • z.2) := by
      apply Gauge.Safe.of_compact (isCompact_closedBall ..)
      evt [hp, hz]
      apply mem_closedBall_zero_iff.mpr
      refine (norm_le_len _).trans ?_
      rwa [len_smul, abs_of_pos (by positivity), mul_comm, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
    apply (((h.smooth (fun _ _ => (bump_len 1).contDiffAt) hs).clm Complex.ofRealCLM).mono
      (by dominance only [hq, hp, hm, br_facts z])).congr
    evt [hp]
    exact .of_forall fun _ => by simp [lowSym, abs_of_pos (show 0 < p by positivity),
      div_eq_inv_mul]
  · apply Gauge.Sym.zero.congr
    evt [hp, Ev.not_iff.mpr hz] with hp h
    exact ((continuous_len.comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds (not_le.mp h))).mono fun _ h => low_outer hp h.le

public theorem Regime.high (r : Regime) (hp : Ev (1 ≤ p)) (hm : 0 ≤ m) :
    r.S m (p ^ (-m)) (1 - lowSym (d := d) p) := /-impl-/ by
  intro z hz₀
  by_cases hz : Ev (p ≤ len z.2)
  · have h : r.g.Sym ⊤ (lowSym p) z (r.cap z) 1 := by simpa using r.low hp le_rfl z hz₀
    exact ((Gauge.Sym.fixed 1).sub h).mono
      (by dominance only [hp, hm, hz.mono fun h => h.trans (Torus.len_le_br _), Regime.br_facts z])
  · apply Gauge.Sym.zero.congr
    evt [hp, Ev.not_iff.mpr hz] with hp h
    exact ((continuous_len.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (not_le.mp h))).mono fun _ h => sub_eq_zero.mpr (low_inner hp h.le).symm

public theorem Regime.dy (r : Regime) (j : ℋ ℕ) (m : ℝ) :
    r.S m (level j ^ (-m)) (dySym (d := d) j) := /-impl-/ by
  have hp : Ev (1 ≤ level j) := Ev.all (level_one _)
  by_cases hz : Ev (j = 0)
  · have h := Regime.low (d := d) r hp (min_le_right m 0)
    have h1 : Ev (level j = 1) := hz.mono fun e => by rw [e, level, pow_zero]
    apply (h.mono (min_le_left ..) (by dominance only [h1])).congr
    evt [hz, h1]
    rw [h1, hz, dySym]
    simp
  · let k : ℋ ℕ := j-1
    have hk : Ev (j = k + 1) := (Ev.not_iff.mpr hz).mono fun h => by dsimp [k]; omega
    have hq : Ev (1 ≤ level k) := Ev.all (level_one _)
    have he : Ev (level j = level k * 2) := hk.mono fun h => (congrArg level h).trans (level_succ _)
    have hd : r.g.Dom (level k ^ (-m)) (level j ^ (-m)) := by dominance only [he, hp, hq]
    rcases le_total m 0 with hm | hm
    · apply ((Regime.low r hp hm).sub ((Regime.low r hq hm).mono le_rfl hd)).congr
      evt [hk]; rw [hk, dySym]; simp
    · apply (((Regime.high r hq hm).mono le_rfl hd).sub (Regime.high r hp hm)).congr
      evt [hk]; rw [hk, dySym, sub_sub_sub_cancel_left]; simp

end

/-! ### Polynomial growth -/

-- begin internal

lemma cont (ha : r.S m c a) :
    Ev (∀ z, z.1 ≠ 0 → ContinuousAt a z) :=
  Ev.forall_imp.mpr fun z hz => (ha z hz).uc.continuous

-- end internal

/-- Uniform polynomial growth on the punctured space-times-frequency domain. -/
public theorem Regime.S.temper (ha : r.S m c a) :
    ∃ C : ℋ ℝ, r.g.Dom C c ∧ Ev (Temper m C a) := /-impl-/ by
  obtain ⟨b, hb, hu⟩ := Gauge.Dom.uniform (x := a) (p := fun z => z.1 ≠ 0)
    (a := fun z => c * br z.2 ^ m) fun z hz => (ha z hz).val
  refine ⟨b*|c|, by dominance only [hb], ?_⟩
  evt [cont ha, hu] with hc hu
  exact ⟨hc, fun z hz => by
    simpa only [abs_mul, abs_of_pos (show 0 < br z.2 ^ m by positivity), mul_assoc] using hu.2 z hz⟩

/-! ### Reading the symbol in a torus patch -/

-- begin internal

def sheetCap (r : Regime) (ξ : X d) : PDO.Letter d → ℝ :=
  Sum.elim (fun _ => br ξ ^ r.δ) (fun _ => br ξ ^ (-r.ρ))

def chart (i : ℤ) (z : X d × X d) : X d × X d :=
  ((2 : ℝ)^i • z.1, len z.1 • z.2)

lemma br_scale (g : Gauge) (ξ : ℋ (X d)) {s : ℋ ℝ} (hs : g.Safe (Ioi 0) s) :
    g.Dom (br (s • ξ)) (br ξ) ∧ g.Dom (br ξ) (br (s • ξ)) := by
  have h (y : ℋ (X d)) {t : ℋ ℝ} (ht : g.Dom t 1) : g.Dom (br (t • y)) (br y) := by
    have hm : g.Dom (max 1 |t|) 1 := .max .refl ht.abs_left
    dominance only [hm, Ev.all (Torus.br_smul_le t y), Ev.all (Torus.br_pos (t • y))]
  have hi : g.Dom s⁻¹ 1 := by dominance only [hs.dom_one_left]
  refine ⟨h ξ hs.dom, (h _ hi).congr ?_⟩
  exact hs.mem.mono fun hp => by rw [inv_smul_smul₀ (ne_of_gt hp)]

variable (r) in
/-- The symbol estimate before periodization. The only subtlety
is the frequency part of `chart`, where we have to trade derivative
cost for size: naturally estimated at unit/`1/br` costs with size
`br`; its derivatives of positive order therefore also estimated
at `sheetCap` with size `br ^ ρ`, because `1-ρ ≤ δ`. -/
lemma unrolled (i : ℋ ℤ) {z : ℋ (X d × X d)}
    (hw : Window φ) (ha : r.S m c a) (hz : Ev (z.1 ∈ tsupport φ)) :
    r.g.Sym ⊤ (fun y => φ y.1 • a (chart i y)) z (sheetCap r z.2) (c * br z.2 ^ m) := by
  have hx := Gauge.Safe.of_compact (G := r.g) hw.compact hz
  have hs := hx.map continuous_len.continuousOn
    (t := Ioi 0) fun _ h => len_pos.mpr (hw.supp h).2
  have hl : Ev (0 < len z.1) := hs.mem
  have hb := Regime.br_facts z
  have hbr : r.g.Dom (br (chart i z).2) (br z.2) ∧ r.g.Dom (br z.2) (br (chart i z).2) :=
    br_scale _ _ hs
  have hh := Regime.br_facts (chart i z)
  have he : Ev (len (chart i z).1 = 2^i * len z.1) := by
    evt []
    simp only [chart, len_smul, abs_of_pos (show 0 < (2 : ℝ)^i by positivity)]
  have hy : Ev ((chart i z).1 ≠ 0) := by evt [hl, he]; rw [← len_pos, he]; positivity
  suffices h : r.g.Fits ⊤ (chart i) z (sheetCap r z.2) (r.cap (chart i z)) by
    have hφ : r.g.Sym ⊤ (fun y => φ y.1) z (sheetCap r z.2) 1 :=
      ((hx.sym fun _ _ => hw.smooth.contDiffAt).cost
        (fun _ => by dominance only [hb, r.δ_nonneg])).liftLeft
    exact (hφ.smul ((ha _ hy).comp h)).mono (by dominance only [hbr, hb, hh])
  apply Gauge.Fits.prodMk
  · have h : r.g.Drift ⊤ (fun y => (2 : ℝ)^i • y) z.1 (fun _ => br z.2 ^ r.δ)
          (2^i / br z.2 ^ r.δ) :=
      .of_linear ((2 : ℝ)^i • .id ℝ (X d)) fun j =>
        ((Gauge.Dom.refl (a := 2^i)).smul (.const (axis (X d) j))).trans
          (by dominance only [hb])
    exact h.liftLeft.fits fun _ => by dominance only [hbr, hb, hh, he, hl, hs.dom_one_left]
  · have hne : Ev (z.1 ≠ 0) := hl.mono fun hpos => len_pos.mp hpos
    have h : r.g.Drift ⊤ (fun y => len y.1 • y.2) z (sheetCap r z.2) (br z.2 ^ r.ρ) := by
      apply (((standard r.g).sym_len hne).smul ((standard r.g).sym_k z)).drift.reprice
      all_goals
        rintro (j | j) <;> dsimp [Regime.cap, standard, sheetCap] <;>
          dominance only [hl, hb, hs.dom_one_left, hs.dom, r.sum, r.ρ_le, r.δ_nonneg]
    exact h.fits fun _ => by dominance only [hbr, hb, hh]

lemma per (φ : X d → ℝ) (i : ℤ) (a : Symb d) (ξ : X d) :
    Torus.Per (fun x => draw φ i a (x, ξ)) :=
  Torus.per_roll (fun x => φ x • a (chart i (x, ξ)))

lemma mul_supp (f : X d → ℂ) : Function.support (fun x => φ x • f x) ⊆ tsupport φ :=
  fun _ h => subset_tsupport φ (smul_ne_zero_iff.mp h).1

-- end internal

public theorem draw_cube (hw : Window φ) (i : ℤ) (a : Symb d)
    {x : X d} (hx : x ∈ Torus.cube d) (ξ : X d) :
    draw φ i a (x, ξ) = φ x • a ((2 : ℝ) ^ i • x, len x • ξ) := /-impl-/
  Torus.roll_eqOn_cube ((mul_supp _).trans hw.in_cube) hx

-- begin internal

lemma vanish (i : ℤ) (a : Symb d) {z} (hz : z.1 ∉ Torus.orbit (tsupport φ)) :
    draw φ i a z = 0 := by
  by_contra h
  exact hz ((Torus.orbit_mono (mul_supp _)) (Torus.support_roll _ h))

-- end internal

/-- Same symbol bounds after drawing to a torus patch. -/
public theorem Regime.S.draw (ha : r.S m c a) (hw : Window φ) (i : ℋ ℤ) :
    r.plan.S m c (draw φ i a) := /-impl-/ by
  refine ⟨Ev.all (per _ _ _), ?_⟩
  intro z
  have ce : (fun [Cur] => r.plan.cap z.2) = (fun [Cur] => sheetCap r z.2) :=
    funext fun _ => funext fun j => by cases j <;> rfl
  rw [ce]
  change r.g.Sym ⊤ _ z _ (c * br z.2 ^ m)
  by_cases hz : Ev (z.1 ∈ Torus.orbit (tsupport φ))
  swap
  · apply Gauge.Sym.zero.congr
    evt [Ev.not_iff.mpr hz] with h
    exact (continuous_fst.continuousAt.eventually
      ((Torus.isClosed_orbit hw.compact).isOpen_compl.eventually_mem h)).mono
        fun _ hy => vanish _ _ hy
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp hz
  let v : ℋ (X d × X d) := (Torus.step k, 0)
  have hh := unrolled r i (z := z + v) hw ha hk
  simp only [Prod.snd_add, v, add_zero] at hh
  apply hh.translate.congr
  evt [hk]
  have ht : ∀ᶠ y in 𝓝 z, y.1 + Torus.step k ∈ Torus.cube d := by
    exact (((continuous_fst.add continuous_const).norm).continuousAt.eventually
      (gt_mem_nhds (hw.supp hk).1)).mono fun _ hy => Torus.mem_cube_of_lt hy
  filter_upwards [ht] with y hy
  simp only [chart, Prod.fst_add, Prod.snd_add, add_zero]
  exact (per _ _ _ y.2 y.1 k).symm.trans (draw_cube hw _ _ hy _)

-- begin internal

lemma draw_sub (hw : Window φ) (i : ℤ) (a b : Symb d) :
    draw φ i a - draw φ i b = draw φ i (a-b) := by
  funext ⟨x, ξ⟩
  rw [Pi.sub_apply]
  apply (((per _ _ _ ξ).sub (per _ _ _ ξ)).map₂ (per _ _ _ ξ) Eq).of_cube (fun y hy => ?_) x
  rw [draw_cube hw _ _ hy, draw_cube hw _ _ hy,
    draw_cube hw _ _ hy, Pi.sub_apply, smul_sub]

-- end internal

/-! ### Moments of the mask transform

We need its decay (`hat_decay`), and that integration against `hat`
reads a polynomial at zero, up to normalization (`reads_tape`).
On monomials the latter is Fourier inversion applied to a derivative
of the mask (since the mask equals one on a neighborhood of zero).
-/

namespace LPCore

@[expose] public def hat (η : X d) : ℂ := ft (fun x => mask x) η

-- begin internal

lemma cmask (n : ℕ) : ContDiff ℝ n (fun x : X d => (mask x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (mask_smooth.of_le (WithTop.coe_le_coe.mpr le_top))

lemma cmask_compact : HasCompactSupport (fun x : X d => (mask x : ℂ)) :=
  (mask_compact (d := d)).comp_left (g := Complex.ofReal) Complex.ofReal_zero

lemma cmask_int (w : List (Fin d)) :
    Integrable (pds w (fun x => (mask x : ℂ))) :=
  (CBd.continuous_pds (cmask _) le_rfl).integrable_of_hasCompactSupport
    (CBd.compact_pds cmask_compact _)

-- end internal

public lemma continuous_hat : Continuous (hat (d := d)) := /-impl-/
  Torus.continuous_ft (cmask_int [])

public lemma hat_decay (d : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : X d, ‖hat η‖ ≤ C * br η ^ s := /-impl-/ by
  obtain ⟨n, hn⟩ := exists_nat_gt (-s)
  obtain ⟨C, hC, h⟩ := Torus.norm_ft_decay_compact (cmask (d := d) n) cmask_compact
  refine ⟨C, hC, fun η => (h η).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (Torus.one_le_br _) (neg_le.mp hn.le)

-- begin internal

def Reads (f : X d → ℂ) : Prop :=
  Integrable (fun η => hat η * f η) ∧ cvol d • (∫ η, hat η * f η) = f 0

lemma Reads.mul {f : X d → ℂ} (hf : Reads f) (c : ℂ) : Reads (fun η => f η * c) := by
  simpa only [Reads, ← mul_assoc, integral_mul_const, ← smul_mul_assoc, hf.2, and_true] using
    hf.1.mul_const c

lemma Reads.sum {ι : Type} (t : Finset ι) {f : ι → X d → ℂ} (hf : ∀ i ∈ t, Reads (f i)) :
    Reads (fun η => ∑ i ∈ t, f i η) := by
  simp only [Reads, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun i hi => (hf i hi).1, ?_⟩
  rw [integral_finsetSum _ (fun i hi => (hf i hi).1), Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => (hf i hi).2

lemma reads_symbol (w : List (Fin d)) : Reads (Torus.pdsSymbol w) := by
  let f : X d → ℂ := fun x => mask x
  have hc : ContDiff ℝ (d+1 : ℕ) (pds w f) :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      CAt.pds (cmask (d+1+w.length)).contDiffAt w (by simp)
  have hs := CBd.compact_pds cmask_compact w
  have e (η : X d) : hat η * Torus.pdsSymbol w η = ft (pds w f) η :=
    (mul_comm ..).trans (Torus.ft_pds w (cmask _) (fun v _ => cmask_int v) η).symm
  simp only [Reads, e]
  refine ⟨Torus.integrable_ft_compact hc hs, ?_⟩
  have h := congrFun (Torus.ift_ft_compact hc hs) 0
  rw [Torus.ift_eq, neg_zero, Torus.ft_zero] at h
  have hm : f =ᶠ[𝓝 0] fun _ => 1 :=
    mask_one.mono fun x hx => by simp only [f, hx, Complex.ofReal_one]
  rw [h, pds_congr w hm]
  cases w
  · rfl
  · rw [pds_const_of_ne_nil _ (by simp), Torus.pdsSymbol_cons]
    simp

lemma reads_monomial (n : ℕ) (a : Fin n → Fin d) :
    Reads (fun η => ((∏ i, η (a i) : ℝ) : ℂ)) := by
  have e : (fun η : X d => ((∏ i, η (a i) : ℝ) : ℂ)) =
      fun η => Torus.pdsSymbol (List.ofFn a) η * (Complex.I ^ n)⁻¹ := by
    funext η
    rw [Torus.pdsSymbol_eq, List.length_ofFn, List.map_ofFn, List.prod_ofFn, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero n Complex.I_ne_zero), one_mul]
    rfl
  rw [e]
  exact (reads_symbol _).mul _

lemma Reads.smul {f : X d → ℂ} (hf : Reads f) (c : ℝ) : Reads (fun η => c • f η) := by
  simp_rw [Complex.real_smul, mul_comm (c : ℂ)]
  exact hf.mul _

lemma reads_tape {n : ℕ} (t : Tape (Fin d) ℂ n) : Reads t.eval := by
  unfold Tape.eval HTape.eval
  apply Reads.sum
  intro i _
  apply Reads.smul
  apply Reads.sum
  intro a _
  simp only [Complex.real_smul]
  exact (reads_monomial _ _).mul _

def poly (n : ℕ) (a : Symb d) (z : X d × X d) : Tape (Fin d) ℂ n :=
  tape n (fun ξ => a (z.1, ξ)) z.2

def residue (n : ℕ) (a : Symb d) (z : X d × X d) (η : X d) :=
  a (z.1, z.2+η) - (poly n a z).eval η

def rem (n : ℕ) (a : Symb d) (z : X d × X d) (η : X d) :=
  hat η * residue n a z η

lemma rem_formula (n : ℕ) (a : Symb d) (z : X d × X d)
    (h : Integrable (rem n a z)) :
    (masked a - a) z = cvol d • ∫ η, rem n a z η := by
  have hh := reads_tape (poly n a z)
  have e : masked a z = cvol d •
      ∫ η, rem n a z η + hat η * (poly n a z).eval η := by
    simp_rw [rem, residue, mul_sub, sub_add_cancel]
    rfl
  rw [integral_add h hh.1, smul_add, hh.2, poly, Tape.eval_zero, value_tape] at e
  rw [Pi.sub_apply, e, add_sub_cancel_right]

/-! ### Masking changes the symbol by a smoothing term

To estimate the masked-minus-original symbol, first subtract a
frequency Taylor polynomial under the integral (`rem_formula`).
Apply `sym_taylor` to control the residue and all its derivatives to
the improved order via the top frequency derivatives (`rem_est`).
Frequency shifts by η cost polynomial losses in `br η` (`shifted`);
the decay of `hat` more than absorbs this. Now integrate the estimates.
-/

lemma shift (g : Gauge) (ξ η : ℋ (X d)) {t : ℋ ℝ} (ht : Ev (t ∈ Icc 0 1)) (s : ℝ) :
    g.Dom (br (ξ+t • η) ^ s) (br η ^ |s| * br ξ ^ s) := by
  suffices h : g.Dom (br (ξ+t • η) ^ s) ((2 : ℝ)^|s| * (br η ^ |s| * br ξ ^ s)) from
    h.trans (by dominance only)
  apply Gauge.Dom.of_le
  evt [ht]
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← mul_assoc,
    ← Real.mul_rpow (by positivity) (by positivity)]
  apply (Torus.br_shift (ξ+t • η) ξ s).trans
  rw [add_sub_cancel_left]
  gcongr
  simpa [abs_of_nonneg ht.1, ht.2] using Torus.br_smul_le t η

lemma pdks (ha : r.S m c a) (w : List (Fin d)) :
    r.S (m - w.length*r.ρ) c (pds (w.map Sum.inr) a) := by
  induction w with
  | nil => simpa using ha
  | cons i w ih =>
    simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub]
      using! ih.pdk i

lemma slice (ha : r.S m c a) (w : List (Fin d)) :
    r.S (m - w.length*r.ρ) c (fun z => pds w (fun ξ => a (z.1, ξ)) z.2) := by
  apply (pdks ha w).congr
  exact Ev.forall_imp.mpr fun z hz =>
    ((ha z hz).uc w.length le_top).mono fun hr => (pds_right w hr).symm

lemma shifted (ha : r.S m c a) {z : ℋ (X d × X d)} (hz : Ev (z.1 ≠ 0))
    (η : ℋ (X d)) {t : ℋ ℝ} (ht : Ev (t ∈ Icc 0 1)) :
    r.g.Sym ⊤ (fun y => a (y.1, y.2 + t • η)) z (fun i => br η * r.cap z i)
      (br η ^ |m| * (c * br z.2 ^ m)) := by
  have hb : Ev (1 ≤ br η) := Ev.all (Torus.one_le_br _)
  have h : r.g.Sym ⊤ a (z.1, z.2+t • η) (fun i => br η * r.cap z i)
      (br η ^ |m| * (c * br z.2 ^ m)) := by
    refine ((ha (z.1, z.2+t • η) hz).mono (by dsimp; dominance only [shift r.g z.2 η ht m])).cost ?_
    rintro (i|i) <;> dsimp [Regime.cap]
    · dominance only [shift r.g z.2 η ht r.δ, hb,
        show |r.δ| ≤ 1 by rw [abs_of_nonneg r.δ_nonneg]; exact r.lt.le.trans r.ρ_le]
    · dominance only [shift r.g z.2 η ht (-r.ρ), hb,
        show |-r.ρ| ≤ 1 by
          rw [abs_neg, abs_of_nonneg (r.δ_nonneg.trans r.lt.le)]
          exact r.ρ_le]
  have e (y : X d × X d) (η : X d) : (y.1, y.2+η) = y + (0, η) := Prod.ext (add_zero _).symm rfl
  simp_rw [e] at h ⊢
  exact h.translate

lemma rem_est (ha : r.S m c a) {z : ℋ (X d × X d)} (hz : Ev (z.1 ≠ 0))
    (η : ℋ (X d)) (n : ℕ) (s q : ℝ) (he : m - ((n+1 : ℕ) : ℝ)*r.ρ = s) :
    r.g.Sym ⊤ (fun y => rem n a y η) z (r.cap z)
      ((c * br z.2 ^ s) * br η ^ q) := by
  have h : r.g.Sym ⊤ (fun y => residue n a y η) z (fun i => br η * r.cap z i)
      (br η ^ (n+1) * (br η ^ |s| * (c * br z.2 ^ s))) := by
    have e (a : Symb d) (y) (η) : residue n a y η = a (y.1, y.2+η) -
        (tape n (fun ξ => a (y.1, ξ)) y.2).evalAt y.2 (y.2 + η) := by
      rw [Tape.evalAt, add_sub_cancel_left]
      rfl
    simp_rw [e]
    refine Gauge.sym_taylor (x := z) (f := fun y ξ => a (y.1, ξ))
      (b := fun y => y.2) (v := fun _ => η) (n := n) ?_ ?_ ?_ ?_
    · intro t _
      exact UCAt.comp (g := a) (x := (z, z.2+t • η)) (f := fun p => (p.1.1, p.2))
        ((ha (z.1, z.2+t • η) hz).uc.lower le_top)
        (UCAt.of_ev (Ev.all (contDiffAt_fst.fst.prodMk contDiffAt_snd)))
    · exact UCAt.of_ev (Ev.all contDiffAt_snd)
    · exact .const (.of_le (Ev.all ((Torus.norm_le_br _).trans (le_abs_self _))))
    · intro t ht w hw
      have hw' := slice ha w
      rw [hw, he] at hw'
      exact shifted hw' hz η ht
  have hd (t : ℝ) : r.g.Dom (hat η) (br η ^ t) := by
    obtain ⟨C, hC, hC'⟩ := hat_decay d t
    have h₁ : r.g.Dom (hat η) (C * br η ^ t) :=
      .of_le (Ev.all ((hC' _).trans (le_abs_self _)))
    exact h₁.trans (by dominance only)
  refine ⟨((Gauge.Sym.const (hd 0)).mul h).uc, fun w _ _ => ?_⟩
  apply (((Gauge.Sym.const (hd (q-((n : ℝ)+1)-|s|-(w.length : ℝ)))).mul h).bound w le_top).trans
  have hprod (s : ℝ) (p : PDO.Letter d → ℝ) :
      (w.map (fun i => s * p i)).prod = s ^ w.length * (w.map p).prod := by
    rw [List.prod_map_mul, List.map_const', List.prod_replicate]
  simp only [hprod]
  dominance only [show Ev (0 < br η) from Ev.all (Torus.br_pos _)]

-- end internal

end LPCore

open LPCore -- internal

/-- The masked-minus-original symbol is smoothing. -/
public theorem Regime.S.masked_sub (ha : r.S m c a) (t : ℝ) :
    r.S t c (masked a - a) := /-impl-/ by
  obtain ⟨n, hn⟩ := exists_nat_gt ((m-t)/r.ρ)
  have hr : 0 < r.ρ := r.δ_nonneg.trans_lt r.lt
  let s := m - ((n+1 : ℕ) : ℝ)*r.ρ
  have hl : s ≤ t := by unfold s; push_cast; linarith [(div_lt_iff₀ hr).mp hn]
  have h (z : ℋ (X d × X d)) (hz : Ev (z.1 ≠ 0)) :
      Ev (Integrable (rem n a z)) ∧
      r.g.Sym ⊤ (fun y => ∫ η, rem n a y η) z (r.cap z) (c * br z.2 ^ s) := by
    -- Freeze the size and derivative costs on a neighborhood.
    have hu : Ev ({y : X d × X d | y.1 ≠ 0 ∧ len z.1 ≤ 2 * len y.1 ∧
        br z.2 ≤ 2 * br y.2 ∧ br y.2 ≤ 2 * br z.2} ∈ 𝓝 z) := by
      evt [hz]
      have hh {f : X d × X d → ℝ} (hf : Continuous f) (hp : 0 < f z) :
          ∀ᶠ y in 𝓝 z, f z ≤ 2 * f y ∧ f y ≤ 2 * f z :=
        (hf.continuousAt.eventually (Ioo_mem_nhds (half_lt_self hp)
          (lt_two_mul_self hp))).mono fun _ h => ⟨(div_le_iff₀' zero_lt_two).mp h.1.le, h.2.le⟩
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_ne_nhds hz),
        hh (continuous_len.comp continuous_fst) (len_pos.mpr hz),
        hh (Torus.continuous_br.comp continuous_snd) (Torus.br_pos _)]
        with y hy h₁ h₂ using ⟨hy, h₁.1, h₂⟩
    refine Gauge.sym_integral_uniform hu ?_ (p := fun _ => True) (.all (eventually_true _))
      (.majorant (Torus.integrable_br (s := -(d : ℝ)-1) (by linarith)) _) ?_
    · evt [cont ha] with hc
      intro z hz
      have hh : Continuous (fun η => a (z.1, z.2 + η)) := continuous_iff_continuousAt.mpr
        fun η => (hc (z.1, z.2 + η) hz.1).comp (f := fun η => (z.1, z.2+η)) (by fun_prop)
      unfold rem residue
      simp_rw [mul_sub]
      exact (continuous_hat.mul hh).aestronglyMeasurable.sub
        (reads_tape _).1.aestronglyMeasurable
    · intro y hy η _
      simp only [mem_ofPred, Ev.and_iff] at hy
      refine ((rem_est ha hy.1 η n s (-(d : ℝ)-1) rfl).mono ?_).cost ?_
      · dominance only [hy.2, br_facts y, br_facts z]
      · rintro (i|i) <;> dsimp [cap] <;>
          dominance only [hy.2, br_facts y, br_facts z, len_fact hy.1, len_fact hz]
  have hh : r.S s c (fun z => cvol d • ∫ η, rem n a z η) :=
    fun z hz => ((Gauge.Sym.fixed (cvol d)).smul (h z hz).2).mono (by dominance only)
  exact (hh.mono hl .refl).congr <|
    Ev.forall_imp.mpr fun z hz =>
      (h z hz).1.mono fun h => (rem_formula _ _ _ h).symm

public theorem Regime.S.masked (ha : r.S m c a) : r.S m c (DSS.masked a) := /-impl-/ by
  simpa using (Regime.S.masked_sub ha m).add ha

public theorem Regime.S.model (ha : r.S m c a) (hw : Window φ) (i : ℋ ℤ) :
    r.plan.S m c (DSS.model φ i a) := /-impl-/
  ha.masked.draw hw i

public theorem Regime.S.model_sub (ha : r.S m c a) (hw : Window φ) (i : ℋ ℤ) (t : ℝ) :
    r.plan.S t c (DSS.model φ i a - DSS.draw φ i a) := /-impl-/ by
  simp_rw [DSS.model, draw_sub hw]
  exact (ha.masked_sub t).draw hw i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

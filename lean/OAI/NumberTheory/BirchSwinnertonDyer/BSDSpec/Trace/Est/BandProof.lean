module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.Response
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Packing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.DirectProof
import OAI.NumberTheory.BirchSwinnertonDyer.Bounds

/-!
# Bounding the load

Sample, use the direct estimate or use the allocation obstruction,
according to which regime would witness a failure.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Est

open scoped _root_.ContDiff
open Sums Real MeasureTheory Filter

variable (D : Data) (f : Smooth) {ε : ℝ}

private lemma to_load (p : Box) {r b B' C : ℝ}
    (h : p.M D f ≤ C * p.X ^ r * p.Y ^ b) (hC : 0 ≤ C) (he : b + maxBeta D.Z / 2 ≤ B') :
    p.load D f ≤ 3*C * p.X ^ r * p.Y ^ B' := by
  have := p.xpos
  have := p.ypos
  calc
    _ ≤ 3 * p.Y ^ (maxBeta D.Z / 2) * (C * p.X ^ r * p.Y ^ b) :=
      mul_le_mul (p.tax_ub D f) h (p.M_nonneg D f) (by positivity)
    _ = 3*C * p.X ^ r * p.Y ^ (b + maxBeta D.Z / 2) := by rw [rpow_add p.ypos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p.hy he) (by positivity)

private lemma beta_small : (1:ℝ)/2 + maxBeta D.Z / 2 ≤ B D.Z := by
  unfold B
  linarith [show maxBeta D.Z ≤ D.Z / 2 from min_le_left .., D.Z_nonneg]

lemma high (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ p : Box, p.X ≤ p.Y →
    p.load D f ≤ C * p.X ^ (D.α - 1/2 + ε) * p.Y ^ B D.Z := by
  obtain ⟨A,_,hA⟩ := D.growth
  obtain ⟨C,hC,h⟩ := F_l2_high A 0 D.α_nonneg f.smooth.continuous f.compact hε
  refine ⟨3*C, by positivity, fun p hp => to_load D f p ?_ hC.le (beta_small D)⟩
  rw [← sqrt_eq_rpow]
  exact h D.c hA p.X p.hx p.Y hp p.I p.zone

lemma sample (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ p : Box, p.Y ≤ p.X →
    p.load D f ≤ C * p.X ^ (D.α + ε) * p.Y ^ (maxBeta D.Z / 2) := by
  obtain ⟨A,_,hA⟩ := D.growth
  obtain ⟨C,hC,h⟩ := F_l2 A 0 D.α_nonneg f.smooth.continuous f.compact hε
  refine ⟨3*(2*C), by positivity, fun p hp => to_load D f p (b := 0) ?_ (by positivity) (by simp)⟩
  have hx := p.xpos
  have : √(1 + p.Y / p.X) ≤ 2 := sqrt_le_iff.mpr
    ⟨by norm_num, by linarith [(div_le_one hx).mpr hp]⟩
  rw [rpow_zero, mul_one, mul_assoc, mul_comm 2]
  exact (h D.c hA p.X p.hx p.Y p.hy p.I p.zone).trans
    (mul_le_mul_of_nonneg_left this (by positivity))

lemma direct (hε : 0 < ε) : ∃ k : ℝ, ∃ C > (0:ℝ), ∀ p : Box,
    p.load D f ≤ C * p.X ^ (D.α - 1/2 + ε) * p.Y ^ k := by
  obtain ⟨k,A,hA,h⟩ := D.mild _ f.compact ε hε
  obtain ⟨C,hC,hp⟩ := Box.psi_ready D f 0 k
  refine ⟨k + 1/2 + maxBeta D.Z / 2, 3*(A*C), by positivity,
    fun p => to_load D f p ?_ (by positivity) le_rfl⟩
  have hx := p.xpos
  have hy := p.ypos
  rcases (p.M_nonneg D f).eq_or_lt with hz|hm
  · rw [← hz]; positivity
  specialize hp p 1 (by norm_num [p.E_one D f hm])
  rw [← p.psi_mass D f hm]
  refine (h p.X p.hx _ hp.smooth (p.supp_psi D f 0 1) (C * p.Y ^ (k + 1/2 : ℝ))
    (by positivity) (fun j hj t => (hp.sup j hj t).trans ?_)).trans ?_
  · have := p.hy; gcongr
  · apply le_of_eq; ring

namespace Tape
variable {ι : Type} (t : Tape ι) {a : ℝ}

lemma level (hY : t.s.Level t.Y a) (r b : ℝ) :
    t.s.Level (fun i => (t.p i).X ^ r * (t.p i).Y ^ b) (r + a*b) :=
  (t.s.level_pow _).mul (hY.rpow _)

private lemma basic_up (hY : t.s.Level t.Y a) (r b C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, (t.p i).load D f ≤ C * (t.p i).X ^ r * (t.p i).Y ^ b) :
    t.s.Up (t.load D f) (r + a*b) :=
  ((t.level hY r b).up.const_mul hC).mono
    (Eventually.of_forall fun i => by rw [← mul_assoc]; exact h i)

lemma all_up (small : ∀ i, (t.p i).Y ≤ (t.p i).X)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hY : t.s.Level t.Y a) :
    t.s.Up (t.load D f) (D.α - 1/2 + a*B D.Z) := by
  have crude (g) : t.s.Up (t.load D g) (D.α + a * (maxBeta D.Z / 2)) := by
    intro r hr
    obtain ⟨ε,he,he'⟩ := exists_between (sub_pos.mpr hr)
    obtain ⟨C,hC,h⟩ := sample D g he
    exact basic_up D g t hY _ _ C hC.le (fun i => h _ (small i)) (by linarith)
  rcases ha.eq_or_lt with rfl|hp
  · intro r hr
    obtain ⟨ε,he,he'⟩ := exists_between (sub_pos.mpr hr)
    obtain ⟨k,C,hC,h⟩ := direct D f he
    exact basic_up D f t hY _ _ C hC.le (fun i => h _) (by linarith)
  rcases ha'.eq_or_lt with rfl|ha'
  · exact (crude f).weaken (by linarith [beta_small D])
  by_cases hz : D.Z * a < 1
  · exact t.improve hp ha' hz hY crude f
  · refine (crude f).weaken ?_
    have := mul_le_mul_of_nonneg_left (show maxBeta D.Z ≤ 1 from min_le_right ..) ha
    unfold B
    linarith

lemma over (small : ∀ i, (t.p i).Y ≤ (t.p i).X) (hε : 0 < ε) :
    ∀ᶠ i in t.s.l, (t.p i).load D f <
      (t.p i).X ^ (D.α - 1/2 + ε) * (t.p i).Y ^ B D.Z := by
  have lo : t.s.Down t.Y 0 :=
    (t.s.level_const zero_lt_one).down.mono (Eventually.of_forall fun i => (t.p i).hy)
  have hi : t.s.Up t.Y 1 :=
    (t.s.level_pow 1).up.mono (Eventually.of_forall fun i => by rw [rpow_one]; exact small i)
  obtain ⟨a,hY⟩ := lo.exists_level hi
  exact (all_up D f t small (lo.le hY.up) (hY.down.le hi) hY).lt
    (t.level hY _ _).down (by linarith)

end Tape

private lemma cutoff (hε : 0 < ε) : ∃ A : ℝ, ∀ p : Box, p.Y ≤ p.X → A ≤ p.X →
    p.load D f ≤ p.X ^ (D.α - 1/2 + ε) * p.Y ^ B D.Z := by
  by_contra! fail
  choose p small goes low using fail
  let t : Tape ℝ := {
    ultra := Ultrafilter.of atTop, p := p
    goes := (tendsto_atTop_mono goes tendsto_id).mono_left (Ultrafilter.of_le _) }
  obtain ⟨i,hi⟩ := (Tape.over D f t small hε).exists
  exact (low i).not_gt hi

theorem load_bound (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ p : Box,
    p.load D f ≤ C * p.X ^ (D.α - 1/2 + ε) * p.Y ^ B D.Z := by
  obtain ⟨A,hA⟩ := cutoff D f hε
  obtain ⟨L,hL,hlo⟩ := sample D f hε
  obtain ⟨R,hR,hhi⟩ := high D f hε
  refine ⟨max R (max 1 (L*√A)), by positivity, fun p => ?_⟩
  have x := p.xpos
  have y := p.hy
  rcases le_total p.X p.Y with big|small
  · exact (hhi p big).trans (by gcongr; exact le_max_left ..)
  rcases le_total A p.X with far|near
  · refine (hA p small far).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (le_max_of_le_right (le_max_left ..))
  refine (hlo p small).trans ?_
  rw [show D.α + ε = 1/2 + (D.α - 1/2 + ε) by ring, rpow_add x, ← sqrt_eq_rpow,
    ← mul_assoc L]
  have h : L * √p.X ≤ max R (max 1 (L * √A)) :=
    le_max_of_le_right (le_max_of_le_right (by gcongr))
  gcongr
  linarith [beta_small D]

end BSDSpec.Trace.Est

/-! ## Partitioning; BV pairing -/

namespace BSDSpec.Trace.Est

open scoped _root_.ContDiff Abelian
open Sums Real MeasureTheory Filter

namespace Box

variable (p : Box) (D : Data) (f : Smooth)

lemma Hpos : 0 < H p.Y (maxBeta D.Z) := rpow_pos_of_pos p.ypos _

lemma packs : Packs (p.I.indicator (p.wave D f)) (H p.Y (maxBeta D.Z))
    (10 * p.load D f) := by
  rw [load, ← mul_assoc]
  exact Packs.of_moment (p.cont D f) p.zone.compact (p.Hpos D) (p.dev_nonneg D f)
    (p.var_integral D f).le

lemma l1 :
    ∫ ξ in p.I, ‖p.wave D f ξ‖ ≤ √(H p.Y (maxBeta D.Z)) * (10 * p.load D f) := by
  have h := (p.packs D f).l1
    (Short.of_cont_indicator (p.cont D f) p.zone.compact) (p.Hpos D)
  simpa only [norm_indicator_eq_indicator_norm, integral_indicator p.zone.meas] using h

private lemma freq_lb (h : 0 ∉ p.I) {ξ : ℝ} (hξ : ξ ∈ p.I) : p.Y ≤ |ξ| := by
  rcases p.zone with e|e|⟨_,e⟩
  · rw [e] at hξ; exact hξ.1.trans (le_abs_self ξ)
  · rw [e] at hξ; linarith [hξ.2, neg_le_abs ξ]
  · exfalso
    apply h
    rw [e]; constructor <;> norm_num

private lemma decay (g : ℝ → ℂ) (hi : Integrable g)
    (hv : eVariationOn g Set.univ ≤ 1) (ξ : ℝ) :
    |ξ| * ‖hat g ξ‖ ≤ 1 := by
  have eq : hat g ξ = BSD.P1.laplace g (-Complex.I * ξ) := by
    unfold hat BSD.P1.laplace
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp
    rw [phase_comm, phase, mul_comm (g t)]
  have h : VariationBound g Set.univ 1 := ⟨zero_le_one, by simpa⟩
  rw [eq]
  simpa using h.laplace_le hi (z := -Complex.I * ξ) (by simp)

lemma pairing (h : 0 ∉ p.I) (g : ℝ → ℂ) (hi : Integrable g)
    (hv : eVariationOn g Set.univ ≤ 1) :
    ∫ ξ in p.I, ‖p.wave D f ξ * hat g ξ‖ ≤
      √(H p.Y (maxBeta D.Z)) * (10 * p.load D f) / p.Y := by
  rw [le_div_iff₀' p.ypos, ← integral_const_mul]
  refine le_trans ?_ (p.l1 D f)
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    mul_nonneg p.ypos.le (norm_nonneg _)) (p.int (p.cont D f).norm) ?_
  filter_upwards [ae_restrict_mem p.zone.meas] with ξ hξ
  rw [norm_mul, mul_left_comm]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_mul_of_nonneg_right (p.freq_lb h hξ) (norm_nonneg _)).trans (decay g hi hv ξ))

end Box

lemma score_bound (D : Data) (ε : ℝ) (he : 0 < ε) (f : Smooth) :
    ∃ C > (0:ℝ), ∀ p : Box, 10 * p.load D f ≤
      C * p.X ^ (D.α - 1/2 + ε) * p.Y ^ B D.Z := by
  obtain ⟨C,hC,h⟩ := load_bound D f he
  refine ⟨10*C, by positivity, fun p => ?_⟩
  rw [mul_assoc 10, mul_assoc 10]
  gcongr
  exact h p

lemma Data.rate (D : Data) : Rate D.c D.α 0 0 D.Z := by
  refine ⟨le_rfl, D.α_nonneg, D.Z_nonneg, D.growth, ?_⟩
  intro ε he f hp hc
  obtain ⟨C,hC,h⟩ := score_bound D ε he ⟨f,hp,hc⟩
  exact ⟨C,hC, fun X hX Y hY I hz =>
    (Box.packs ⟨X,Y,I,hX,hY,hz⟩ D ⟨f,hp,hc⟩).mono (h _)⟩

lemma Data.concentration (D : Data) : Concentrates D.c D.α D.Z := by
  intro ε he φ hp hc
  let f : Smooth := ⟨φ,hp,hc⟩
  obtain ⟨C,hC,h⟩ := score_bound D ε he f
  refine ⟨C,hC,fun X hX Y hY I hz => ?_⟩
  let p : Box := ⟨X,Y,I,hX,hY,hz⟩
  constructor
  · exact (le_mul_of_one_le_left ((p.M_nonneg D f).trans (p.M_load D f)) (by norm_num)).trans (h p)
  · intro h0 g hi hv
    refine (p.pairing D f h0 g hi hv).trans ?_
    rw [div_le_iff₀ p.ypos, H, sqrt_eq_rpow, ← rpow_mul p.ypos.le]
    refine (mul_le_mul_of_nonneg_left (h p) (rpow_nonneg p.ypos.le _)).trans ?_
    rw [mul_left_comm, ← rpow_add p.ypos,
      show (1-maxBeta D.Z) * (1/2) + B D.Z = (D.Z - maxBeta D.Z)/2 + 1 by unfold B; ring,
      rpow_add p.ypos, rpow_one, ← mul_assoc]

variable {ℓ : Nat.Primes} {Γ E : Type}
  [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E]
  {T : Template ℓ Γ E}

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]

theorem concentration (r : Run (standard ℚ) T) : Concentrates r.d T.weight T.Z :=
  (data r).concentration

theorem rate (r : Run (standard ℚ) T) : Rate r.d T.weight 0 0 T.Z :=
  (data r).rate

end BSDSpec.Trace.Est

end OAI.NumberTheory.BirchSwinnertonDyer

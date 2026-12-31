module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsAStep
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsATree
import Mathlib.Analysis.PSeries

/-!
# Running the embedding on a tree
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option autoImplicit false

/-!
## Run

Iterating the simulation on a tree.
-/

section

open Wiener Stat Law.Embedding Set

@[expose] public section

structure Scenario (α : Type) where
  b : α → Branch α
  read : α → ℕ → ℝ → ℝ
  (score corr : α → ℝ)
  (d σ : ℝ)
  data : TreeData b read score corr d σ
  D : WPath → ℝ
  integrableD : Integrable D W
  nnD : ∀ᵐ w ∂W, 0 ≤ D w
  step : (a : α) → Step (Fin (b a).size)
  valid (a : α) : Valid D (fun i : Fin (b a).size =>
    score ((b a).child i) - score a - d) (step a)
  avg (a : α) (f : ℕ → ℝ) : (step a).avg (fun i => f i) = (b a).avg f

namespace Scenario

variable {α : Type} (S : Scenario α)

lemma create {b : α → Branch α} {read score corr d σ}
    (h : TreeData b read score corr d σ) :
    ∃ S : Scenario α, S.read = read ∧ S.d = d ∧ S.σ = σ := by
  obtain ⟨C, hb⟩ := h.score_step
  obtain ⟨D, iD, nn, sim⟩ := simulate (C + |d|)
  have ex a :
      ∃ s, Valid D (fun i : Fin (b a).size => score ((b a).child i) - score a - d) s ∧
        ∀ f : ℕ → ℝ, s.avg (fun i => f i) = (b a).avg f := by
    let v i := score ((b a).child i) - score a - d
    have mean : (b a).avg v = 0 := by
      unfold v
      rw [Branch.avg_sub, Branch.avg_sub, Branch.avg_const, Branch.avg_const, h.mean]
      ring
    obtain ⟨s, hs, he⟩ := sim (fun i : Fin (b a).size => (b a).width i) (fun i => v i)
      (fun i => (b a).width_pos i.2)
      ((Fin.sum_univ_eq_sum_range _ _).trans (b a).sum_width)
      (fun i => (abs_sub ..).trans (add_le_add_left (hb a i i.2) _))
      ((Fin.sum_univ_eq_sum_range (fun i => (b a).width i * v i) _).trans mean)
    exact ⟨s, hs, fun f => (he _).trans (Fin.sum_univ_eq_sum_range (fun i => _ * f i) _)⟩
  choose s hs avg using ex
  exact ⟨⟨b, read, score, corr, d, σ, h, D, iD, nn, s, hs, avg⟩, rfl, rfl, rfl⟩

abbrev child (a) (z) := (S.b a).child ((S.step a).pick z)

abbrev next (a) := (S.step a).next

lemma propagate (a) {P : α → Base → Prop}
    (h : ∀ b, ∀ᵐ z ∂seed, P b z) :
    ∀ᵐ z ∂seed, P (S.child a z) (S.next a z) := by
  have : ∀ᵐ z ∂seed, ∀ i, P ((S.b a).child i) z := ae_all_iff.mpr fun _ => h _
  exact ((S.valid a).fresh.mp.quasiMeasurePreserving.ae this).mono fun _ hp => hp _

/-- Cumulative Wiener time. -/
def T : ℕ → α → Base → ℝ≥0
  | 0, _, _ => 0
  | n+1, a, z => (S.step a).time z + T n (S.child a z) (S.next a z)

def bias (a) (i : ℕ) := S.corr ((S.b a).child i) - (S.σ^2 + S.corr a)

def inc (a : α) (q : Fin (S.b a).size × ℝ≥0) : ℝ := q.2 + S.bias a q.1

abbrev out (a : α) (z : Base) := ((S.step a).pick z, (S.step a).time z)

/-- Variance-corrected cumulative time discrepancy. -/
def fluct : ℕ → α → Base → ℝ
  | 0, _, _ => 0
  | n+1, a, z => S.inc a (S.out a z) + fluct n (S.child a z) (S.next a z)

lemma mono_T (a z) : Monotone fun n => (S.T n a z : ℝ) := by
  apply monotone_nat_of_le_succ
  intro n
  change S.T n a z ≤ S.T n.succ a z
  induction n generalizing a z with
  | zero => rw [T]; exact zero_le
  | succ n ih =>
    rw [T, T]
    exact add_le_add_right (ih ..) _

lemma bounded_offset (a) : ∃ C, ∀ n z,
    |S.T n a z - S.σ^2 * (n:ℝ) - S.fluct n a z| ≤ C := by
  obtain ⟨K, hk⟩ := S.data.corrector_bound
  have aux n b z :
      |S.T n b z - S.σ^2 * (n:ℝ) - S.fluct n b z - S.corr b| ≤ K := by
    induction n generalizing b z with
    | zero => simpa [T, fluct] using hk b
    | succ n ih =>
      rw [T, fluct, NNReal.coe_add, Nat.cast_succ]
      refine le_trans (le_of_eq (congrArg abs ?_)) (ih (S.child b z) (S.next b z))
      simp only [inc, bias, child]
      ring
  refine ⟨K + K, fun n z => ?_⟩
  simpa using (abs_add_le ..).trans (add_le_add (aux n a z) (hk a))

end Scenario

end

namespace Scenario

variable {α : Type} (S : Scenario α)

lemma minc (a) : Measurable (S.inc a) :=
  (NNReal.continuous_coe.measurable.comp measurable_snd).add
    ((measurable_of_countable (fun i : Fin _ => S.bias a i)).comp measurable_fst)

public lemma mfluct (n) (a) : Measurable (S.fluct n a) := by
  induction n generalizing a with
  | zero => simp [fluct]
  | succ n ih =>
    have m : Measurable fun z : Fin (S.b a).size × Base =>
        S.fluct n ((S.b a).child z.1) z.2 :=
      measurable_from_prod_countable_right fun i => ih ((S.b a).child i)
    simp only [fluct]
    exact ((S.minc a).comp (S.valid a).fresh.fst).add
      (m.comp ((S.valid a).mpick.prodMk (S.valid a).fresh.snd))

lemma center (a) : Integrable (fun z => S.inc a (S.out a z)) seed ∧
    (∫ z, S.inc a (S.out a z) ∂seed) = 0 := by
  have it := (S.valid a).itime S.integrableD
  have ib := (S.valid a).ipick (fun i => S.bias a i)
  refine ⟨it.add ib, ?_⟩
  let f i := (S.score ((S.b a).child i) - S.score a - S.d)^2
  have ii := (S.valid a).ipick (fun i => f i)
  have hm := (S.valid a).moment
  change (∫ z, f ((S.step a).pick z) - (S.step a).time z ∂seed) = 0 at hm
  rw [integral_sub ii it, sub_eq_zero] at hm
  change (∫ z, (S.step a).time z + S.bias a ((S.step a).pick z) ∂seed) = 0
  rw [integral_add it ib, ← hm, ← integral_add ii ib]
  refine (S.avg a (fun i => f i + S.bias a i)).trans ?_
  simp_rw [bias, ← add_sub_assoc]
  rw [Branch.avg_sub, Branch.avg_const, S.data.variance, sub_self]

lemma inc_envelope : ∃ F, Integrable F seed ∧ (∀ᵐ z ∂seed, 0 ≤ F z) ∧
    ∀ a, ∀ᵐ z ∂seed, (S.inc a (S.out a z))^2 ≤ F z := by
  obtain ⟨B, hb⟩ := S.data.corrector_bound
  let K := B + (|S.σ^2| + B)
  have h a i : |S.bias a i| ≤ K :=
    (abs_sub ..).trans (add_le_add (hb _)
      ((abs_add_le ..).trans (add_le_add_right (hb _) _)))
  refine ⟨fun z => 2 * (S.D z.2 + K^2),
    (((toPath.integrable_comp S.integrableD.1).mpr S.integrableD).add
      (integrable_const _)).const_mul 2, ?_, fun a => ?_⟩
  · filter_upwards [toPath.quasiMeasurePreserving.ae S.nnD] with z hz
    positivity
  · have alg (x y : ℝ) : (x+y)^2 ≤ 2 * (x^2 + y^2) := by
      linarith only [sq_nonneg (x-y)]
    filter_upwards [(S.valid a).path] with z hz
    apply (alg ..).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add hz.2.2 (sq_le_sq.mpr ((h ..).trans (le_abs_self K)))) (by norm_num)

/-- Second moment bound (proved for arbitrary initial offset, to
make the inductive use of fresh randomness especially simple). -/
public lemma square_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n a x,
      (∫⁻ z, ENNReal.ofReal ((x + S.fluct n a z)^2) ∂seed)
        ≤ ENNReal.ofReal (x^2 + n*C) := by
  obtain ⟨F, iF, nnF, hF⟩ := S.inc_envelope
  let C := ∫ z, F z ∂seed
  have nn : 0 ≤ C := integral_nonneg_of_ae nnF
  refine ⟨C, nn, ?_⟩
  intro n
  induction n with
  | zero => simp [fluct]
  | succ n ih =>
    intro a x
    let H (p : (Fin (S.b a).size × ℝ≥0) × Base) :=
      ENNReal.ofReal ((x + (S.inc a p.1 + S.fluct n ((S.b a).child p.1.1) p.2))^2)
    have mH : Measurable H := by
      have m : Measurable fun z : Fin (S.b a).size × Base =>
          S.fluct n ((S.b a).child z.1) z.2 :=
        measurable_from_prod_countable_right fun i => S.mfluct n ((S.b a).child i)
      exact ((measurable_const.add (((S.minc a).comp measurable_fst).add
        (m.comp (measurable_fst.fst.prodMk measurable_snd)))).pow_const 2).ennreal_ofReal
    simp only [fluct]
    refine ((S.valid a).fresh.lintegral H mH).trans_le ?_
    let G z := (x^2+n*C) + (2*x)*S.inc a (S.out a z) + F z

    have ii := (S.center a).1.const_mul (2*x)
    have ij : Integrable (fun z => (x^2+n*C) + (2*x)*S.inc a (S.out a z)) seed :=
      (integrable_const _).add ii
    have ig : Integrable G seed := ij.add iF
    have ge : ∀ᵐ z ∂seed, (x + S.inc a (S.out a z))^2 + n*C ≤ G z := by
      filter_upwards [hF a] with z hz
      unfold G
      linarith only [hz]
    have integ : ∫ z, G z ∂seed = x^2 + (n.succ:ℝ)*C := by
      unfold G
      rw [integral_add ij iF, integral_add (integrable_const _) ii,
        integral_const_mul, (S.center a).2]
      simp [C]
      ring
    rw [← integ, ofReal_integral_eq_lintegral_ofReal ig
      (ge.mono fun _ h => h.trans' (by change 0 ≤ _; positivity))]
    apply lintegral_mono_ae
    filter_upwards [ge] with z hz
    change (∫⁻ y, H (S.out a z, y) ∂seed) ≤ _
    simp only [H, ← add_assoc]
    exact (ih _ _).trans (ENNReal.ofReal_le_ofReal hz)

end Scenario

end

/-!
## Timing

Replacing the random Wiener times in the embedding by deterministic
times. Use fourth powers for Borel-Cantelli, interpolate by monotonicity.
-/

section

open Wiener Stat Law.Embedding Set

namespace Scenario
variable {α : Type} (S : Scenario α)

lemma sparse (a) : ∀ᵐ z ∂seed, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
    |S.fluct (k^4) a z| ≤ C * (k:ℝ)^3 := by
  obtain ⟨B, nn, h⟩ := S.square_bound
  have hs : Summable fun k : ℕ => B * (1 / ((k:ℝ)+1)^2) := by
    simpa using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left B
  have sparse' : ∀ᵐ z ∂seed, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      |S.fluct ((k+1)^4) a z| ≤ C * ((k:ℝ)+1)^3 := by
    apply Dyadic.ae_bound (p := 2) (by decide) (fun k => S.mfluct _ _)
      (fun _ => by positivity) (fun _ => by positivity) hs
    intro k
    let r := (((k:ℝ)+1)^3)⁻¹ ^ 2
    have e x : (|x| / ((k:ℝ)+1)^3)^2 = r * (0+x)^2 := by
      rw [div_eq_inv_mul, mul_pow, sq_abs, zero_add]
    have rn : 0 ≤ r := sq_nonneg _
    simp_rw [e, ENNReal.ofReal_mul rn]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (mul_le_mul_right (h _ a 0) _).trans
    rw [← ENNReal.ofReal_mul rn]
    apply le_of_eq
    congr 1
    unfold r
    push_cast
    field_simp
    ring
  filter_upwards [sparse'] with z hz
  obtain ⟨C, nnC, sp⟩ := hz
  refine ⟨C, nnC, ?_⟩
  rintro (_|k) hk
  · omega
  · simpa using sp k

lemma sparse_time (a) : ∀ᵐ z ∂seed, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
    |S.T (k^4) a z - S.σ^2 * ((k^4:ℕ):ℝ)| ≤ C * (k:ℝ)^3 := by
  obtain ⟨B, b⟩ := S.bounded_offset a
  filter_upwards [S.sparse a] with z hz
  obtain ⟨C, nnC, sp⟩ := hz
  refine ⟨|B| + C, by positivity, fun k hk => ?_⟩
  have bi := (b (k^4) z).trans ((le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _)
      (one_le_pow₀ (show (1:ℝ) ≤ k by exact_mod_cast hk) (n := 3))))
  simpa [add_mul] using (abs_add_le ..).trans (add_le_add bi (sp k hk))

lemma between {n : ℕ} (hn : 1 ≤ n) : ∃ k : ℕ, 1 ≤ k ∧ k^4 ≤ n ∧ n ≤ (k+1)^4 := by
  have ex : ∃ k : ℕ, n < (k+1)^4 :=
    ⟨n, (Nat.lt_succ_self n).trans_le (le_self_pow₀ (by omega) (by decide))⟩
  have h := Nat.find_spec ex
  cases e : Nat.find ex with
  | zero =>
    rw [e] at h
    norm_num at h
    omega
  | succ k =>
    rw [e] at h
    exact ⟨k+1, by omega, not_lt.mp (Nat.find_min ex (show k < _ by omega)), h.le⟩

lemma interpolate {f g : ℕ → ℝ} (mf : Monotone f) (mg : Monotone g)
    {l n r} (lo : l ≤ n) (hi : n ≤ r) {B}
    (hl : |f l - g l| ≤ B) (hr : |f r - g r| ≤ B) :
    |f n - g n| ≤ B + (g r - g l) := by
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hl).1, mf lo, mg hi],
    by linarith only [(abs_le.mp hr).2, mf hi, mg lo]⟩

lemma gap {x : ℝ} (hx : 1 ≤ x) : (x+1)^4 - x^4 ≤ 15*x^3 := by
  have h₁ : x ≤ x^2 := le_self_pow₀ hx (by decide)
  have h₂ : x^2 ≤ x^3 := pow_le_pow_right₀ hx (by decide)
  linarith only [hx, h₁, h₂]

lemma fill_time (a) : ∀ᵐ z ∂seed, ∃ C, ∀ n : ℕ, 1 ≤ n →
    |S.T n a z - S.σ^2 * n| ≤ C * (n:ℝ)^(0.75:ℝ) := by
  filter_upwards [S.sparse_time a] with z hz
  obtain ⟨B, nn, sp⟩ := hz
  refine ⟨B*8 + S.σ^2 * 15, fun n hn => ?_⟩
  obtain ⟨k, hk, lo, hi⟩ := between hn
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : B * (k:ℝ)^3 ≤ B * (2*k)^3 := by gcongr; linarith only [hk']

  have h₂ : B * ((k+1:ℕ):ℝ)^3 ≤ B * (2*k)^3 := by
    push_cast; gcongr; linarith only [hk']
  have mg : Monotone fun n : ℕ => S.σ^2 * (n:ℝ) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (sq_nonneg _)
  apply (interpolate (S.mono_T a z) mg lo hi ((sp _ hk).trans h₁)
    ((sp (k+1) (by omega)).trans h₂)).trans
  push_cast
  rw [← mul_sub]
  calc
    _ ≤ B * (2*k)^3 + S.σ^2 * (15*k^3) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (gap hk') (sq_nonneg _)) _
    _ = (B*8 + S.σ^2 * 15) * (k:ℝ)^3 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have e : ((k:ℝ)^4)^(0.75:ℝ) = (k:ℝ)^3 := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
      rw [← e]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast lo) (by norm_num)

open scoped Asymptotics

lemma compare (A : ℝ) {B p q : ℝ} (hB : 0 < B) (h : p < q) :
    ∀ᶠ n : ℕ in atTop, A*(n:ℝ)^p ≤ B*(n:ℝ)^q := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventual_gain (A/B) h)] with n hn
  rwa [div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm _ B] at hn

public lemma negligible {f : ℕ → ℝ} (B A : ℝ)
    (h : ∀ᶠ n in atTop, |f n| ≤ B + A * (n:ℝ)^(0.47:ℝ)) :
    f =o[atTop] fun n => Real.sqrt (n:ℝ) := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [h, compare B (half_pos hc) (by norm_num : (0:ℝ)<1/2),
    compare A (half_pos hc) (by norm_num : (0.47:ℝ)<1/2)] with n hn h₁ h₂
  rw [Real.rpow_zero, mul_one] at h₁
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
  exact hn.trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

public lemma timing (a) : ∀ᵐ z ∂seed,
    (fun n : ℕ => z.2 (S.T n a z) - S.σ * z.2.scale S.σ n)
      =o[atTop] fun n => Real.sqrt (n:ℝ) := by
  filter_upwards [S.fill_time a, toPath.quasiMeasurePreserving.ae isW.good] with z ht hw
  obtain ⟨C, ht⟩ := ht
  have hp := pow_pos S.data.sigma_pos 2
  have tend : Tendsto (fun n : ℕ => S.σ^2 * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hp
  apply negligible 0 ((S.σ^2)^(0.47:ℝ))
  filter_upwards [eventually_ge_atTop 1, tend.eventually hw.modulus,
    compare C (Real.rpow_pos_of_pos hp (0.9:ℝ)) (by norm_num : (0.75:ℝ)<0.9)] with n hn hm hc
  have e : (z.2.scale S.σ) n = z.2.val (S.σ^2 * n) / S.σ := by
    rw [← WPath.val_coe, WPath.scale_val, NNReal.coe_natCast]
  rw [e, mul_div_cancel₀ _ S.data.sigma_pos.ne', ← WPath.val_coe,
    zero_add, ← Real.mul_rpow hp.le (by positivity)]
  rw [← Real.mul_rpow hp.le (by positivity)] at hc
  exact hm _ ((ht n hn).trans hc)

end Scenario
end

/-!
## Sample

The simulated branches produce a point uniform on the reference
interval. This finishes the coupling there.
-/

open Wiener Stat Law.Embedding Set

namespace Scenario
variable {α : Type} (S : Scenario α)

open Finset (sum_range_sub)
open Tape (U)

lemma cinto (b : Branch α) (i) : Continuous (b.into i) := by
  unfold Branch.into; fun_prop

lemma average_uniform (b : Branch α) (φ : BoundedContinuousFunction ℝ ℝ) :
    b.avg (fun i => ∫ x, φ (b.into i x) ∂U) = ∫ x, φ x ∂U := by
  let F i := ∫ x in Ioc 0 (b.cut i), φ x
  have diff i (hi : i < b.size) :
      b.width i * ∫ x, φ (b.into i x) ∂U = F (i+1) - F i := by
    have law : ENNReal.ofReal (b.width i) • U.map (b.into i) =
        volume.restrict (Ioc (b.cut i) (b.cut (i+1))) := by
      rw [← show b.cut i + b.width i = b.cut (i+1) by rw [Branch.width, add_sub_cancel]]
      exact Tape.insert_law _ (b.width_pos hi)
    have d : Disjoint (Ioc 0 (b.cut i)) (Ioc (b.cut i) (b.cut (i+1))) :=
      disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy.1
    have e : F (i+1) = F i + ∫ x in Ioc (b.cut i) (b.cut (i+1)), φ x := by
      unfold F
      rw [← setIntegral_union d measurableSet_Ioc (φ.integrable _) (φ.integrable _),
        Ioc_union_Ioc_eq_Ioc (b.cut_nonneg hi.le) (b.gap _ hi).le]
    rw [e, add_sub_cancel_left, ← law, integral_smul_measure,
      integral_map (cinto b i).measurable.aemeasurable φ.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal (b.width_pos hi).le, smul_eq_mul]
  rw [Branch.avg, Finset.sum_congr rfl (fun i hi => diff i (Finset.mem_range.mp hi)),
    sum_range_sub]
  simp [F, b.last, b.first, U]

def partialSample : ℕ → α → Base → ℝ
  | 0, _, z => min (max z.1 0) 1
  | n+1, a, z =>
    (S.b a).into ((S.step a).pick z) (partialSample n (S.child a z) (S.next a z))

lemma partial_mem (n a z) : S.partialSample n a z ∈ Icc (0:ℝ) 1 := by
  induction n generalizing a z with
  | zero => simp [partialSample]
  | succ n ih =>
    exact (S.b a).into_mem ((S.step a).pick z).2 (ih _ _)

lemma mpair (n a) (m : ∀ b, Measurable (S.partialSample n b)) :
    Measurable fun q : Fin (S.b a).size × Base =>
      (S.b a).into q.1 (S.partialSample n ((S.b a).child q.1) q.2) :=
  measurable_from_prod_countable_right fun i =>
    (cinto _ i).measurable.comp (m ((S.b a).child i))

lemma mpartial (n a) : Measurable (S.partialSample n a) := by
  induction n generalizing a with
  | zero =>
    simp only [partialSample]
    fun_prop
  | succ n ih =>
    simp only [partialSample]
    exact (S.mpair n a ih).comp ((S.valid a).mpick.prodMk (S.valid a).fresh.snd)

lemma partial_law (n a) : seed.map (S.partialSample n a) = U := by
  induction n generalizing a with
  | zero =>
    refine (Measure.map_congr ?_).trans toTape.map_eq
    filter_upwards [toTape.quasiMeasurePreserving.ae Tape.mem] with z hz
    rw [partialSample, max_eq_left hz.1.le, min_eq_left hz.2]
  | succ n ih =>
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    have m := φ.continuous.measurable
    rw [integral_map (S.mpartial _ _).aemeasurable m.aestronglyMeasurable]
    have inti : Integrable (fun z => φ (S.partialSample (n+1) a z)) seed :=
      .of_bound (m.comp (S.mpartial _ _)).aestronglyMeasurable ‖φ‖
        (Eventually.of_forall fun _ => φ.norm_coe_le_norm _)
    have fr : Fresh seed (S.step a).pick (S.next a) seed :=
      (S.valid a).fresh.left measurable_fst
    let F i := ∫ x, φ ((S.b a).into i x) ∂U
    calc
      _ = ∫ z, ∫ y, φ ((S.b a).into ((S.step a).pick z)
            (S.partialSample n (S.child a z) y)) ∂seed ∂seed :=
        fr.integral _ (m.comp (S.mpair n a (S.mpartial n))) inti
      _ = (S.step a).avg (fun i => F i) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun z => ?_
        unfold F
        rw [← ih (S.child a z)]
        exact (integral_map (S.mpartial n _).aemeasurable
          (m.comp (cinto (S.b a) ((S.step a).pick z)).measurable).aestronglyMeasurable).symm
      _ = _ := (S.avg a F).trans (average_uniform _ _)

def sample (a z) := limUnder atTop (fun n => S.partialSample n a z)

lemma converges (a z) : Tendsto (fun n => S.partialSample n a z) atTop (𝓝 (S.sample a z)) := by
  obtain ⟨p, pp, h⟩ := S.data.widths
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric (1-p) 1 (sub_lt_self _ pp)
  simp only [one_mul]
  intro n
  induction n generalizing a z with
  | zero =>
    rw [pow_zero, Real.dist_eq]
    have hx := S.partial_mem 0 a z
    have hy := S.partial_mem 1 a z
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ hy.1).trans hx.2, (sub_le_self _ hx.1).trans hy.2⟩
  | succ n ih =>
    have i := ((S.step a).pick z).2
    rw [partialSample, partialSample, Real.dist_eq, Branch.into, Branch.into,
      add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos ((S.b a).width_pos i),
      pow_succ']
    exact mul_le_mul (h _ _ i).2 (ih _ _) (abs_nonneg _)
      (pp.le.trans ((h _ _ i).1.trans (h _ _ i).2))

lemma sample_mem (a z) : S.sample a z ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (S.converges a z) (Eventually.of_forall fun n => S.partial_mem n a z)

lemma sample_rec (a z) : S.sample a z =
    (S.b a).into ((S.step a).pick z) (S.sample (S.child a z) (S.next a z)) := by
  apply tendsto_nhds_unique ((S.converges a z).comp (tendsto_add_atTop_nat 1))
  exact ((cinto _ _).tendsto _).comp (S.converges _ _)

lemma msample (a) : Measurable (S.sample a) :=
  measurable_of_tendsto_metrizable (fun _ => S.mpartial _ _)
    (tendsto_pi_nhds.mpr (S.converges a))

lemma sample_law (a) : seed.map (S.sample a) = U := by
  refine Eq.trans ?_ (Measure.map_id (μ := U))
  exact map_eq_limit (S.msample a) measurable_id (fun n => S.mpartial n a)
    (fun _ => measurable_id) (Eventually.of_forall (S.converges a))
    (Eventually.of_forall fun _ => tendsto_const_nhds)
    (fun n => by rw [partial_law, Measure.map_id])

lemma track (a) : ∀ᵐ z ∂seed, ∃ C, ∀ n,
    |S.read a n (S.sample a z) - S.score a - S.d*n - z.2 (S.T n a z)| ≤ C := by
  obtain ⟨C, hc⟩ := S.data.read_zero
  refine (show ∀ᵐ z ∂seed, ∀ n,
    |S.read a n (S.sample a z) - S.score a - S.d*n - z.2 (S.T n a z)| ≤ C from
    ae_all_iff.mpr ?_).mono fun _ h => ⟨C,h⟩
  intro n
  induction n generalizing a with
  | zero =>
    filter_upwards [toPath.quasiMeasurePreserving.ae isW.zero] with z hz
    rw [T, hz, Nat.cast_zero, mul_zero, sub_zero, sub_zero]
    exact hc _ _ (S.sample_mem a z)
  | succ n ih =>
    filter_upwards [(S.valid a).path, S.propagate a ih] with z hz hi
    let t := S.T n (S.child a z) (S.next a z)
    have e : z.2 (S.T (n+1) a z) =
        (S.next a z).2 t + (S.score (S.child a z) - S.score a - S.d) := by
      rw [show (S.next a z).2 = _ from hz.2.1, ← show z.2 ((S.step a).time z) = _ from hz.1]
      simp [T, WPath.shift, t]
    rw [S.sample_rec a z, e, Nat.cast_succ,
      S.data.read_succ _ _ ((S.step a).pick z).2 n _ (S.sample_mem ..)]
    refine le_trans (le_of_eq (congrArg abs ?_)) hi
    unfold t child
    ring

open scoped Asymptotics

lemma couple (a) :
    Coupling U (fun x => ApproxPath S.d S.σ (fun n => S.read a n x)) := by
  refine Coupling.make (S.msample a) ((WPath.measurable_scale S.σ).comp measurable_snd)
    (S.sample_law a) ?_ ?_
  · rw [← Measure.map_map (WPath.measurable_scale S.σ) measurable_snd, toPath.map_eq,
      isW.map_scale S.data.sigma_pos.ne']
    exact isW
  · filter_upwards [S.track a, S.timing a] with z hz ht
    obtain ⟨C, hc⟩ := hz
    have h : (fun n => S.read a n (S.sample a z) - S.d*n - z.2 (S.T n a z))
        =o[atTop] fun n => Real.sqrt (n:ℝ) := by
      refine negligible (C + |S.score a|) 0 (Eventually.of_forall fun n => ?_)
      rw [zero_mul, add_zero, show S.read a n (S.sample a z) - S.d*n - z.2 (S.T n a z) =
        (S.read a n (S.sample a z) - S.score a - S.d*n - z.2 (S.T n a z)) + S.score a by ring]
      exact (abs_add_le ..).trans (add_le_add_left (hc n) _)
    simpa only [sub_add_sub_cancel, ApproxPath, Function.comp_apply] using h.add ht

end Scenario

/-- The reference (uniform) coding law has the desired coupling. -/
public theorem TreeData.couple {α : Type} {b : α → Branch α} {read score corr d σ}
    (h : TreeData b read score corr d σ) (a : α) :
    Coupling Tape.U (fun x => ApproxPath d σ (fun n => read a n x)) := by
  obtain ⟨S, rfl, rfl, rfl⟩ := Scenario.create h
  exact S.couple a

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

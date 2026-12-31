module

public import OAI.Analysis.AsymptoticField.MVT
public import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Growth
import OAI.Analysis.AsymptoticField.Glue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.Regular
import Mathlib.Analysis.Calculus.Deriv.Slope


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology

variable [Scale]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

section

variable {a b c : 𝓡} {f g F G : 𝓡 → Y}

/-! ### Uniqueness -/

section
omit [ModelVectorSpace Y Y₀]

private def IsPrim (f F : 𝓡 → Y) (I : Set 𝓡) : Prop :=
  NearlyInternalOn F I ∧ ∀ x ∈ I, HasDerivWithinAt F (f x) I x

private theorem ci_iff {w : Y} :
    CI a b f w ↔ ∃ F, IsPrim f F (uIcc a b) ∧ F b - F a = w := by
  simp only [CI, IsPrim, and_assoc]
  rfl

private theorem ci_congr_imp (h : EqOn f g (uIcc a b)) {w : Y} :
    CI a b f w → CI a b g w := by
  rintro ⟨F, hF, hd, e⟩
  exact ⟨F, hF, fun x hx => h hx ▸ hd x hx, e⟩

theorem intervalIntegral_congr (h : EqOn f g (uIcc a b)) :
    intervalIntegral a b f = intervalIntegral a b g := by
  unfold intervalIntegral
  congr 1
  exact funext fun _ => propext ⟨ci_congr_imp h, ci_congr_imp h.symm⟩

private theorem IsPrim.deriv (hp : IsPrim f F (uIcc a b)) {x} (hx : x ∈ uIoo a b) :
    HasDerivAt F (f x) x :=
  (hp.2 x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

end

private theorem IsPrim.uniq (hp : IsPrim f F (uIcc a b)) (hg : NearlyInternalOn G (uIcc a b))
    (hd : ∀ x ∈ uIoo a b, HasDerivAt G (f x) x) :
    F b - F a = G b - G a := by
  have h := (hp.1.sub hg).norm_sub_le (A := 0) (f' := fun x => f x - f x)
    (fun x hx => (hp.deriv hx).sub (hd x hx)) (by simp)
  rw [sub_sub_sub_comm, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact h

private theorem IsPrim.eq (hp : IsPrim f F (uIcc a b)) : intervalIntegral a b f = F b - F a := by
  have h : CI a b f (intervalIntegral a b f) :=
    Classical.epsilon_spec ⟨F b - F a, ci_iff.mpr ⟨F, hp, rfl⟩⟩
  obtain ⟨G, hg, he⟩ := ci_iff.mp h
  exact he.symm.trans (hg.uniq hp.1 fun _ => hp.deriv)

/-- FTC via a nearly internal primitive. -/
theorem intervalIntegral_eq_sub {F : 𝓡 → Y}
    (hF : NearlyInternalOn F (uIcc a b))
    (hd : ∀ x ∈ uIcc a b, HasDerivWithinAt F (f x) (uIcc a b) x) :
    intervalIntegral a b f = F b - F a :=
  IsPrim.eq ⟨hF, hd⟩

theorem intervalIntegral_eq_sub_of_derivWithin {I : Set 𝓡} (hi : I.OrdConnected) {g : 𝓡 → Y}
    (hf : NearlyInternalOn f I) (hd : ∀ t ∈ I, HasDerivWithinAt f (g t) I t)
    (ha : a ∈ I) (hb : b ∈ I) :
    intervalIntegral a b g = f b - f a :=
  have h := hi.uIcc_subset ha hb
  intervalIntegral_eq_sub (hf.mono h) (fun _ ht => (hd _ (h ht)).mono h)

theorem intervalIntegral_eq_sub_of_deriv {I : Set 𝓡} (hi : I.OrdConnected)
    (hf : NearlyInternalOn f I) (hd : ∀ t ∈ I, HasDerivAt f (g t) t)
    (ha : a ∈ I) (hb : b ∈ I) : intervalIntegral a b g = f b - f a :=
  intervalIntegral_eq_sub_of_derivWithin hi hf (fun _ ht => (hd _ ht).hasDerivWithinAt) ha hb

private theorem deriv_est {I : Set 𝓡} (hI : I.OrdConnected)
    (hf : NearlyInternalOn f I) {x : 𝓡} (hx : x ∈ I)
    (he : ∀ y ∈ I, ∀ r, (∀ z ∈ uIcc x y, ‖f z - f x‖ < Real.exp r) →
      ‖F y - F x - (y - x) • f x‖ ≤ ‖y - x‖ * Real.exp r) :
    HasDerivWithinAt F (f x) I x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hd, h⟩ := Metric.continuousWithinAt_iff.mp (hf.continuousOn x hx) ε hε
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x hd)] with y hy hy'
  rw [mul_comm, ← Real.exp_log hε]
  apply he y hy
  intro z hz
  rw [Real.exp_log hε, ← dist_eq_norm]
  apply h (hI.uIcc_subset hx hy hz)
  rw [Metric.mem_ball, dist_eq_norm] at hy'
  rw [dist_eq_norm]
  exact (col_step hz).trans_lt hy'

/-! ### Constructing primitives on representatives

Here is a general criterion, to be applied both to mesh sums and to Bochner
integrals. A representative-level primitive should obey an increment
estimate, with the sup taken over a negligibly enlarged interval.
-/

section
variable [∀ i, SeminormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]
omit [ModelVectorSpace Y Y₀]

def DCIncrement {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (g p : ℝ → E) (l u e : ℝ) : Prop :=
  ∀ x ∈ uIcc l u, ∀ y ∈ uIcc l u, ∀ c R,
    (∀ z ∈ Icc (min x y - e) (max x y + e), ‖g z - c‖ ≤ R) →
    ‖p y - p x - (y - x) • c‖ ≤ |y - x| * R

variable {A B D : RepresentativeSequence ℝ} {H P : ∀ i, ℝ → Y₀ i}

private theorem increment (hH : RepOn H f (uIcc a b)) (hd : Represents D (0 : 𝓡))
    (hp : Ev i, DCIncrement (H i) (P i) (A i) (B i) (D i))
    {x y : 𝓡} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b)
    {X Y' : RepresentativeSequence ℝ} (hr : Represents X x) (hs : Represents Y' y)
    (hX : ∀ i, X i ∈ uIcc (A i) (B i)) (hY : ∀ i, Y' i ∈ uIcc (A i) (B i))
    (v : Y) (r : ℝ) (hh : ∀ z ∈ uIcc x y, ‖f z - v‖ < Real.exp r) :
    ∃ w, Represents (fun i => P i (Y' i) - P i (X i)) w ∧
      ‖w - (y - x) • v‖ ≤ ‖y - x‖ * Real.exp r := by
  obtain ⟨V, hV⟩ := exists_represents v
  have hg : Ev i, ∀ z ∈ Icc (min (X i) (Y' i) - D i) (max (X i) (Y' i) + D i),
      ‖H i z - V i‖ ≤ scalePower r i := by
    refine test_Icc ((hr.min hs).sub hd) ((hr.max hs).add hd) fun Z z hz' hz _ => ?_
    rw [sub_zero, add_zero] at hz
    have hf := hH (ordConnected_uIcc.uIcc_subset hx hy hz) hz'
    exact ((hf.sub hV).eventually_lt (hh z hz)).mono fun _ hi => hi.le
  have he : Ev i, ‖P i (Y' i) - P i (X i) - (Y' i - X i) • V i‖ ≤
      ‖(Y' i - X i) * scalePower r i‖ := by
    filter_upwards [hp, hg] with i hi hi'
    rw [Real.norm_eq_abs, abs_mul, abs_scalePower]
    exact hi _ (hX i) _ (hY i) _ _ hi'
  have hu := (hs.sub hr).mul (represents_cpowN r)
  obtain ⟨w, hw⟩ := (poly_iff_represents (X := Y)).mp (hu.poly.mono he)
  have hn := hw.norm_le_norm_of_ev hu he
  refine ⟨w + (y - x) • v, ?_, by simpa [norm_mul] using hn⟩
  simpa using hw.add ((hs.sub hr).smul hV)

/-- Criterion on raw primitives; also used in `IntegralRep` to compare with
the standard real interval integral. -/
theorem RepOn.dc_intervalIntegral_of_increment (hH : RepOn H f (uIcc a b))
    (ha : Represents A a) (hb : Represents B b)
    (hd : Represents D (0 : 𝓡)) (hp : Ev i, DCIncrement (H i) (P i) (A i) (B i) (D i)) :
    CI a b f (intervalIntegral a b f) ∧ Represents
      (fun i => P i (B i) - P i (A i)) (intervalIntegral a b f) := by
  let q i (x : ℝ) := min (max x (min (A i) (B i))) (max (A i) (B i))
  have hq (X : RepresentativeSequence ℝ) (i) : q i (X i) ∈ uIcc (A i) (B i) :=
    ⟨le_min (le_max_right ..) (min_le_max), min_le_right ..⟩
  have hq' {x : 𝓡} (hx : x ∈ uIcc a b) {X : RepresentativeSequence ℝ} (hr : Represents X x) :
      Represents (fun i => q i (X i)) x := by
    simpa only [max_eq_left hx.1, min_eq_left hx.2] using
      (hr.max (ha.min hb)).min (ha.max hb)
  have hf : NearlyInternalOn f (uIcc a b) := ⟨H, hH⟩
  obtain ⟨r, hr⟩ := hf.interval_bounded
  have hh {x y : 𝓡} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) (z) (hz : z ∈ uIcc x y) :
      ‖f z - 0‖ < Real.exp r := by
    rw [sub_zero]
    exact (hr z (ordConnected_uIcc.uIcc_subset hx hy hz)).trans_lt
      (by linarith [Real.add_one_le_exp r])
  have ex (x : 𝓡) (hx : x ∈ uIcc a b) :
      ∃ w : Y, ∀ X : RepresentativeSequence ℝ, Represents X x → (∀ i, X i ∈ uIcc (A i) (B i)) →
        Represents (fun i => P i (X i) - P i (A i)) w := by
    have hs := hq' hx (represents_reprSeq x)
    obtain ⟨w, hw, -⟩ := increment hH hd hp left_mem_uIcc hx ha hs (fun _ => left_mem_uIcc)
      (hq _) 0 r (hh left_mem_uIcc hx)
    refine ⟨w, fun X hX hm => ?_⟩
    obtain ⟨d, hd, he⟩ := increment hH hd hp hx hx hs hX (hq _) hm 0 r (hh hx hx)
    simp at he
    simpa [he] using hd.add hw
  choose! F hF using ex
  have hdif {x y : 𝓡} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b)
      {s t : RepresentativeSequence ℝ} (hs : Represents s x) (ht : Represents t y)
      (h : ∀ i, s i ∈ uIcc (A i) (B i)) (h' : ∀ i, t i ∈ uIcc (A i) (B i)) :
      Represents (fun i => P i (t i) - P i (s i)) (F y - F x) := by
    simpa using (hF y hy t ht h').sub (hF x hx s hs h)
  have hprim : IsPrim f F (uIcc a b) := by
    constructor
    · exact ⟨fun i x => P i (q i x) - P i (A i),
        fun X x hx hX => hF _ hx _ (hq' hx hX) (hq X)⟩
    intro x hx
    apply deriv_est ordConnected_uIcc hf hx
    intro y hy r h
    have hs := hq' hx (represents_reprSeq x)
    have ht := hq' hy (represents_reprSeq y)
    obtain ⟨w, hw, he⟩ := increment hH hd hp hx hy hs ht (hq _) (hq _) _ _ h
    rw [← hw.eq (hdif hx hy hs ht (hq _) (hq _))]
    exact he
  rw [hprim.eq]
  exact ⟨ci_iff.mpr ⟨F, hprim, rfl⟩,
    hdif left_mem_uIcc right_mem_uIcc ha hb (fun _ => left_mem_uIcc) (fun _ => right_mem_uIcc)⟩

end

/-! ### Primitive by mesh sums -/

section
variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
omit [Scale]

/-- Portion of a mesh interval up to x. -/
private def wt (l d : ℝ) (k : ℕ) (x : ℝ) :=
  min x (l + (k + 1 : ℕ) * d) - min x (l + k * d)

private theorem wt_inc (l : ℝ) (k : ℕ) {x y d : ℝ} (h : x ≤ y) (hd : 0 < d) :
    wt l d k x = wt l d k y ∨ (wt l d k x ≤ wt l d k y ∧
      l + k * d ∈ Icc (x - d) (y + d)) := by
  simp only [mem_Icc, wt, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  grind

private def mesh (l u d : ℝ) (g : ℝ → E) (x : ℝ) :=
  ∑ k ∈ Finset.range ⌈(u - l) / d⌉₊, wt l d k x • g (l + k * d)

/-- Left-sampled Riemann sum, mesh of step d from min a b. -/
@[no_expose] def meshIntegral (a b d : ℝ) (g : ℝ → E) :=
  mesh (min a b) (max a b) d g b - mesh (min a b) (max a b) d g a

private theorem mesh_inc (a b : ℝ) {d : ℝ} (hd : 0 < d) (g : ℝ → E) :
    DCIncrement g (mesh (min a b) (max a b) d g) a b d := by
  intro x hx y hy c R hg
  wlog h : x ≤ y generalizing x y
  · rw [← norm_neg, neg_sub', neg_sub, ← neg_smul, neg_sub, abs_sub_comm]
    exact this y hy x hx (by rwa [min_comm, max_comm]) (le_of_not_ge h)
  let l := min a b
  let m := ⌈(max a b - l) / d⌉₊
  have sum {t} (ht : t ∈ uIcc a b) :
      ∑ k ∈ Finset.range m, wt l d k t = t - l := by
    have stop : max a b ≤ l + m * d :=
      sub_le_iff_le_add'.mp ((div_le_iff₀ hd).mp (Nat.le_ceil _))
    unfold wt
    rw [Finset.sum_range_sub (fun k : ℕ => min t (l + k * d)),
      Nat.cast_zero, zero_mul, add_zero, min_eq_left (ht.2.trans stop), min_eq_right ht.1]
  have he : y - x = ∑ k ∈ Finset.range m, (wt l d k y - wt l d k x) := by
    rw [Finset.sum_sub_distrib, sum hy, sum hx, sub_sub_sub_cancel_right]
  rw [mesh, mesh, ← Finset.sum_sub_distrib, abs_of_nonneg (sub_nonneg.mpr h), he,
    Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro k _
  rw [← sub_smul, ← smul_sub]
  rcases wt_inc (min a b) k h hd with e | ⟨he, hk⟩
  · simp [l, e]
  rw [min_eq_left h, max_eq_right h] at hg
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr he)]
  exact mul_le_mul_of_nonneg_left (hg _ hk) (sub_nonneg.mpr he)

end

omit [ModelVectorSpace Y Y₀] in
/-- Left-sampled Riemann sums of negligible mesh represent the interval integral. -/
theorem RepOn.ci
    [∀ i, SeminormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]
    {F : ∀ i, ℝ → Y₀ i} (hf : RepOn F f (uIcc a b))
    {α β : RepresentativeSequence ℝ} (ha : Represents α a) (hb : Represents β b)
    {d : RepresentativeSequence ℝ} (hd : ∀ i, 0 < d i) (hr : Rapid d) :
    Represents (fun i => meshIntegral (α i) (β i) (d i) (F i)) (intervalIntegral a b f) :=
  (hf.dc_intervalIntegral_of_increment ha hb (represents_zero_iff.mpr hr)
    (.of_forall fun i => mesh_inc _ _ (hd i) _)).2

private theorem NearlyInternalOn.primitive (hf : NearlyInternalOn f (uIcc a b)) :
    ∃ F, IsPrim f F (uIcc a b) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  obtain ⟨H, hH⟩ := hf
  obtain ⟨d, hd, hr⟩ := exists_pos_rapid
  obtain ⟨F, hF, -⟩ := ci_iff.mp
    (hH.dc_intervalIntegral_of_increment (represents_reprSeq a) (represents_reprSeq b)
    (represents_zero_iff.mpr hr) (.of_forall fun i => mesh_inc _ _ (hd i) _)).1
  exact ⟨F, hF⟩

section
variable {X : Type} {X₀ : ℕ → Type}
variable [Model X X₀]
variable {S : Set X}

/-- NI dependence on parameters and both endpoints. -/
theorem NearlyInternalOn.ci {l r : X → 𝓡} {F : X → 𝓡 → Y}
    (hF : NearlyInternalOn (fun p : X × 𝓡 => F p.1 p.2) {p | p.1 ∈ S ∧ p.2 ∈ uIcc (l p.1) (r p.1)})
    (hl : NearlyInternalOn l S) (hr : NearlyInternalOn r S) :
    NearlyInternalOn (fun x => intervalIntegral (l x) (r x) (F x)) S := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  obtain ⟨g, hg⟩ := hF
  obtain ⟨A, hA⟩ := hl
  obtain ⟨B, hB⟩ := hr
  obtain ⟨d, hd, hr⟩ := exists_pos_rapid
  refine ⟨fun i x => meshIntegral (A i x) (B i x) (d i) (fun t => g i (x, t)), ?_⟩
  intro x z hz hx
  have h : RepOn (fun i t => g i (x i, t)) (F z) (uIcc (l z) (r z)) :=
    fun _ _ ht hs => hg ⟨hz, ht⟩ (hx.prod hs)
  exact h.ci (hA hz hx) (hB hz hx) hd hr

theorem NearlyInternalOn.intervalIntegral_const {F : X → 𝓡 → Y}
    (hF : NearlyInternalOn (fun p : X × 𝓡 => F p.1 p.2) (S ×ˢ uIcc a b)) :
    NearlyInternalOn (fun x => AsymptoticField.intervalIntegral a b (F x)) S :=
  hF.ci (const _) (const _)

variable {I : Set 𝓡}

theorem NearlyInternalOn.intervalIntegral_right {I : Set 𝓡} {a : 𝓡} (hf : NearlyInternalOn f I)
    (hI : I.OrdConnected) (ha : a ∈ I) :
    NearlyInternalOn (fun x => AsymptoticField.intervalIntegral a x f) I :=
  NearlyInternalOn.ci (hf.comp NearlyInternalOn.id.snd
    (fun _ h => hI.uIcc_subset ha h.1 h.2)) (.const _) .id

theorem ni_intervalIntegral_right (hf : NearlyInternal f)
    (a : 𝓡) : NearlyInternal (fun x => intervalIntegral a x f) :=
  hf.intervalIntegral_right ordConnected_univ trivial

theorem NearlyInternalOn.intervalIntegral_joint {f : X × 𝓡 → Y}
    (hf : NearlyInternalOn f (S ×ˢ I)) (hI : I.OrdConnected) (ha : a ∈ I) :
    NearlyInternalOn (fun p => AsymptoticField.intervalIntegral a p.2
      (fun t => f (p.1, t))) (S ×ˢ I) := by
  refine NearlyInternalOn.ci ?_ (.const _) NearlyInternalOn.id.snd
  exact hf.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
    (fun _ hp => ⟨hp.1.1, hI.uIcc_subset ha hp.1.2 hp.2⟩)

/-- Like `NearlyInternalOn.intervalIntegral_joint`, with time first. -/
theorem NearlyInternalOn.intervalIntegral_joint_left {f : 𝓡 × X → Y}
    (hf : NearlyInternalOn f (I ×ˢ S)) (hI : I.OrdConnected) (ha : a ∈ I) :
    NearlyInternalOn (fun p => AsymptoticField.intervalIntegral a p.1
      (fun t => f (t, p.2))) (I ×ˢ S) := by
  exact ((hf.swapPair.intervalIntegral_joint hI ha).swapPair)

end

/-! ### FTC and linearity -/

/-- Variant requiring derivatives only on the interior, if f itself is NI. -/
theorem NearlyInternalOn.intervalIntegral_eq_sub {F : 𝓡 → Y} (hf : NearlyInternalOn f (uIcc a b))
    (hF : NearlyInternalOn F (uIcc a b))
    (hd : ∀ x ∈ uIoo a b, HasDerivAt F (f x) x) :
    AsymptoticField.intervalIntegral a b f = F b - F a := by
  obtain ⟨G, hg⟩ := hf.primitive
  exact hg.eq.trans (hg.uniq hF hd)

@[simp] theorem intervalIntegral_const (a b : 𝓡) (y : Y) :
    intervalIntegral a b (fun _ => y) = (b - a) • y := by
  rw [sub_smul]
  exact intervalIntegral_eq_sub (NearlyInternalOn.id.smul (.const y)) fun x _ => by
    simpa using ((hasDerivAt_id' x).smul_const y).hasDerivWithinAt (s := uIcc a b)

@[simp] theorem intervalIntegral_same (a : 𝓡) (f : 𝓡 → Y) : intervalIntegral a a f = 0 := by
  rw [intervalIntegral_congr (g := fun _ => f a)
    (by simp), intervalIntegral_const, sub_self, zero_smul]

theorem intervalIntegral_eq_zero_of_uIcc (h : ∀ x ∈ uIcc a b, f x = 0) :
    intervalIntegral a b f = 0 := by
  rw [intervalIntegral_congr (g := fun _ => 0)
    (fun x hx => h x hx), intervalIntegral_const, smul_zero]

theorem intervalIntegral_symm (hf : NearlyInternalOn f (uIcc a b)) :
    intervalIntegral b a f = -intervalIntegral a b f := by
  obtain ⟨F, hF⟩ := hf.primitive
  rw [hF.eq, neg_sub]
  rw [uIcc_comm] at hF
  exact hF.eq

theorem intervalIntegral_add (hf : NearlyInternalOn f (uIcc a b))
    (hg : NearlyInternalOn g (uIcc a b)) :
    intervalIntegral a b (fun x => f x + g x) = intervalIntegral a b f + intervalIntegral a b g := by
  obtain ⟨F, hF⟩ := hf.primitive
  obtain ⟨G, hG⟩ := hg.primitive
  rw [hF.eq, hG.eq, ← add_sub_add_comm]
  exact intervalIntegral_eq_sub (hF.1.add hG.1) fun x hx => (hF.2 x hx).add (hG.2 x hx)

theorem intervalIntegral_smul (hf : NearlyInternalOn f (uIcc a b)) (r : 𝓡) :
    intervalIntegral a b (fun x => r • f x) = r • intervalIntegral a b f := by
  obtain ⟨F, hF⟩ := hf.primitive
  rw [hF.eq, smul_sub]
  exact intervalIntegral_eq_sub
    ((NearlyInternalOn.const r).smul hF.1) fun x hx => (hF.2 x hx).const_smul r

theorem isNIFunctional_intervalIntegral (a b : 𝓡) :
    IsNIFunctional (Y := Y) (uIcc a b) (intervalIntegral a b) where
  congr := intervalIntegral_congr
  add := intervalIntegral_add
  smul := intervalIntegral_smul
  ni := NearlyInternalOn.intervalIntegral_const

theorem intervalIntegral_neg (hf : NearlyInternalOn f (uIcc a b)) :
    intervalIntegral a b (fun x => -f x) = -intervalIntegral a b f := by
  simpa using intervalIntegral_smul hf (-1)

theorem intervalIntegral_sub (hf : NearlyInternalOn f (uIcc a b))
    (hg : NearlyInternalOn g (uIcc a b)) :
    intervalIntegral a b (fun x => f x - g x) = intervalIntegral a b f - intervalIntegral a b g := by
  exact (isNIFunctional_intervalIntegral ..).sub hf hg

theorem intervalIntegral_sum {ι : Type} {F : ι → 𝓡 → Y} {s : Finset ι}
    (h : ∀ i ∈ s, NearlyInternalOn (F i) (uIcc a b)) :
    intervalIntegral a b (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, intervalIntegral a b (F i) := by
  exact (isNIFunctional_intervalIntegral ..).sum h

section
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

theorem intervalIntegral_prod (hf : NearlyInternalOn f (uIcc a b))
    {g : 𝓡 → Z} (hg : NearlyInternalOn g (uIcc a b)) :
    intervalIntegral a b (fun x => (f x, g x)) =
      (intervalIntegral a b f, intervalIntegral a b g) := by
  obtain ⟨F, hF⟩ := hf.primitive
  obtain ⟨G, hG⟩ := hg.primitive
  rw [hF.eq, hG.eq]
  exact intervalIntegral_eq_sub (hF.1.prod hG.1) fun x hx => (hF.2 x hx).prodMk (hG.2 x hx)

theorem intervalIntegral_map (hf : NearlyInternalOn f (uIcc a b))
    {L : Y →L[𝓡] Z} (hL : NearlyInternal L) :
    intervalIntegral a b (fun x => L (f x)) = L (intervalIntegral a b f) := by
  obtain ⟨F, hF⟩ := hf.primitive
  rw [hF.eq, map_sub]
  exact intervalIntegral_eq_sub
    (hL.after hF.1) fun x hx => L.hasFDerivAt.comp_hasDerivWithinAt x (hF.2 x hx)

variable [FiniteDimensional 𝓡 Y]

theorem intervalIntegral_clm (hf : NearlyInternalOn f (uIcc a b)) (L : Y →L[𝓡] Z) :
    intervalIntegral a b (fun x => L (f x)) = L (intervalIntegral a b f) :=
  intervalIntegral_map hf (NearlyInternalOn.id.clm L)

theorem intervalIntegral_lm (hf : NearlyInternalOn f (uIcc a b)) (L : Y →ₗ[𝓡] Z) :
    intervalIntegral a b (fun t => L (f t)) = L (intervalIntegral a b f) :=
  intervalIntegral_clm hf L.toContinuousLinearMap

theorem intervalIntegral_star [StarAddMonoid Y] [StarModule 𝓡 Y] [ContinuousStar Y]
    (hf : NearlyInternalOn f (uIcc a b)) :
    intervalIntegral a b (fun t => star (f t)) = star (intervalIntegral a b f) :=
  intervalIntegral_clm hf (starL' 𝓡).toContinuousLinearMap

theorem intervalIntegral_eval {ι : Type} [Fintype ι]
    {f : 𝓡 → ι → Y} (hf : NearlyInternalOn f (uIcc a b)) (i) :
    intervalIntegral a b (fun t => f t i) = intervalIntegral a b f i :=
  intervalIntegral_clm hf (ContinuousLinearMap.proj i)

end

theorem intervalIntegral_smul_const {g : 𝓡 → 𝓡} (hg : NearlyInternalOn g (uIcc a b)) (v : Y) :
    intervalIntegral a b (fun x => g x • v) = intervalIntegral a b g • v :=
  intervalIntegral_clm hg ((ContinuousLinearMap.id 𝓡 𝓡).smulRight v)

theorem intervalIntegral_ofReal {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f (uIcc a b)) :
    intervalIntegral a b (fun x => (f x : 𝓒)) = ((intervalIntegral a b f : 𝓡) : 𝓒) :=
  intervalIntegral_clm hf cOfRealCLM

section
variable {A : Type} {A₀ : ℕ → Type} [Model A A₀] [NormedRing A] [NormedAlgebra 𝓡 A]
variable [ModelVectorSpace A A₀] [FiniteDimensional 𝓡 A] {v : 𝓡 → A}

theorem intervalIntegral_const_mul (hv : NearlyInternalOn v (uIcc a b)) (c : A) :
    intervalIntegral a b (fun x => c * v x) = c * intervalIntegral a b v :=
  intervalIntegral_clm hv (ContinuousLinearMap.mul 𝓡 A c)

theorem intervalIntegral_mul_const (hv : NearlyInternalOn v (uIcc a b)) (c : A) :
    intervalIntegral a b (fun x => v x * c) = intervalIntegral a b v * c :=
  intervalIntegral_clm hv ((ContinuousLinearMap.mul 𝓡 A).flip c)

end

/-! ### Dependence on endpoints and changes of variables -/

private theorem hull (a b c : 𝓡) : ∃ d e, uIcc a b ∪ uIcc b c = uIcc d e := by
  unfold uIcc
  rw [Icc_union_Icc' ((min_le_left ..).trans (le_max_right ..))
    ((min_le_right ..).trans (le_max_left ..))]
  refine ⟨_, _, (uIcc_of_le ?_).symm⟩
  exact (min_le_left ..).trans (min_le_max.trans (le_max_left ..))

theorem intervalIntegral_add_adjacent (hab : NearlyInternalOn f (uIcc a b))
    (hbc : NearlyInternalOn f (uIcc b c)) :
    intervalIntegral a b f + intervalIntegral b c f = intervalIntegral a c f := by
  obtain ⟨d, e, he⟩ := hull a b c
  have h := hab.union_closed hbc kSet_uIcc.cSet.openRep_compl kSet_uIcc.cSet.openRep_compl
  rw [he] at h
  obtain ⟨F, hF⟩ := h.primitive
  have h {x y} (hx : x ∈ uIcc d e) (hy : y ∈ uIcc d e) : intervalIntegral x y f = F y - F x :=
    intervalIntegral_eq_sub_of_derivWithin ordConnected_uIcc hF.1 hF.2 hx hy
  have ha : a ∈ uIcc d e := by rw [← he]; exact Or.inl left_mem_uIcc
  have hb : b ∈ uIcc d e := by rw [← he]; exact Or.inl right_mem_uIcc
  have hc : c ∈ uIcc d e := by rw [← he]; exact Or.inr right_mem_uIcc
  rw [h ha hb, h hb hc, h ha hc, add_comm, sub_add_sub_cancel]

theorem NearlyInternalOn.intervalIntegral_adjacent {I : Set 𝓡}
    (hf : NearlyInternalOn f I) (hI : I.OrdConnected)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    AsymptoticField.intervalIntegral a b f + AsymptoticField.intervalIntegral b c f =
      AsymptoticField.intervalIntegral a c f :=
  intervalIntegral_add_adjacent (hf.mono (hI.uIcc_subset ha hb)) (hf.mono (hI.uIcc_subset hb hc))

theorem NearlyInternalOn.intervalIntegral_sub_intervalIntegral {I : Set 𝓡}
    (hf : NearlyInternalOn f I) (hI : I.OrdConnected)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    AsymptoticField.intervalIntegral a c f - AsymptoticField.intervalIntegral a b f =
      AsymptoticField.intervalIntegral b c f := by
  rw [← hf.intervalIntegral_adjacent hI ha hb hc, add_sub_cancel_left]

theorem NearlyInternalOn.intervalIntegral_extend {I : Set 𝓡}
    (hf : NearlyInternalOn f I) (hI : I.OrdConnected)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hz : ∀ x ∈ uIcc b c, f x = 0) :
    AsymptoticField.intervalIntegral a b f = AsymptoticField.intervalIntegral a c f := by
  rw [← hf.intervalIntegral_adjacent hI ha hb hc, intervalIntegral_eq_zero_of_uIcc hz, add_zero]

theorem norm_intervalIntegral_le {A : ℝ} (hf : NearlyInternalOn f (uIcc a b))
    (h : ∀ x ∈ uIcc a b, ‖f x‖ ≤ A) : ‖intervalIntegral a b f‖ ≤ ‖b - a‖ * A := by
  obtain ⟨F, hF⟩ := hf.primitive
  rw [hF.eq]
  exact hF.1.norm_sub_le' hF.2 h

variable {M : ℝ}

theorem norm_intervalIntegral_le_short (hf : NearlyInternalOn f (uIcc a b)) (hl : ‖b - a‖ ≤ 1)
    (h : ∀ t ∈ uIcc a b, ‖f t‖ ≤ M) : ‖intervalIntegral a b f‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h a left_mem_uIcc)
  exact (norm_intervalIntegral_le hf h).trans (mul_le_of_le_one_left hM hl)

theorem norm_intervalIntegral_le_unit (hf : NearlyInternalOn f (uIcc 0 1))
    (h : ∀ t ∈ uIcc 0 1, ‖f t‖ ≤ M) : ‖intervalIntegral 0 1 f‖ ≤ M :=
  norm_intervalIntegral_le_short hf (by simp) h

/-- NI integrands have running primitives; fundamental theorem on any interval. -/
theorem hasDerivWithinAt_intervalIntegral {I : Set 𝓡} (hI : I.OrdConnected)
    (hf : NearlyInternalOn f I) (ha : a ∈ I) (hb : b ∈ I) :
    HasDerivWithinAt (fun x => intervalIntegral a x f) (f b) I b := by
  apply deriv_est hI hf hb
  intro y hy r h
  have hg := hf.mono (hI.uIcc_subset hb hy)
  rw [hf.intervalIntegral_sub_intervalIntegral hI ha hb
    hy, ← intervalIntegral_const, ← intervalIntegral_sub hg (.const _)]
  exact norm_intervalIntegral_le (hg.sub (.const _)) fun z hz => (h z hz).le

theorem hasDerivAt_intervalIntegral (hf : NearlyInternal f) (a b : 𝓡) :
    HasDerivAt (fun x => intervalIntegral a x f) (f b) b :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_intervalIntegral ordConnected_univ hf trivial trivial)

theorem intervalIntegral_substitution {I : Set 𝓡} (hI : I.OrdConnected) (hf : NearlyInternalOn f I)
    {g g' : 𝓡 → 𝓡} (hg : NearlyInternalOn g (uIcc a b)) (hm : MapsTo g (uIcc a b) I)
    (hd : ∀ x ∈ uIcc a b, HasDerivWithinAt g (g' x) (uIcc a b) x) :
    intervalIntegral a b (fun x => g' x • f (g x)) = intervalIntegral (g a) (g b) f := by
  have ha := hm left_mem_uIcc
  have h (x) (hx : x ∈ uIcc a b) :=
    (hasDerivWithinAt_intervalIntegral hI hf ha (hm hx)).scomp x (hd x hx) hm
  rw [intervalIntegral_eq_sub ((hf.intervalIntegral_right hI ha).comp hg hm) h,
    intervalIntegral_same, sub_zero]

variable {d : 𝓡}

theorem intervalIntegral_affine {d : 𝓡} (hf : NearlyInternalOn f (uIcc (c + a * d) (c + b * d))) :
    d • intervalIntegral a b (fun x => f (c + x * d)) =
      intervalIntegral (c + a * d) (c + b * d) f := by
  have hm := affine_uIcc (a := a) (b := b) (c := c) (d := d)
  have hg : NearlyInternalOn (fun x => c + x * d) (uIcc a b) := by fun_prop
  rw [← intervalIntegral_smul (hf.comp hg hm)]
  exact intervalIntegral_substitution (g' := fun _ => d) ordConnected_uIcc hf hg hm
    (fun x _ => (dc_affine c d x).hasDerivWithinAt)

theorem intervalIntegral_affine_zero (hf : NearlyInternalOn f (uIcc c (c + b * d))) :
    d • intervalIntegral 0 b (fun x => f (c + x * d)) = intervalIntegral c (c + b * d) f := by
  revert hf
  simpa only [zero_mul, add_zero] using intervalIntegral_affine (a := 0)
    (b := b) (c := c) (d := d) (f := f)

theorem intervalIntegral_affine_split {I : Set 𝓡} (hf : NearlyInternalOn f I) (ord : I.OrdConnected)
    (ha : a ∈ I) (hc : c ∈ I) (hb : c + b * d ∈ I) :
    intervalIntegral a (c + b * d) f = intervalIntegral a c f +
      d • intervalIntegral 0 b (fun x => f (c + x * d)) := by
  have h := hf.mono (ord.uIcc_subset hc hb)
  rw [intervalIntegral_affine_zero h, intervalIntegral_add_adjacent
    (hf.mono (ord.uIcc_subset ha hc)) h]

theorem intervalIntegral_unit (hf : NearlyInternalOn f (uIcc a b)) :
    intervalIntegral a b f = (b - a) • intervalIntegral 0 1 (fun t => f (a + t * (b - a))) := by
  simpa using (intervalIntegral_affine_zero (c := a) (b := 1) (d := b - a) (f := f) (by simpa)).symm

theorem intervalIntegral_comp_add_left (hf : NearlyInternalOn f (uIcc (c + a) (c + b))) :
    intervalIntegral a b (fun x => f (c + x)) = intervalIntegral (c + a) (c + b) f := by
  revert hf
  simpa only [mul_one, one_smul] using intervalIntegral_affine (a := a)
    (b := b) (c := c) (d := 1) (f := f)

theorem intervalIntegral_comp_neg (hf : NearlyInternalOn f (uIcc (-a) (-b))) :
    intervalIntegral a b (fun x => f (-x)) = - intervalIntegral (-a) (-b) f := by
  rw [eq_neg_iff_add_eq_zero, ← neg_eq_iff_add_eq_zero]
  revert hf
  simpa only [mul_neg_one, zero_add, neg_smul, one_smul] using
    intervalIntegral_affine (a := a) (b := b) (c := 0) (d := -1) (f := f)

theorem intervalIntegral_comp_mul_right (hf : NearlyInternalOn f (uIcc (a * d) (b * d))) :
    d • intervalIntegral a b (fun x => f (x * d)) = intervalIntegral (a * d) (b * d) f := by
  revert hf
  simpa only [zero_add] using intervalIntegral_affine (a := a) (b := b) (c := 0) (d := d) (f := f)

theorem intervalIntegral_parts {g g' : 𝓡 → 𝓡} {f' : 𝓡 → Y}
    (hg : NearlyInternalOn g (uIcc a b)) (hg' : NearlyInternalOn g' (uIcc a b))
    (hf : NearlyInternalOn f (uIcc a b)) (hf' : NearlyInternalOn f' (uIcc a b))
    (hgd : ∀ x ∈ uIcc a b, HasDerivWithinAt g (g' x) (uIcc a b) x)
    (hfd : ∀ x ∈ uIcc a b, HasDerivWithinAt f (f' x) (uIcc a b) x) :
    intervalIntegral a b (fun x => g x • f' x) =
      g b • f b - g a • f a - intervalIntegral a b (fun x => g' x • f x) := by
  rw [eq_sub_iff_add_eq, ← intervalIntegral_add (hg.smul hf') (hg'.smul hf)]
  exact intervalIntegral_eq_sub (hg.smul hf) fun x hx => (hgd x hx).smul (hfd x hx)

theorem intervalIntegral_dirDerivWithin (hf : Regular f) (a b v : 𝓡) :
    intervalIntegral a b (dirDerivWithin univ v f) = v • (f b - f a) := by
  rw [smul_sub]
  exact intervalIntegral_eq_sub
    ((NearlyInternalOn.const v).smul (hf.ni.mono (subset_univ _))) fun x _ => by
    have h := ((hf.diff x trivial).hasFDerivWithinAt.hasFDerivAt Filter.univ_mem).hasDerivAt
    simpa only [dirDerivWithin, ← map_smul, smul_eq_mul, mul_one] using!
      (h.const_smul v).hasDerivWithinAt (s := uIcc a b)

theorem intervalIntegral_eq_zero_of_uIoo (hf : NearlyInternalOn f (uIcc a b))
    (h : ∀ x ∈ uIoo a b, f x = 0) :
    intervalIntegral a b f = 0 := by
  rw [hf.intervalIntegral_eq_sub (NearlyInternalOn.const 0), sub_self]
  intro x hx
  rw [h x hx]
  exact hasDerivAt_const ..

theorem NearlyInternalOn.intervalIntegral_eq_of_support {I : Set 𝓡}
    (hf : NearlyInternalOn f I) (hI : I.OrdConnected)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (hs : ∀ x ∈ I, f x ≠ 0 → x ∈ Icc a b ∩ Icc c d) :
    AsymptoticField.intervalIntegral a b f = AsymptoticField.intervalIntegral c d f := by
  rw [← hf.intervalIntegral_adjacent hI hc ha hd, ← hf.intervalIntegral_adjacent hI ha hb hd,
    intervalIntegral_eq_zero_of_uIoo (hf.mono (hI.uIcc_subset hc ha)),
    intervalIntegral_eq_zero_of_uIoo (hf.mono (hI.uIcc_subset hb hd)), add_zero, zero_add]
  · intro x hx
    by_contra hn
    obtain ⟨⟨-, p⟩, -, q⟩ := hs x (hI.uIcc_subset hb hd (uIoo_subset_uIcc_self hx)) hn
    exact hx.1.not_ge (le_min p q)
  · intro x hx
    by_contra hn
    obtain ⟨⟨p, -⟩, q, -⟩ := hs x (hI.uIcc_subset hc ha (uIoo_subset_uIcc_self hx)) hn
    exact hx.2.not_ge (max_le q p)

theorem intervalIntegral_on_support (ha : c ≤ a) (hd : b ≤ d)
    (hf : NearlyInternal f) (hc : ∀ x, x ∉ Icc a b → f x = 0) :
    intervalIntegral c d f = intervalIntegral a b f := by
  refine hf.intervalIntegral_eq_of_support ordConnected_univ trivial trivial trivial trivial ?_
  intro x _ hn
  have m : x ∈ Icc a b := of_not_not fun h => hn (hc x h)
  exact ⟨Icc_subset_Icc ha hd m, m⟩

/-! ### Periodic functions -/

variable {P : 𝓡}

theorem intervalIntegral_period (hf : NearlyInternal f) (hp : Function.Periodic f P) (x : 𝓡) :
    intervalIntegral x (x + P) f = intervalIntegral 0 P f := by
  have h (a b : 𝓡) := hf.mono (subset_univ (uIcc a b))
  have e : intervalIntegral P (x + P) f = intervalIntegral 0 x f := by
    simpa only [add_comm P, zero_add, hp _] using
      (intervalIntegral_comp_add_left (h (P + 0) (P + x))).symm
  apply add_left_cancel (a := intervalIntegral 0 x f)
  rw [intervalIntegral_add_adjacent (h ..) (h ..), add_comm
    (intervalIntegral ..), ← e, intervalIntegral_add_adjacent (h ..) (h ..)]

theorem intervalIntegral_shift_period (hf : NearlyInternal f) (hp : Function.Periodic f P) (x : 𝓡) :
    intervalIntegral 0 P (fun t => f (x + t)) = intervalIntegral 0 P f := by
  rw [intervalIntegral_comp_add_left (hf.mono (subset_univ _)),
    add_zero, intervalIntegral_period hf hp]

variable {p : 𝓡}

theorem intervalIntegral_neg_period (hf : NearlyInternal f) (hp : Function.Periodic f p) :
    intervalIntegral 0 p (fun x => f (-x)) = intervalIntegral 0 p f := by
  rw [intervalIntegral_comp_neg (hf.mono (subset_univ _)), neg_zero,
    ← intervalIntegral_period hf hp (-p), neg_add_cancel]
  exact (intervalIntegral_symm (hf.mono (subset_univ _))).symm

theorem intervalIntegral_right_periodic (hf : NearlyInternal f) (hp : Function.Periodic f p)
    (hz : intervalIntegral 0 p f = 0) (a : 𝓡) :
    Function.Periodic (fun x => intervalIntegral a x f) p := by
  intro x
  dsimp only
  rw [← hf.intervalIntegral_adjacent (b := x) ordConnected_univ trivial trivial trivial,
    intervalIntegral_period hf hp, hz, add_zero]

/-! ### Ordered estimates -/

private theorem IsPrim.mono {f F : 𝓡 → 𝓡} (hp : IsPrim f F (uIcc a b))
    (h : ∀ x ∈ uIcc a b, 0 ≤ f x) : MonotoneOn F (uIcc a b) := by
  refine hp.1.monotoneOn_of_deriv_nonneg ordConnected_uIcc (fun x hx => ?_)
  have hx' := interior_subset hx
  exact ⟨_, (hp.2 x hx').hasDerivAt (mem_interior_iff_mem_nhds.mp hx), h x hx'⟩

theorem intervalIntegral_nonneg {f : 𝓡 → 𝓡} (hab : a ≤ b) (hf : NearlyInternalOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, 0 ≤ f x) : 0 ≤ intervalIntegral a b f := by
  rw [← uIcc_of_le hab] at hf h
  obtain ⟨F, hp⟩ := hf.primitive
  rw [hp.eq, sub_nonneg]
  exact hp.mono h left_mem_uIcc right_mem_uIcc hab

theorem intervalIntegral_pos {f : 𝓡 → 𝓡} (hab : a < b) (hf : NearlyInternalOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, 0 ≤ f x) (hp : ∃ x ∈ Icc a b, 0 < f x) : 0 < intervalIntegral a b f := by
  rw [← uIcc_of_le hab.le] at hf h
  obtain ⟨F, hp'⟩ := hf.primitive
  have hm := hp'.mono h
  rw [hp'.eq, sub_pos]
  rw [uIcc_of_le hab.le] at hp' hm
  by_contra! he
  have hc : EqOn F (fun _ => F a) (Icc a b) := fun x hx =>
    le_antisymm ((hm hx ⟨hab.le, le_rfl⟩ hx.2).trans he) (hm ⟨le_rfl, hab.le⟩ hx hx.1)
  obtain ⟨x, hx, hh⟩ := hp
  exact hh.ne' ((col_uniqueDiffOn_Icc hab x hx).eq_deriv _ (hp'.2 _ hx)
    ((hasDerivWithinAt_const ..).congr hc (hc hx)))

theorem intervalIntegral_mono {f g : 𝓡 → 𝓡} (hab : a ≤ b)
    (hf : NearlyInternalOn f (Icc a b)) (hg : NearlyInternalOn g (Icc a b))
    (h : ∀ x ∈ Icc a b, f x ≤ g x) : intervalIntegral a b f ≤ intervalIntegral a b g := by
  have hp := intervalIntegral_nonneg hab (hg.sub hf) fun x hx => sub_nonneg.mpr (h x hx)
  rw [← uIcc_of_le hab] at hf hg
  rwa [intervalIntegral_sub hg hf, sub_nonneg] at hp

/-- Comparison in norm against a nonnegative majorant. -/
theorem norm_intervalIntegral_le_norm_intervalIntegral {A : ℝ}
    {g : 𝓡 → 𝓡} (hf : NearlyInternalOn f (uIcc a b))
    (hg : NearlyInternalOn g (uIcc a b)) (hn : ∀ x ∈ uIcc a b, 0 ≤ g x) (ha : 0 ≤ A)
    (h : ∀ x ∈ uIcc a b, ‖f x‖ ≤ A * ‖g x‖) :
    ‖intervalIntegral a b f‖ ≤ A * ‖intervalIntegral a b g‖ := by
  wlog hab : a ≤ b generalizing a b
  · have hf' : NearlyInternalOn f (uIcc b a) := by rwa [uIcc_comm]
    have hg' : NearlyInternalOn g (uIcc b a) := by rwa [uIcc_comm]
    rw [intervalIntegral_symm hf', intervalIntegral_symm hg', norm_neg, norm_neg]
    exact this hf' hg' (by rwa [uIcc_comm]) (by rwa [uIcc_comm]) (le_of_not_ge hab)
  obtain ⟨L, hL, hL', he⟩ := ModelVectorSpace.dc_norming (intervalIntegral a b f)
  rw [← he, ← intervalIntegral_map hf hL]
  apply (isNIFunctional_intervalIntegral a b).norm_le _ (hL.after hf) hg hn ha
  · intro x hx
    exact (L.le_of_opNorm_le hL' _).trans (by rw [one_mul]; exact h x hx)
  · intro f g
    rw [uIcc_of_le hab]
    exact intervalIntegral_mono hab

/-! ### Fubini

The key observation is a short proof of Fubini by the fundamental theorem
of calculus: to verify an antiderivative, look at its divided difference
and extend it over the diagonal. This uses NI preservation but no estimates.
-/

namespace IsNIFunctional
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]
variable {T : Set I} {L : (I → Y) → Z}

/-- Fubini: integration commutes with every NI functional. -/
theorem comm_intervalIntegral (h : IsNIFunctional T L) {a b : 𝓡} {f : 𝓡 → I → Y}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (uIcc a b ×ˢ T)) :
    intervalIntegral a b (fun x => L (f x)) = L (fun i => intervalIntegral a b (fun x => f x i)) := by
  let F x i := intervalIntegral a x (fun t => f t i)
  have hF : NearlyInternalOn (fun p => F p.1 p.2) (uIcc a b ×ˢ T) :=
    hf.intervalIntegral_joint_left ordConnected_uIcc left_mem_uIcc
  rw [intervalIntegral_eq_sub (h.ni (f := F) hF)]
  · simp [F, h.zero]
  intro x hx
  -- The extended slope for the derivative test
  let g y i := intervalIntegral 0 1 (fun t => f (x + t * (y - x)) i)
  have hg : NearlyInternalOn (fun p => g p.1 p.2) (uIcc a b ×ˢ T) := by
    apply NearlyInternalOn.intervalIntegral_const
    refine hf.comp (f := fun p : (_ × _) × _ => (x + p.2 * (p.1.1 - x), p.1.2)) (by fun_prop) ?_
    rintro ⟨⟨y, i⟩, t⟩ ⟨⟨hy, hi⟩, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    exact ⟨(convex_uIcc (𝕜 := 𝓡) a b).add_smul_sub_mem hx hy ht, hi⟩
  rw [show f x = g x by ext; simp [g], hasDerivWithinAt_iff_tendsto_slope]
  apply Tendsto.congr' _
    (((h.ni (f := g) hg).continuousOn x hx).mono sdiff_subset)
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  rw [slope_def_module, ← h.sub (hF.holdLeft hy.1) (hF.holdLeft hx)]
  have e : L (fun i => F y i - F x i) = (y - x) • L (g y) := by
    rw [← h.smul (hg.holdLeft hy.1)]
    apply h.congr
    intro i hi
    exact ((hf.holdRight hi).intervalIntegral_sub_intervalIntegral
      ordConnected_uIcc left_mem_uIcc hx hy.1).trans
      (intervalIntegral_unit ((hf.holdRight hi).mono (ordConnected_uIcc.uIcc_subset hx hy.1)))
  rw [e, inv_smul_smul₀ (sub_ne_zero.mpr hy.2)]

end IsNIFunctional

theorem intervalIntegral_swap {d : 𝓡} {F : 𝓡 → 𝓡 → Y}
    (hF : NearlyInternalOn (fun p : 𝓡 × 𝓡 => F p.1 p.2) (uIcc a b ×ˢ uIcc c d)) :
    intervalIntegral a b (fun x => intervalIntegral c d (F x)) =
      intervalIntegral c d (fun y => intervalIntegral a b (fun x => F x y)) := by
  exact (isNIFunctional_intervalIntegral c d).comm_intervalIntegral hF

end

/-! ### Segment tests for Fréchet derivatives -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {S : Set X} {f : X → Y} {D : X → X →L[𝓡] Y}

theorem intervalIntegral_chord (hf : NearlyInternalOn f S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x) {x v : X}
    (h : MapsTo (fun t => x + t • v) (uIcc (0 : 𝓡) 1) S) (a : 𝓡) :
    intervalIntegral 0 1 (fun t => D (x + t • v) (a • v)) = a • (f (x + v) - f x) := by
  rw [intervalIntegral_eq_sub ((NearlyInternalOn.const a).smul (hf.comp (by fun_prop) h))]
  · simp [smul_sub]
  · intro t ht
    rw [map_smul]
    exact ((hd _ (h ht)).comp_hasDerivWithinAt_of_eq t
      (dc_affine x v t).hasDerivWithinAt h rfl).const_smul a

theorem intervalIntegral_fderiv_segment (hf : NearlyInternalOn f S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (D x) S x) {x v : X}
    (h : MapsTo (fun t => x + t • v) (uIcc (0 : 𝓡) 1) S) :
    intervalIntegral 0 1 (fun t => D (x + t • v) v) = f (x + v) - f x := by
  simpa only [one_smul] using intervalIntegral_chord hf hd h 1

theorem intervalIntegral_dirDerivWithin_segment (hf : NearlyInternalOn f S)
    (hd : DifferentiableOn 𝓡 f S) {x v : X}
    (h : MapsTo (fun t => x + t • v) (uIcc (0 : 𝓡) 1) S) :
    intervalIntegral 0 1 (fun t => dirDerivWithin S v f (x + t • v)) = f (x + v) - f x := by
  exact intervalIntegral_fderiv_segment hf (fun x hx => (hd x hx).hasFDerivWithinAt) h

variable [FiniteDimensional 𝓡 X]

/-- Converse of FTC along segments, assuming nearly internal derivatives. -/
theorem hasFDerivWithinAt_of_intervalIntegral_segment (hs : StarLocal S)
    (hD : ∀ v, NearlyInternalOn (fun z => D z v) S)
    (h : ∀ x v, MapsTo (fun t => x + t • v) (uIcc (0 : 𝓡) 1) S →
      intervalIntegral 0 1 (fun t => D (x + t • v) v) = f (x + v) - f x)
    {x} (hx : x ∈ S) :
    HasFDerivWithinAt f (D x) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  have hc : ContinuousOn D S := continuousOn_clm_apply.mpr fun v => (hD v).continuousOn
  obtain ⟨δ, hd, hb⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) ε he
  filter_upwards [hs x hx, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hd)] with y hy hy'
  rw [← uIcc_of_le zero_le_one] at hy
  have hm : MapsTo (fun t => x + t • (y - x)) (uIcc (0 : 𝓡) 1) S := fun t => hy t
  have hi := (hD (y - x)).comp (by fun_prop) hm
  have bound (t) (ht : t ∈ uIcc (0 : 𝓡) 1) : ‖D (x + t • (y - x)) - D x‖ ≤ ε := by
    rw [← dist_eq_norm]
    apply le_of_lt
    apply hb (hm ht)
    exact step_ball (by rwa [Metric.mem_ball, dist_eq_norm] at hy') (col_unit_le' ht)
  have ht := norm_intervalIntegral_le_unit (hi.sub (.const (D x (y - x)))) fun t ht =>
    (D _ - D x).le_of_opNorm_le (bound t ht) _
  rw [intervalIntegral_sub hi (NearlyInternalOn.const _),
    h x (y - x) hm, intervalIntegral_const] at ht
  simpa using ht

end AsymptoticField

end

end OAI.Analysis

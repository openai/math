module

public import OAI.NumberTheory.BSD.C05.Grid.Select.ShiftLaw
public import OAI.NumberTheory.BSD.C05.Grid.Select.Shift.ExactLaw
import OAI.NumberTheory.BSD.C05.Grid.Select.Shift.Cone
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.C04.Herm.Pad

/-!
# Shift samples and moments
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
open scoped Matrix
namespace OAI.NumberTheory.BSD.C05.Select
variable {ι : Type} [Fintype ι]

@[implicit_reducible] def samples (s : ℕ → ShiftStage ι) (b : Bool) : Samples :=
  ⟨fun n => (s n).P b⟩

def shifts (s : ℕ → ShiftStage ι) (b : Bool) (w : (samples s b).Space) : Sh ι :=
  (s w.1).g b w.2

variable [Nonempty ι]
variable {s : ℕ → ShiftStage ι} {β C : ℝ}

private abbrev Idx (ι : Type) := Bool × ι × ι

private def entry (g : Sh ι) (i : Idx ι) : ℝ := |g i.1 i.2.1 i.2.2|

private lemma bound (g : Sh ι) (k : ℕ) :
    ‖g‖ ^ k ≤ (Fintype.card ι : ℝ)^k * ∑ i, entry g i ^ k := by
  obtain ⟨i, _, h⟩ := Finset.univ.exists_max_image (entry g) Finset.univ_nonempty
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ) * entry g i := by unfold entry; positivity
  have hn : ‖g‖ ≤ (Fintype.card ι : ℝ) * entry g i := by
    refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun b => le_of_sq_le_sq ?_ hnonneg
    rw [Herm.norm_sq]
    calc
      _ ≤ ∑ _ : ι, ∑ _ : ι, entry g i ^ 2 := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ =>
          pow_le_pow_left₀ (norm_nonneg _) ?_ _
        exact h (b, r, t) (Finset.mem_univ _)
      _ = _ := by simp; ring
  refine (pow_le_pow_left₀ (norm_nonneg _) hn k).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.single_le_sum (f := fun i => entry g i ^ k) _ (Finset.mem_univ i)
  exact fun _ _ => pow_nonneg (abs_nonneg _) _

private lemma expect_sum {α : Type*} [Fintype α] (S : Samples) (f : S.Space → α → ℝ) (n) :
    S.expect (fun w => ∑ i, f w i) n = ∑ i, S.expect (fun w => f w i) n := by
  simp_rw [Samples.expect, FinProb.E, Finset.mul_sum]
  exact Finset.sum_comm

lemma shifts_moment (h : ShiftLaw s β C) (b) (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ n in sampleFilter,
      (samples s b).expect (fun w => ‖shifts s b w‖ ^ k) n ≤ allowance ι C k := by
  have ha : ∀ᶠ n in sampleFilter, ∀ i,
      (samples s b).expect (fun w => entry (shifts s b w) i ^ k) n ≤ (C * k)^k :=
    eventually_all.mpr fun i => (h.moment _ _ _ _ k hk).filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [ha] with n hn
  refine ((samples s b).expect_mono (fun w => bound (shifts s b w) k) n).trans ?_
  rw [Samples.expect_const_mul, expect_sum]
  calc
    _ ≤ (Fintype.card ι : ℝ)^k * ∑ _i : Idx ι, (C * k)^k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hn i) (by positivity)
    _ = allowance ι C k := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      unfold allowance Idx
      ring

lemma shifts_allPow (h : ShiftLaw s β C) (b) : (samples s b).AllPow (shifts s b) :=
  .of_moments fun k hk => ⟨_, shifts_moment h b k hk⟩

end OAI.NumberTheory.BSD.C05.Select

/-!
# Orthogonal tests from characteristic functions
-/

namespace OAI.NumberTheory.BSD.C05.Select
variable {ι : Type} [Fintype ι]
open Module (Dual)

/-- Frequency evaluating a single quadratic form. -/
private def q (b : Bool) (v : ι → ℝ) : Dual ℝ (Sh ι) :=
  (Herm.quadLinear ℝ v).comp (LinearMap.proj b)

private lemma q_apply (b) (v : ι → ℝ) (x) : q b v x = (x b).quad v := rfl

private def Allowed (S : Set (ι → ℝ)) (v : ι → ℝ) :=
  ∃ u ∈ S, ∃ t : ℝ, v = t • u

private def Cone (b : Bool) (S : Set (ι → ℝ)) (l : Dual ℝ (Sh ι)) :=
  ∃ (m : ℕ) (v : Fin m → ι → ℝ), (∀ i, Allowed S (v i)) ∧ l = ∑ i, q b (v i)

section
variable {b : Bool} {S : Set (ι → ℝ)} {l l' : Dual ℝ (Sh ι)}

private lemma Cone.zero : Cone b S 0 :=
  ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩

private lemma Cone.one {v} (hv : v ∈ S) : Cone b S (q b v) :=
  ⟨1, fun _ => v, fun _ => ⟨v, hv, 1, (one_smul ℝ v).symm⟩, by simp⟩

private lemma Cone.add (h : Cone b S l) (h' : Cone b S l') :
    Cone b S (l + l') := by
  obtain ⟨m, v, hv, rfl⟩ := h
  obtain ⟨n, w, hw, rfl⟩ := h'
  refine ⟨m+n, Fin.append v w, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases <;> simp [hv,hw]
  · rw [Fin.sum_univ_add]
    simp

private lemma Cone.smul (h : Cone b S l) {t : ℝ} (ht : 0 ≤ t) :
    Cone b S (t • l) := by
  obtain ⟨m, v, hv, rfl⟩ := h
  refine ⟨m, fun i => √t • v i, ?_, ?_⟩
  · intro i
    obtain ⟨u,hu,r,hr⟩ := hv i
    exact ⟨u,hu,√t*r, by beta_reduce; rw [hr, smul_smul]⟩
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => LinearMap.ext fun x => ?_
    rw [LinearMap.smul_apply, q_apply, q_apply, Herm.quad_smul_vec,
      star_trivial, Real.mul_self_sqrt ht, smul_eq_mul]

end

variable {P : Bool → OpenProb} {g : ∀ b, (P b).Ω → Sh ι} {β C : ℝ}

/-- From agreement of characteristic functions on sums of evaluations. -/
private lemma integral_eq_ortho
    (hc : ∀ b, Continuous (g b))
    (he : ∀ b, ExpMoment (P b).μ (g b))
    (hcf : ∀ (m n : ℕ) (v : Fin m → ι → ℝ) (w : Fin n → ι → ℝ),
      (∀ i j, v i ⬝ᵥ w j = 0) →
        let l := (∑ i, q false (v i)) + ∑ i, q true (w i)
        cf (P true).μ (g true) l = cf (P false).μ (g false) l)
    (S : Bool → Set (ι → ℝ)) (h : ∀ v ∈ S false, ∀ w ∈ S true, v ⬝ᵥ w = 0)
    {f : Sh ι → ℝ} (hf : Continuous f)
    (hinv : ∀ x y : Sh ι, (∀ b, ∀ v ∈ S b, (x b).quad v = (y b).quad v) → f x = f y) :
    ∫ w, f (g true w) ∂(P true).μ = ∫ w, f (g false w) ∂(P false).μ := by
  let K : Set (Dual ℝ (Sh ι)) := {l | ∃ a b,
    Cone false (S false) a ∧ Cone true (S true) b ∧ l = a+b}
  have hm b : AEStronglyMeasurable (g b) (P b).μ := (hc b).aestronglyMeasurable
  refine integral_eq_of_cf (S := K) (hm _) (hm _)
    (cf_eq_of_cone ?_ ?_ ?_ (hm _) (hm _) (he _) (he _) ?_) hf ?_
  · exact ⟨0, 0, .zero, .zero, (add_zero _).symm⟩
  · rintro _ ⟨a,b,ha,hb,rfl⟩ _ ⟨c,d,hc,hd,rfl⟩
    exact ⟨_, _, ha.add hc, hb.add hd, add_add_add_comm ..⟩
  · rintro t ht _ ⟨a,b,ha,hb,rfl⟩
    exact ⟨_, _, ha.smul ht, hb.smul ht, smul_add ..⟩
  · rintro _ ⟨a,b,ha,hb,rfl⟩
    obtain ⟨m,v,hv,rfl⟩ := ha
    obtain ⟨n,w,hw,rfl⟩ := hb
    refine hcf _ _ _ _ (fun i j => ?_)
    obtain ⟨x,hx,r,hr⟩ := hv i
    obtain ⟨y,hy,s,hs⟩ := hw j
    rw [hr, hs, smul_dotProduct, dotProduct_smul, h _ hx _ hy, smul_zero, smul_zero]
  · intro x y eq
    refine hinv x y fun b v hv => eq (q b v) ?_
    cases b
    · exact ⟨_, 0, .one hv, .zero, (add_zero _).symm⟩
    · exact ⟨0, _, .zero, .one hv, (zero_add _).symm⟩

end OAI.NumberTheory.BSD.C05.Select

namespace OAI.NumberTheory.BSD.C05.Select
variable {ι : Type} [Fintype ι] {s : ℕ → ShiftStage ι}
variable {P : Bool → OpenProb} {g : ∀ b, (P b).Ω → Sh ι} {β C : ℝ}
variable {L : ∀ b, Loeb (samples s b) (P b)}
variable (hr : ∀ b, (L b).Realizes (shifts s b) (g b))
include hr

omit [Fintype ι] in
private lemma disc_of_tendsto {f : Sh ι → ℝ} {x : ℝ}
    (hf : Continuous f) (hu : ∀ b, (samples s b).UI (fun w => f (shifts s b w)))
    (h : Tendsto (fun n => (s n).diff f) atTop (𝓝 x)) :
    Disc P g f x where
  integrable b := ((hr b).comp _ hf).integrable (hu b)
  eq := tendsto_nhds_unique
    ((((hr true).comp _ hf).transfer (hu _)).sub (((hr false).comp _ hf).transfer (hu _)))
    (h.mono_left Nat.hyperfilter_le_atTop)

open Complex (I)

private lemma cf_eq (h : ShiftLaw s β C) (m n : ℕ) (v : Fin m → ι → ℝ)
    (w : Fin n → ι → ℝ) (ho : ∀ i j, v i ⬝ᵥ w j = 0) :
    let l := (∑ i, q false (v i)) + ∑ i, q true (w i)
    cf (P true).μ (g true) l = cf (P false).μ (g false) l := by
  intro l
  have hl := l.continuous_of_finiteDimensional
  have aux (φ : ℝ → ℝ) (hc : LipschitzWith 1 φ) (hb : ∀ x, |φ x| ≤ 1) :
      ∫ x, φ (l (g true x)) ∂(P true).μ = ∫ x, φ (l (g false x)) ∂(P false).μ := by
    refine sub_eq_zero.mp (disc_of_tendsto hr (f := φ ∘ l)
      (hc.continuous.comp hl) (fun _ => .of_bounded fun _ => hb _) ?_).eq
    simpa only [Function.comp_def, l, LinearMap.add_apply, LinearMap.sum_apply, q_apply]
      using h.ortho m n v w ho φ hc hb
  have hi b : Integrable (fun x => Complex.exp (l (g b x) * I)) (P b).μ :=
    .of_bound (((Complex.continuous_ofReal.comp (hl.comp (hr b).continuous)).mul
      continuous_const).cexp.aestronglyMeasurable)
      1 (.of_forall fun x => by simp)
  apply Complex.ext
  · refine (integral_re (hi true)).symm.trans (Eq.trans ?_ (integral_re (hi false)))
    simpa using aux _ Real.lipschitzWith_cos Real.abs_cos_le_one
  · refine (integral_im (hi true)).symm.trans (Eq.trans ?_ (integral_im (hi false)))
    simpa using aux _ Real.lipschitzWith_sin Real.abs_sin_le_one

variable [Nonempty ι]

private lemma mixed (h : ShiftLaw s β C) (v w : ι → ℝ) :
    Disc P g (fun x => (x false).quad v * (x true).quad w) (β * (v ⬝ᵥ w)^2) := by
  let l := (q false v).toContinuousLinearMap
  let m := (q true w).toContinuousLinearMap
  change Disc P g (fun x => l x * m x) _
  refine disc_of_tendsto hr (l.continuous.mul m.continuous) ?_ (h.mixed v w)
  have hb (x) : |l x * m x| ≤ ‖l‖ * ‖m‖ * (1 + ‖x‖)^2 := by
    rw [abs_mul]
    refine (mul_le_mul (l.le_opNorm x) (m.le_opNorm x) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, sq]
    gcongr <;> exact le_add_of_nonneg_left zero_le_one
  exact fun b => (shifts_allPow h b).ui (fun x => hb _)

/-- A realized limit of shift laws satisfies the exact shift law. -/
theorem exactLaw (hc : 0 < C) (h : ShiftLaw s β C) : ExactLaw P g β C := by
  have hc' b := (hr b).continuous
  have hp b := (hr b).allPow (shifts_allPow h b)
  have hm b (k : ℕ) (hk : 2 ≤ k) :
      ∫ w, ‖g b w‖ ^ k ∂(P b).μ ≤ allowance ι C k := by
    have hr' := (hr b).comp (fun x => ‖x‖ ^ k) (by fun_prop)
    exact le_of_tendsto (hr'.transfer ((shifts_allPow h b).norm_pow k)) (shifts_moment h b k hk)
  have he b : ExpMoment (P b).μ (g b) := by
    refine ExpMoment.of_moments ?_ ?_ ((hp b).norm_pow)
      ((eventually_ge_atTop 2).mono fun _ hk => hm b _ hk)
    · positivity
    · positivity
  exact ⟨hc', hp, hm, integral_eq_ortho hc' he (cf_eq hr h), mixed hr h⟩

end OAI.NumberTheory.BSD.C05.Select

/-!
# Restricting the shift law to fewer pairs of axes
-/

namespace OAI.NumberTheory.BSD.C05.Select
universe u
variable {ι κ : Type}

/-- Both shifts restricted to the same subindices. -/
def proj (e : κ ↪ ι) (x : Sh ι) : Sh κ := fun b => (x b).res e

@[fun_prop] lemma continuous_proj (e : κ ↪ ι) : Continuous (proj e) :=
  continuous_pi fun b => (Herm.continuous_res e).comp (continuous_apply b)

@[implicit_reducible]
def projected (e : κ ↪ ι) (s : ℕ → ShiftStage.{u} ι) (n : ℕ) : ShiftStage.{u} κ where
  P := (s n).P
  g b w := proj e ((s n).g b w)

variable [Fintype ι] [Fintype κ] (e : κ ↪ ι)

private lemma quad_proj (x : Sh ι) (b : Bool) (v : κ → ℝ) :
    (proj e x b).quad v = (x b).quad (vecPad e v) := by
  rw [Herm.quad_eq, Herm.quad_eq, star_trivial, star_trivial, vecPad_dotProduct]
  refine congrArg (dotProduct v) (funext fun i => ?_)
  exact (dotProduct_vecPad e v ((x b).mat (e i))).symm

variable {s : ℕ → ShiftStage ι}
variable {P : Bool → OpenProb} {g : ∀ b, (P b).Ω → Sh ι} {β C : ℝ}

omit [Fintype ι] [Fintype κ] in
private lemma diff_projected (n : ℕ) (f : Sh κ → ℝ) :
    (projected e s n).diff f = (s n).diff (fun x => f (proj e x)) := rfl

lemma projected_law (h : ShiftLaw s β C) : ShiftLaw (projected e s) β C where
  moment b c i j := h.moment b c (e i) (e j)
  ortho m n v w ho φ hl hb := by
    simp only [diff_projected, quad_proj]
    exact h.ortho m n (fun i => vecPad e (v i)) (fun j => vecPad e (w j))
      (fun i j => (dotProduct_vecPad_vecPad ..).trans (ho i j)) φ hl hb
  mixed v w := by
    simp only [diff_projected, quad_proj]
    simpa only [dotProduct_vecPad_vecPad] using h.mixed (vecPad e v) (vecPad e w)

lemma exactLaw_proj [Nonempty κ] {L : ∀ b, Loeb (samples s b) (P b)}
    (hr : ∀ b, (L b).Realizes (shifts s b) (g b)) (hc : 0 < C) (h : ShiftLaw s β C) :
    ExactLaw P (fun b w => proj e (g b w)) β C :=
  exactLaw (L := L) (fun b => (hr b).comp _ (continuous_proj e)) hc (projected_law e h)

end OAI.NumberTheory.BSD.C05.Select

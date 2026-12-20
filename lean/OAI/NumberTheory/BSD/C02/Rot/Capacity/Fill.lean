module
public import OAI.NumberTheory.BSD.C02.Rot.Capacity.Interface
import OAI.NumberTheory.BSD.C02.Rot.Capacity.Dual
import OAI.NumberTheory.BSD.C02.Rot.Capacity.Margin
import Mathlib.Analysis.Calculus.Rademacher
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Capacity
open ExtendedRiemannHypothesis Transcendence.Tensor WireGeometry Filter Topology

variable {n : ℕ} {S : Type} {W : Finset S → ℝ}
variable {r : Rate W} {f : Space n → S}

def atCorner (f : Space n → S) (i : Bits n) (y : Space n) : S :=
  f (corner i + y)

def Regular (r : Rate W) (f : Space n → S) (z : Bits n → S) : Prop :=
  ∀ i, DifferentiableAt ℝ (fun y => r.d (atCorner f i y) (z i)) 0

section shots
variable {z : Bits n → S}
variable (flat : ∀ x y, r.d (f x) (f y) = dist x y)
variable (g : ∀ i, Shots r (atCorner f i) (z i))

include flat

lemma step {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ t in sliver, cloud r (f ∘ corner) - cloud r z ≤
      ∑ i, margin r ((g i).scan t 0) ((g i).scan t ∘ fan i R) / t := by
  filter_upwards [ev_unit hR, Ioc_mem_nhdsGT zero_lt_one] with t htR ht
  have start (i) : (g i).scan t 0 = (f ∘ corner) i := by
    simp [Shots.scan,Shots.start,atCorner]
  simp_rw [start]
  refine loss r _ _ _ (fun i j => atCorner f i (t • (R • (corner j - corner i))))
    ht.1 ht.2 htR ?_ ?_
  · exact fun i j => ⟨i,j,between_of htR _ _ _ (flat ..) (flat ..) (flat ..)
      (by rw [mul_smul])⟩
  · intro i j
    simpa [Shots.scan,fan] using (g i).between (t • (R • (corner j - corner i))) ⟨ht.1.le,ht.2⟩

include g

lemma strong (hn : 0 < n) (reg : Regular r f z) :
    μ * Real.sqrt n - cloud r z ≤ rate n * ∑ i, r.d (f (corner i)) (z i) := by
  rw [← gw_corner hn, ← flat_width r f flat]
  have flats (i x y) : r.d (atCorner f i x) (atCorner f i y) = dist x y := by
    simp [atCorner,flat]
  choose v V q norm half zoom using fun i => tangent (g i) (flats i) (reg i)
  let d := cloud r (f ∘ corner) - cloud r z
  have lim (R) (hR : 0 ≤ R) : d ≤ ∑ i, margin (q i) 0 (fan i R) :=
    ge_of_tendsto (tendsto_finsetSum _ fun i _ => (zoom i).limit 0 (fan i R))
      (Ultrafilter.of_le _ (step flat g hR))
  have bound (a) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
      d ≤ ∑ i, ((1-a) * target i (v i) + a * ‖v i‖) := by
    apply ge_of_tendsto (tendsto_finsetSum _ fun i _ =>
      ((major_tendsto i (v i) (1-a) hn).const_mul (1-a)).add_const (a * ‖v i‖))
    exact (eventually_ge_atTop 0).mono fun R hR =>
      (lim R hR).trans (Finset.sum_le_sum fun i _ => (half i).marginal i R ha.1 ha.2)
  have final : d ≤ ∑ i, target i (v i) := by
    have ta : Tendsto (fun a => a) sliver (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ge_of_tendsto (tendsto_finsetSum Finset.univ fun i _ =>
      ((ta.const_sub 1).mul_const (target i (v i))).add (ta.mul_const ‖v i‖))
      (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) bound)
  rw [Finset.mul_sum]
  refine final.trans (Finset.sum_le_sum fun i _ => ?_)
  simpa [norm i,atCorner] using target_le i (v i)

end shots

section
variable (flat : ∀ x y, r.d (f x) (f y) = dist x y) (z : Bits n → S)

include flat

lemma smooth_case (hn : 0 < n) (reg : Regular r f z) :
    μ * Real.sqrt n - cloud r z ≤ rate n * ∑ i, r.d (f (corner i)) (z i) := by
  obtain ⟨_,_,q,j,e,h⟩ := shoots r (atCorner f) z
  have reg' : Regular q (j ∘ f) (j ∘ z) := by
    simpa only [Regular, atCorner, Function.comp_apply, e.d] using reg
  have flat' (x y) : q.d ((j ∘ f) x) ((j ∘ f) y) = dist x y := by
    simp [e.d,flat]
  simpa only [cloud_extends r e, Function.comp_apply, e.d] using
    strong (z := j ∘ z) flat' (fun i => (h i).some) hn reg'

open MeasureTheory


/-- Cube loss estimate for arbitrary sites. -/
lemma cube (hn : 0 < n) :
    μ * Real.sqrt n - cloud r z ≤ rate n * ∑ i, r.d (f (corner i)) (z i) := by
  let D (i : Bits n) (a : Space n) := r.d (f (corner i + a)) (z i)
  have lip (i) : LipschitzWith 1 (D i) :=
    lipschitz (f := fun x => f (corner i + x)) (by simp [flat]) _
  let lhs := μ * Real.sqrt n - cloud r z
  let good := {a | lhs ≤ rate n * ∑ i, D i a}
  have closed : IsClosed good := isClosed_le continuous_const
    (continuous_const.mul (continuous_finsetSum _ fun i _ => (lip i).continuous))
  have ae : ∀ᵐ a ∂(volume : Measure (Space n)), ∀ i, DifferentiableAt ℝ (D i) a :=
    ae_all_iff.mpr fun i => (lip i).ae_differentiableAt
  suffices (0 : Space n) ∈ good by simpa [good, D, lhs] using this
  refine closure_minimal ?_ closed (Measure.dense_of_ae ae 0)
  intro a ha
  exact smooth_case (r := r) (f := fun x => f (x+a)) (by simp [flat]) z hn fun i => by
    have h : DifferentiableAt ℝ (D i) ((0 : Space n) + a) := (zero_add a).symm ▸ ha i
    simpa [atCorner,D,Function.comp_def,add_assoc] using
      h.comp (f := fun x => x+a) 0 (by fun_prop)

end

def N (n : ℕ) := Fintype.card (Bits n)

lemma volume (n) : (N n : ℝ) * rate n = μ * Real.sqrt (n+1) := by
  simp [N, Bits, rate]
  field_simp

lemma parameters {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∃ b : ℕ, 0 < b ∧ 1 ≤ ε * b ∧ N n * rate n ≤ b ∧
      (1-ε) * b < μ * Real.sqrt n := by
  have t : Tendsto (fun n : ℕ => ε * (μ * Real.sqrt n)) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      μ_pos).const_mul_atTop he
  filter_upwards [t.eventually (eventually_gt_atTop (μ+1))] with n hn
  let x := μ * Real.sqrt (n+1)
  have hp : 0 < x := mul_pos μ_pos (by positivity)
  have l : μ * Real.sqrt n ≤ x :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)) μ_pos.le
  have u : x ≤ μ * Real.sqrt n + μ := by
    rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ μ_pos.le
    cash
  have a := Nat.le_ceil x
  have b := Nat.ceil_lt_add_one hp.le
  rw [volume]
  refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr hp, ?_, a, ?_⟩ <;> cash [μ_pos]

lemma expensive (flat : ∀ x y, r.d (f x) (f y) = dist x y)
    (hn : 0 < n) {a b : ℕ} (hb : 0 < b) (enough : a * rate n ≤ b) {M : ℝ}
    (cheap : Low r (f 0) (f ∘ corner) a b M) :
    a * (μ * Real.sqrt n) ≤ M := by
  obtain ⟨_,q,e,cost⟩ := dual hb cheap
  let z := Sum.inr (α:=S) (β:=Bits n)
  let d := ∑ i, q.d (.inl (f (corner i))) (z i)
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => q.d_nonneg ..
  have h : μ * Real.sqrt n - cloud q z ≤ rate n * d :=
    cube (f := Sum.inl ∘ f) (by simp [e,flat]) z hn
  change a * cloud q z + b * d ≤ M at cost
  cash only [hd,h,enough,cost]

lemma rat_case (flat : ∀ x y, r.d (f x) (f y) = dist x y)
    (hn : 0 < n) {ε : ℝ} {b : ℕ} (hb : 0 < b) (pay : 1 ≤ ε * b)
    (cover : N n * rate n ≤ b) (gap : (1-ε) * b < μ * Real.sqrt n) :
    Pointwise r (f 0) (f ∘ corner) ε := by
  intro L
  let l := L+1
  have pl : (0:ℝ) < l := by positivity

  have pn : (0:ℝ) < N n := by unfold N; positivity
  have huge : ¬ Low r (f 0) (f ∘ corner) (N n*l) (b*l) ((1-ε) * N n * (b*l)) := by
    intro bad
    have cost := expensive flat hn (by positivity) (by cash only [cover,pl]) bad
    exact not_lt_of_ge cost (by
      cash only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right gap pn) pl])
  unfold Low at huge
  push Not at huge
  obtain ⟨k,hk,v,hv⟩ := huge
  refine ⟨N n*l*k,b*l*k,?_,?_,v,?_⟩
  · cash only [mul_le_mul_of_nonneg_right pay
      (by positivity : (0:ℝ) ≤ N n * l * k)] unfold [N]
  · exact (Nat.le_succ L).trans ((Nat.le_mul_of_pos_left _ hb).trans
      (Nat.le_mul_of_pos_right _ hk))
  · refine le_trans (WithBot.coe_le_coe.mpr ?_) hv.le
    cash only unfold [N]

public theorem saturates : Saturates where
  saturation {ε} he := by
    filter_upwards [parameters he, eventually_gt_atTop 0] with n h hn
    refine ⟨corner, norm_corner hn, ?_⟩
    obtain ⟨b,hb,pay,cover,gap⟩ := h
    intro F S _ _ W p f flat L
    let i := Rat.castHom F
    let r : Rate W := p.restrict i (by intro x; simp [trivAV_apply])
    obtain ⟨a,d,ha,hd,v,hv⟩ := rat_case (r:=r) flat hn hb pay cover gap L
    let u := fun j c s => i (v j c s)
    have e : table u = i ∘ table v := funext fun _ => (map_prod i _ _).symm
    exact ⟨a,d,ha,hd,u,by rw [e]; exact hv⟩

end OAI.NumberTheory.BSD.C02.Rot.Capacity

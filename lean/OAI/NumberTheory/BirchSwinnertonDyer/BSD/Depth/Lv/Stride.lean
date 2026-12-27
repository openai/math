module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Union
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Chain

/-!
# Positive delay in scheduled units

Propagation estimates with delay ≥ α n and budget ≤ θ in depth
units given by a schedule. Here n (number of steps) is polynomial
in the size parameter; α and θ are positive constants; for an
exponential schedule, θ < 1. The chain estimate handles these
polynomial-length products with full gain in delay, no budget growth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

namespace BSD.Depth.Lv

/-! ## Normalized labels -/

/-- Depth units at speed `s`: instead of depth y, read U y with
U this value. So the log radius (nonnegative depths) is (U y)^ρ. -/
def Power.units (ρ : Power) (s : Speed) : Speed :=
  ⟨Real.exp (Real.log s / ρ.val),Real.exp_pos _⟩

lemma linear_units (s : Speed) : linear.units s = s :=
  Subtype.ext (by simp [Power.units, Real.exp_log s.pos])

variable {ρ : Power}

private lemma fits_iff {s t : Speed} {l : Label} :
    Fits ρ s t l ↔
    Real.log (ρ.units s) - Real.log (ρ.units t) < l.a ∧
    (ρ.val = 1 → ρ.units s * l.K < 1) := by
  refine and_congr ?_ (forall_congr' fun e => ?_)
  · rw [← Real.log_lt_log_iff (mul_pos s.pos (Real.exp_pos _)) t.pos,
      Real.log_mul s.pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    simp only [Power.units, Real.log_exp, ← sub_div, div_lt_iff₀ ρ.pos]
    constructor <;> intro h <;> linarith only [h]
  · obtain rfl : ρ = linear := Power.ext e
    rw [linear_units]

structure Pace (ρ : Power) where
  α : ℝ
  θ : ℝ
  pos : 0 < α
  lower : 0 < θ
  upper : ρ.val = 1 → θ < 1

namespace Pace

variable (p : Pace ρ)

def label (s t : Speed) (n : ℕ) : Label :=
  .single (n*p.α + (Real.log (ρ.units s) - Real.log (ρ.units t)))
    (p.θ / ρ.units s) (div_pos p.lower (ρ.units s).pos)

lemma fits (s t : Speed) : Fits ρ s t (p.label s t 1) := by
  rw [fits_iff, label]
  simp [p.pos, ← mul_div_assoc, (ρ.units s).pos.ne']
  exact p.upper

lemma regular {I : Type} {u : I → ℝ} {n : I → ℕ}
    (h : Poly u (fun i => n i)) (s t : Speed) :
    Regular u (fun i => p.label s t (n i)) :=
  let h₁ := (h.mul (Poly.const _ p.α)).add (.const _ (Real.log (ρ.units s) - Real.log (ρ.units t)))
  ⟨h₁,h₁,.const u (Real.log (p.θ / (ρ.units s)))⟩

private lemma basis (s t : Speed) (m : ℕ) :
    (ρ.units s) * Real.exp (-(p.label s t m).a) = Real.exp (-(m*p.α)) * (ρ.units t) := by
  unfold label
  rw [Label.single_a, neg_add, Real.exp_add, neg_sub, Real.exp_sub, Real.exp_log (ρ.units s).pos,
    Real.exp_log (ρ.units t).pos]
  field_simp [(ρ.units s).pos.ne']

lemma phi (s t : Speed) (m : ℕ) (x y : ℝ) :
    (p.label s t m).phi x y =
      -(max (ρ.units s*x - Real.exp (-(m*p.α)) * (ρ.units t*y)) 0 / p.θ) := by
  rw [← mul_assoc, ← p.basis s, mul_assoc, ← mul_sub]
  unfold label
  rw [Label.single_a, Label.phi_single, div_div_eq_mul_div, mul_comm _ ((ρ.units s):ℝ),
    mul_max_of_nonneg _ _ (ρ.units s).pos.le, mul_zero]

lemma label_mul (s t v : Speed) (m n : ℕ) :
    p.label s t m * p.label t v n = p.label s v (m+n) := by
  have h : (ρ.units s) * Real.exp (-(p.label s t m).a) ≤ ((ρ.units t):ℝ) := by
    rw [basis]
    exact mul_le_of_le_one_left (ρ.units t).pos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (by positivity) p.pos.le)))
  refine Label.ext ?_ ?_ ?_
  · simp [label]; ring
  · simp [label]; ring
  · rw [Label.mul_K]
    refine max_eq_left ?_
    change _ * (p.θ / (ρ.units t)) ≤ p.θ / (ρ.units s)
    rw [← mul_div_assoc, div_le_div_iff₀ (ρ.units t).pos (ρ.units s).pos]
    linarith only [mul_le_mul_of_nonneg_left h p.lower.le]

lemma repeat_one (s : Speed) (m : ℕ) :
    Label.ChainBound (fun _ : Fin m => p.label s s 1) (p.label s s m) where
  lo := by simp [label]
  hi := by simp [label]
  budget _ := mul_le_of_le_one_left (p.label s s 1).pos.le (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => by simpa [label] using p.pos.le)))

lemma both (q : Pace ρ) :
    ∃ e : Pace ρ, (e.α ≤ p.α ∧ p.θ ≤ e.θ) ∧ (e.α ≤ q.α ∧ q.θ ≤ e.θ) :=
  ⟨⟨min p.α q.α,max p.θ q.θ,lt_min p.pos q.pos,p.lower.trans_le (le_max_left ..),
    fun h => max_lt (p.upper h) (q.upper h)⟩,
    ⟨min_le_left ..,le_max_left ..⟩,min_le_right ..,le_max_right ..⟩

end Pace

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {r : ℝ} {X Y Z : LCat C r} {I : Type}

/-- Uniform propagator estimate: in normalized units, label of
delay α n and budget θ; weight w apart from propagation. -/
structure Stride (ρ : Power) (u : I → ℝ) (s t : Speed) (n : I → ℕ) (w : I → ℝ)
    (f : I → (X ⟶ Y)) : Prop where
  source : X.toShape.Nonneg
  target : Y.toShape.Nonneg
  poly : Poly u (fun i => n i)
  paced : ∃ p : Pace ρ, LWt r u (fun i => p.label s t (n i)) w (fun i => (f i).mat)

variable {u w w' : I → ℝ} {s t v : Speed} {m n : I → ℕ} {f g : I → (X ⟶ Y)}

lemma Slack.stride {a : X ⟶ Y} (h : Slack a ρ s t) (u : I → ℝ) :
    Stride ρ u s t (fun _ => 1) (fun _ => 0) (fun _ => a) := by
  obtain ⟨l,h',hf⟩ := h.bound
  obtain ⟨hd,hk⟩ := fits_iff.mp hf
  let p : Pace ρ :=
    ⟨l.a - (Real.log (ρ.units s) - Real.log (ρ.units t)), ρ.units s*l.K,
      sub_pos.mpr hd,mul_pos (ρ.units s).pos l.pos,hk⟩
  refine ⟨h.source,h.target,.const ..,p,(h'.const u).weaken_nonneg
    (fun _ => h.target) (.const ..) (fun _ => ?_) (fun _ => ?_)⟩
  · simp [p, Pace.label]
  · simp [p, Pace.label, (ρ.units s).pos.ne']

namespace Stride

lemma congr (h : Stride ρ u s t n w f) (e : ∀ i, f i = g i) :
    Stride ρ u s t n w g := funext e ▸ h

private lemma slow {p q : Pace ρ}
    (hy : Y.toShape.Nonneg)
    (h : LWt r u (fun i => p.label s t (m i)) w (fun i => (f i).mat))
    (hn : Poly u (fun i => n i)) (he : ∀ i, n i ≤ m i) (hp : q.α ≤ p.α ∧ p.θ ≤ q.θ) :
    LWt r u (fun i => q.label s t (n i)) w (fun i => (f i).mat) := by
  refine h.weaken_nonneg (fun _ => hy) (q.regular hn s t) (fun i => ?_) (fun i => ?_)
  · exact add_le_add (mul_le_mul (by exact_mod_cast he i) hp.1 q.pos.le (by positivity)) le_rfl
  · exact div_le_div_of_nonneg_right hp.2 (ρ.units s).pos.le

lemma shorten (h : Stride ρ u s t m w f) (he : ∀ i, n i ≤ m i) :
    Stride ρ u s t n w f :=
  let hn : Poly u (fun i => n i) := h.poly.of_le' fun i => by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast he i
  let ⟨p,hp⟩ := h.paced
  ⟨h.source,h.target,hn,p,slow h.target hp hn he ⟨le_rfl,le_rfl⟩⟩

lemma neg (h : Stride ρ u s t n w f) : Stride ρ u s t n w (fun i => - f i) :=
  let ⟨p,hp⟩ := h.paced
  ⟨h.source,h.target,h.poly,p,hp.neg⟩

lemma add (h : Stride ρ u s t n w f) (k : Stride ρ u s t n w g) :
    Stride ρ u s t n w (fun i => f i + g i) :=
  let ⟨p,hp⟩ := h.paced
  let ⟨q,hq⟩ := k.paced
  let ⟨e,he,he'⟩ := p.both q
  ⟨h.source,h.target,h.poly,e,(slow h.target hp h.poly (fun _ => le_rfl) he).add
    (slow k.target hq k.poly (fun _ => le_rfl) he')⟩

lemma mask (h : Stride ρ u s t n w f)
    (he : ∀ i y x, (g i).mat y x = (f i).mat y x ∨ (g i).mat y x = 0) :
    Stride ρ u s t n w g :=
  let ⟨p,hp⟩ := h.paced
  ⟨h.source,h.target,h.poly,p,hp.mask he⟩

lemma comp {g : I → (Y ⟶ Z)}
    (h : Stride ρ u s t m w f) (k : Stride ρ u t v n w' g) :
    Stride ρ u s v (fun i => m i + n i) (fun i => w i + w' i) (fun i => f i ≫ g i) := by
  obtain ⟨p,hp⟩ := h.paced
  obtain ⟨q,hq⟩ := k.paced
  obtain ⟨e,he,he'⟩ := p.both q
  refine ⟨h.source,k.target,?_,e,?_⟩
  · simp only [Nat.cast_add]
    exact h.poly.add k.poly
  · simpa only [Pace.label_mul] using!
      (slow h.target hp h.poly (fun _ => le_rfl) he).comp
        (slow k.target hq k.poly (fun _ => le_rfl) he')

lemma comp_zero {g : I → (Y ⟶ Z)}
    (h : Stride ρ u s t m (fun _ => 0) f) (k : Stride ρ u t v n w g) :
    Stride ρ u s v (fun i => m i + n i) w (fun i => f i ≫ g i) := by
  simpa only [zero_add] using h.comp k

lemma sum {J : I → Type} [∀ i, Fintype (J i)] {a : ∀ i, J i → (X ⟶ Y)}
    (hn : Poly u (fun i => n i))
    (hc : Moderate u (fun i => Nat.card (J i)))
    (h : Stride ρ (fun p : Σ i, J i => u p.1) s t (fun p => n p.1) (fun p => w p.1)
      (fun p => a p.1 p.2)) :
    Stride ρ u s t n w (fun i => ∑ j, a i j) := by
  obtain ⟨p,hp⟩ := h.paced
  refine ⟨h.source,h.target,hn,p,?_⟩
  simp only [MatSystem.mat_sum]
  exact DWt.sum (.const ..) (.const ..) (p.regular hn s t) hc hp

/-- Path estimate for precision-dependent powers, via path
expansion and excursion grading in the chain rule. -/
lemma pow {a : I → End X}
    (h : Stride ρ u s s (fun _ => 1) (fun _ => 0) a)
    (hn : Poly u (fun i => n i)) :
    Stride ρ u s s n (fun _ => 0) (fun i => (a i ^ n i : End X)) := by
  obtain ⟨p,hp⟩ := h.paced
  refine ⟨h.source,h.target,hn,p,?_⟩
  simp only [← chain_pow, MatSystem.mat_chain]
  simpa only [mul_zero] using!
    hp.repeat_bound hn (p.regular hn s s) (fun i => p.repeat_one s (n i))

end Stride

namespace Pulse

def steps (N : ℕ) : ℕ := ⌈Real.log (2+N) ^ 2⌉₊

/-- Threshold on normalized output depth. -/
def threshold (β : Slow) (N : ℕ) : ℝ := (1+(N:ℝ)) ^ (2 / β.val.val)

abbrev cost (N : ℕ) := ell N

private lemma log_pos (N : ℕ) : 0 < Real.log (2+N) :=
  Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])

lemma steps_pos (N : ℕ) : 0 < steps N :=
  Nat.ceil_pos.mpr (pow_pos (log_pos N) 2)

lemma poly_steps : Poly cost (fun N => steps N) := by
  have h : Poly cost (fun N => Real.log (2+N)) := by
    refine ((Poly.const cost (ell 1)).add (.refl _)).of_le' fun N => ?_
    rw [abs_of_pos (log_pos N)]
    exact (show Real.log (2+N) = ell (1+N) by
      rw [ell, abs_of_nonneg (by positivity), ← add_assoc]; norm_num).le.trans (ell_add _ _)
  refine ((h.pow 2).add (.const _ 1)).of_le' fun N => ?_
  rw [abs_of_nonneg (by positivity)]
  exact (Nat.ceil_lt_add_one (sq_nonneg _)).le

/-! ## Two numerical properties of the cutoff -/

private lemma sq_upper {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ D, ∀ x : ℝ, b*x ≤ D + a*x^2 := by
  refine ⟨b^2/(4*a), fun x => ?_⟩
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (b-2*a*x)]

lemma boosted {a : ℝ} (ha : 0 < a) (β : Slow) :
    ∃ D, ∀ N, Real.exp (-(steps N * a)) * threshold β N ≤ D := by
  obtain ⟨D,h⟩ := sq_upper ha (2 / β.val.val)
  have := β.val.pos
  refine ⟨Real.exp D, fun N => ?_⟩
  rw [threshold, Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right
    (show _ ≤ (steps N : ℝ) from Nat.le_ceil _) ha.le,
    h (Real.log (2+N)), mul_le_mul_of_nonneg_right
      (show Real.log (1+N) ≤ Real.log (2+N) by gcongr; norm_num)
      (show 0 ≤ 2 / β.val.val by positivity)]

variable {β : Slow}

lemma beyond (h : β.val.val ≤ ρ.val) (s : Speed) {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, ∀ N y, 0 ≤ y → threshold β N ≤ s * y →
      (N:ℝ) ≤ D + c * y^ρ.val := by
  have bp := β.val.pos
  have sp := s.pos
  obtain ⟨D,hD⟩ := sq_upper (a := c/(s:ℝ)^ρ.val) (by positivity) 1
  refine ⟨D,fun N y hy hy' => ?_⟩
  apply le_trans ((one_mul (N:ℝ)).symm.le.trans (hD N))
  rw [add_le_add_iff_left, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    mul_assoc, mul_comm (y^_), ← Real.mul_rpow sp.le hy]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.rpow_le_rpow ?_ hy' ρ.pos.le)) hc.le
  · rw [threshold, ← Real.rpow_mul (by positivity)]
    calc
      _ ≤ (1+(N:ℝ))^2 := by gcongr; linarith
      _ = (1+(N:ℝ))^(2 / β.val.val * β.val.val) := by rw [div_mul_cancel₀ _ bp.ne']; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by simp) (by gcongr)
  · unfold threshold; positivity

end Pulse

open Pulse

/-- At terminal depth under cutoff, the propagation weight for a
long path suffices even to change from exponential to slower growth.
Here `t` specifies the units of terminal depth. -/
lemma Pace.held (p : Pace linear) (β : Slow) (s t v : Speed) :
    ∃ D : ℝ, ∀ N x y, 0 ≤ x → 0 ≤ y → t * y ≤ threshold β N →
      geo linear s x + (p.label s t (steps N)).phi x y - geo β v y ≤
        D - v * (|x|^β.val.val + |y|^β.val.val) := by
  obtain ⟨B,hB⟩ := boosted p.pos β
  have hp : 0 < s / p.θ - (s:ℝ) := by
    rw [sub_pos, lt_div_iff₀ p.lower]
    exact mul_lt_of_lt_one_right s.pos (p.upper rfl)
  obtain ⟨D,hD⟩ := absorb (σ := linear) (ρ := β.val) β.property v.pos hp
  simp only [linear_val, Real.rpow_one] at hD
  refine ⟨D + B/p.θ, fun N x y hx hy he => ?_⟩
  rw [geo_linear _ hx, Pace.phi, linear_units, linear_units, geo_pos _ _ hy, abs_of_nonneg hx,
    abs_of_nonneg hy]
  have h : (s*x-B) / p.θ ≤
      max (s*x - Real.exp (-(steps N*p.α)) * (t*y)) 0 / p.θ :=
    div_le_div_of_nonneg_right ((sub_le_sub le_rfl
      ((mul_le_mul_of_nonneg_left he (by positivity)).trans (hB N))).trans
        (le_max_left ..)) p.lower.le
  simp only [div_eq_mul_inv] at hD h ⊢
  linarith only [h,hD x hx]

private lemma Pace.cross (p : Pace ρ) (β : Slow) (s t v : Speed) :
    ∃ (q : Pace ρ) (D : ℝ), ∀ N n x y, 0 < n → 0 ≤ x →
      threshold β N ≤ v * x → ρ.units t * y ≤ ρ.units s * x →
      (p.label s t n).phi x y ≤ (q.label s t n).phi x y - N + D := by
  obtain ⟨θ,hi,lo⟩ : ∃ θ, p.θ < θ ∧ (ρ.val = 1 → θ < 1) := by
    by_cases h : ρ.val = 1
    · exact (exists_between (p.upper h)).imp fun _ e => ⟨e.1,fun _ => e.2⟩
    · exact ⟨_,lt_add_one p.θ,fun e => (h e).elim⟩
  let q : Pace ρ := {p with θ := θ, lower := p.lower.trans hi, upper := lo}
  have hc : 0 < p.θ⁻¹ - q.θ⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ q.lower p.lower).mpr hi)
  obtain ⟨D,hD⟩ := beyond (β := β) (ρ := linear) β.property.le v (mul_pos hc
    (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos p.pos))) (ρ.units s).pos))
  simp only [linear_val, Real.rpow_one] at hD
  refine ⟨q,D,fun N n x y hn hx hx' hy => ?_⟩
  have e : Real.exp (-(n*p.α)) * ((ρ.units t)*y) ≤ Real.exp (-p.α) * ((ρ.units s)*x) :=
    (mul_le_mul_of_nonneg_left hy (by positivity)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
        (le_mul_of_one_le_left p.pos.le (by exact_mod_cast hn))))
          (mul_nonneg (ρ.units s).pos.le hx))
  have h : (1-Real.exp (-p.α)) * ((ρ.units s)*x) ≤
      max ((ρ.units s)*x-Real.exp (-(n*p.α))*((ρ.units t)*y)) 0 :=
    (le_max_left ..).trans' (by linarith only [e])
  rw [Pace.phi, Pace.phi, show q.α = p.α from rfl, div_eq_mul_inv, div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left h hc.le,hD N x hx hx']

/-- A cutoff crossing earns weight −N. Applies even to a
masked product (of positive length) about to be further composed. -/
lemma Stride.cross (h : Stride ρ u s t n w f) (hn : ∀ i, 0 < n i)
    (β : Slow) (N : I → ℕ) (v : Speed)
    (he : ∀ i y x, (f i).mat y x ≠ 0 →
      threshold β (N i) ≤ (v:ℝ)*X.d x ∧
      (ρ.units t:ℝ)*Y.d y ≤ (ρ.units s:ℝ)*X.d x) :
    Stride ρ u s t n (fun i => w i - N i) f := by
  obtain ⟨p,hp⟩ := h.paced
  obtain ⟨q,D,hD⟩ := p.cross β s t v
  refine ⟨h.source,h.target,h.poly,q,hp.source,hp.target,q.regular h.poly s t,?_⟩
  apply WSys.Good.glue (fun e => (f e.i).mat e.y e.x = 0)
  · exact WSys.Good.zero.congr fun e => e.property.symm
  · refine (hp.entries.reindex Subtype.val).of_le_add (.const _ D) fun e => ?_
    obtain ⟨hx,hy⟩ := he _ _ _ e.property
    linarith only [hD _ _ _ _ (hn e.val.i) (by exact_mod_cast h.source _) hx hy]

end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius.Funded

/-!
# Ribbons

`Ribbon e a F`: family of meromorphic germs indexed by j with
coefficient costs at index n (signed) bounded by
```
  b + a (n/e + 2j)
```
for some intercept bill b. Here e is ramification, and costs and
bills are log units simultaneous in all places.

The key lemma `ribbon_jet` produces this after analytic
substitution into a Laurent-Puiseux series of jets. The inputs:

* An underlying meromorphic germ `f`, with `Paid` radius near a.
* Meromorphic jets `F j`, given on coefficients by shifted
  Euler weights from `f`.
* A normalized unit series `u` with power bounds `Wind`:
  for every m, the m-th power has archimedean intercept |m|/e,
  zero finite intercept, all at slope (a-spike)/e.
  Our `u` will be an e-th root of a series in z^e.

The ± allowance around a pays for absolute-weight costs at infinity
without needing explicit pole counts. We sum against a geometric
factor at infinity costing only intercept. Signed bounds in
`Ribbon` will simplify estimates for truncation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Radius Laurent Filter Topology Real

abbrev Stripe (e : ℕ+) (a b : Bill) (F : ℕ → ℂ → ℂ) : Prop :=
  ∀ j v g n,
    Tax v g (coeff n (F j)) (b v + a v * ((n:ℝ)/(e:ℕ) + 2*j))

def Ribbon (e : ℕ+) (a : Bill) (F : ℕ → ℂ → ℂ) : Prop :=
  (∀ j, MeromorphicAt (F j) 0) ∧ ∃ b, 0 ≤ b ∧ Stripe e a b F

def Wind (e : ℕ+) (a : Bill) (u : ℂ → ℂ) : Prop :=
  ∀ v g (m : ℤ) (n : ℤ), Tax v g (coeff n (fun z => (u z)^m))
    (spike v * |(m:ℝ)/(e:ℕ)| + (a v - spike v) * ((n:ℝ)/(e:ℕ)))

variable {e : ℕ+} {a b : Bill} {F : ℕ → ℂ → ℂ} {f u : ℂ → ℂ}

lemma Stripe.mono {c : Bill} (h : Stripe e a b F) (hbc : b ≤ c) : Stripe e a c F :=
  fun j v g n => (h j v g n).mono (add_le_add_left (hbc v) _)

lemma Ribbon.congr {G} (h : Ribbon e a F)
    (he : ∀ j, F j =ᶠ[𝓝[≠] 0] G j) : Ribbon e a G := by
  obtain ⟨hm,b,hb,h⟩ := h
  exact ⟨fun j => (hm j).congr (he j), b,hb,
    fun j v g n => by rw [← coeff_congr n (he j)]; exact h j v g n⟩

lemma ribbon_const {c : ℕ → ℂ} (hb : 0 ≤ b)
    (hc : ∀ j v g, Tax v g (c j) (b v + a v * (2*j))) :
    Ribbon e a (fun j _ => c j) := by
  refine ⟨fun _ => .const _ _, b,hb, fun j v g n => ?_⟩
  rw [coeff_const]
  split
  · subst n; simpa using hc j v g
  · exact Tax.zero

lemma Wind.pitch (hu : Wind e a u) (ha : spike ≤ a) (hm : AnalyticAt ℂ u 0) :
    Ribbon e a (fun j z => ((z*u z)^(e:ℕ))^j) := by
  have hm' := hm.meromorphicAt
  refine ⟨by intro; fun_prop,0,le_rfl,fun j v g n => ?_⟩
  simp only [← pow_mul,mul_pow]
  let m := (e:ℕ)*j
  have h := hu v g (m:ℤ) (n-m)
  have he : 0 < ((e:ℕ):ℝ) := by positivity
  rw [show (((m:ℤ):ℝ))/(e:ℕ) = j by unfold m; push_cast; field_simp,
    abs_of_nonneg (by positivity)] at h
  simp only [zpow_natCast] at h
  rw [show (fun z => z^( (e:ℕ)*j ) * u z^((e:ℕ)*j)) = shift m (u^m) by
    ext; rw [shift,zpow_natCast];rfl, coeff_shift']
  by_cases hn : n-(m:ℤ) < 0
  · rw [coeff_negative (hm.pow _) hn]; exact Tax.zero
  push Not at hn
  refine h.mono ?_
  have h1 := ha v
  have h2 : 0 ≤ spike v := spike_nonneg v
  have h3 : 0 ≤ (((n-(m:ℤ)):ℤ):ℝ) := by exact_mod_cast hn
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_add]
  have := h2.trans h1
  rw [add_comm _ (2*(j:ℝ)), mul_add]
  gcongr
  · exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · exact sub_le_self _ h2
  · exact sub_le_self _ (by positivity)

/-- Coefficient budget in base units with an extra allowance for
absolute exponent cost. -/
abbrev Cushion (e : ℕ+) (a b : Bill) (f : ℂ → ℂ) :=
  ∀ v g n, Tax v g (coeff n f)
    (b v + a v * ((n:ℝ)/(e:ℕ)) - 2 * spike v * |(n:ℝ)/(e:ℕ)|)

lemma Radius.Paid.tax (h : Paid (((e:ℕ):ℝ)⁻¹ • a) b f) (v g n) :
    Tax v g (coeff n f) (b v + a v * ((n:ℝ)/(e:ℕ))) := by
  rw [Tax,add_comm,exp_add]
  have l := (h v g).le n
  rw [Finsupp.smul_apply, smul_eq_mul, mul_comm _ (a v), mul_assoc,
    ← div_eq_inv_mul] at l
  exact l

lemma cushion (h : ∀ c ≥ a - (2:ℝ) • spike, ∃ b, 0 ≤ b ∧
    Paid (((e:ℕ):ℝ)⁻¹ • c) b f) :
    ∃ b, 0 ≤ b ∧ Cushion e a b f := by
  have hpos : 0 ≤ (2:ℝ) • spike := smul_nonneg (by norm_num) spike_nonneg
  obtain ⟨b,hb,h₁⟩ := h _ le_rfl
  obtain ⟨c,_,h₂⟩ := h _ ((sub_le_self a hpos).trans (le_add_of_nonneg_right hpos))
  refine ⟨b ⊔ c,hb.trans le_sup_left, fun v g n => ?_⟩
  rcases le_total 0 ((n:ℝ)/(e:ℕ)) with hx|hx
  · refine ((h₁.mono (c := b ⊔ c) le_sup_left).tax v g n).mono ?_
    rw [abs_of_nonneg hx, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; exact le_of_eq (by ring)
  · refine ((h₂.mono (c := b ⊔ c) le_sup_right).tax v g n).mono ?_
    rw [abs_of_nonpos hx, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; exact le_of_eq (by ring)

abbrev EulerRows (e : ℕ+) (f : ℂ → ℂ) (F : ℕ → ℂ → ℂ) :=
  ∀ (j : ℕ) (n : ℤ), coeff (n-(e:ℕ)*j) (F j) =
    Ring.choose ((n:ℂ)/(e:ℕ)) j * coeff n f

lemma EulerRows.tax (hr : EulerRows e f F) (hc : Cushion e a b f)
    (ha : (2:ℝ) • spike + (2:ℝ) • duty e ≤ a) (j v g) (p : ℤ) :
    Tax v g (coeff p (F j))
      (b v + a v * ((p:ℝ)/(e:ℕ) + 2*j) - spike v * |(p:ℝ)/(e:ℕ)|) := by
  let m : ℤ := p+(e:ℕ)*j
  have em : (m:ℝ)/(e:ℕ) = p/(e:ℕ) + (j:ℝ) := by
    have : 0 < ((e:ℕ):ℝ) := by positivity
    unfold m; push_cast; field_simp
  have h := hr j m
  rw [show m-(e:ℕ)*j = p by unfold m; omega] at h
  rw [h]
  refine ((tax_choose v g m e j e.pos).mul (hc v g m)).mono ?_
  have hab : |(p:ℝ)/(e:ℕ)| ≤ |(m:ℝ)/(e:ℕ)| + (j:ℝ) := by
    simpa [em] using abs_sub_le ((p:ℝ)/(e:ℕ)) (-(j:ℝ)) 0
  have h1 := mul_le_mul_of_nonneg_left hab (show 0 ≤ spike v from spike_nonneg v)
  have hav : 2 * spike v + 2 * duty e v ≤ a v := ha v
  rw [em] at h1 ⊢
  linarith only [h1,mul_le_mul_of_nonneg_right hav (show 0 ≤ (j:ℝ) by positivity)]

lemma coeff_single {m} (hf : Starts m f) (hu : AnalyticAt ℂ u 0) (hz : u 0 ≠ 0) (n) :
    coeff n (fun z => f (z*u z)) =
      ∑ p ∈ Finset.Icc m n, coeff (n-p) (fun z => (u z)^p) * coeff p f := by
  simpa using coeff_unit hf (q := 1) Nat.one_pos hu hz n

lemma ribbon_jet (hr : EulerRows e f F) (hm : ∀ j, MeromorphicAt (F j) 0)
    (ha : (2:ℝ) • spike + (2:ℝ) • duty e ≤ a)
    (hc : ∃ b, 0 ≤ b ∧ Cushion e a b f)
    (hu : AnalyticAt ℂ u 0) (hz : u 0 ≠ 0) (hw : Wind e a u) :
    Ribbon e a (fun j z => F j (z*u z)) := by
  obtain ⟨b,hb,hc⟩ := hc
  let d := ((e:ℕ):ℝ)⁻¹
  have hd : 0 < d := by unfold d; positivity
  refine ⟨fun j => by simpa using mero_unit (q := 1) (hm j) Nat.one_pos hu,
    b + leak d • spike, add_nonneg hb (smul_nonneg (leak_nonneg hd) spike_nonneg), ?_⟩
  intro j v g n
  obtain ⟨m,hm⟩ := meromorphicAt_iff.mp (hm j)
  rw [coeff_single hm hu hz, Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    mul_comm _ (spike v), add_right_comm]
  refine Tax.geom (n - ·) sub_right_injective
    (fun _ hp => sub_nonneg.mpr (Finset.mem_Icc.mp hp).2) hd (fun p _ => ?_)
  refine ((hw v g p (n-p)).mul (hr.tax hc ha j v g p)).mono ?_
  unfold d; push_cast; exact le_of_eq (by ring)

lemma map_coeff_single {σ : ℂ →+* ℂ} {f' : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (hf' : MeromorphicAt f' 0)
    (hmap : ∀ n, σ (coeff n f) = coeff n f')
    (hu : AnalyticAt ℂ u 0) (hz : u 0 ≠ 0)
    (hk : ∀ p : ℤ, Keeps σ (fun z => (u z)^p)) (n) :
    σ (coeff n (fun z => f (z*u z))) = coeff n (fun z => f' (z*u z)) := by
  obtain ⟨m,hm⟩ := meromorphicAt_iff.mp hf
  obtain ⟨l,hl⟩ := meromorphicAt_iff.mp hf'
  rw [coeff_single (hm.weaken (min_le_left m l)) hu hz,
    coeff_single (hl.weaken (min_le_right m l)) hu hz,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => by rw [map_mul,hk,hmap])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door

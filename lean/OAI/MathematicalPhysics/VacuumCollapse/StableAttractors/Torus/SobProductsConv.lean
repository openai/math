module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SqEnvelope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Convolution estimates on lattice triangles

Common engine for multiplication and commutator estimates in
`Mul`, `Mult`, `Comm`: the last theorem `bil_mixed`. Also used
in `Skew` (directly at the level of the trilinear majorant).

Writing `x y z` for the brackets of the frequencies
`k, h, k−h`, pair a bilinear convolution against test data on `k`.

1. **Summation**: kernel bounded by
   `trefoil r a b c = min(x,y,z)^(−r) x^a y^b z^c`,
   where `r>d/2`, costs the product of the three Sobolev norms with
   these exponents. Indeed after extracting the mass profiles, this
   leaves just the decay factor `tri`. Use Cauchy–Schwarz on the
   **double** sum: `bessel_tri`.
2. **Power counting**: to dominate a monomial by such a trefoil in a
   given interaction region, check total exponent (saving `r`), and
   sum of exponents on the largest pair (no saving; check each
   possible pair; these two frequencies must be comparable).
   See `trefoil_low`, `trefoil_high`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open scoped Real

variable {d : ℕ} {a b s A B C : ℝ} {u v : D d}

/-- Bessel bound for a convolution majorant. Pair absolutely against unit
ℓ² signals in the output frequency. -/
structure Bessel (m : Z d → Z d → ℝ) (C : ℝ) : Prop where
  ge (k h : Z d) : 0 ≤ m k h
  bound : ∀ ⦃w D⦄, SqEnvelope w D →
    SumBd (fun p : Z d × Z d => m p.1 p.2 * w p.1) (C * D)

namespace Bessel

variable {m n : Z d → Z d → ℝ}

theorem add (hm : Bessel m A) (hn : Bessel n B) :
    Bessel (fun k h => m k h + n k h) (A + B) := by
  refine ⟨fun k h => add_nonneg (hm.ge k h) (hn.ge k h), ?_⟩
  intro w D hw
  simp_rw [add_mul]
  exact (hm.bound hw).add (hn.bound hw)

theorem const_mul (hm : Bessel m A) (hB : 0 ≤ B) :
    Bessel (fun k h => B * m k h) (B * A) := by
  refine ⟨fun k h => mul_nonneg hB (hm.ge k h), ?_⟩
  intro w D hw
  simp_rw [mul_assoc]
  exact (hm.bound hw).scale hB fun p => by
    rw [norm_mul, Real.norm_of_nonneg hB]

theorem mono (hm : Bessel m A) (h : A ≤ B) : Bessel m B :=
  ⟨hm.ge, fun _ _ hw => (hm.bound hw).weaken (mul_le_mul_of_nonneg_right h hw.nonneg)⟩

theorem major (hm : Bessel m A) (hn : ∀ k h, 0 ≤ n k h)
    (h : ∀ k h, n k h ≤ m k h) : Bessel n A := by
  refine ⟨hn, ?_⟩
  intro w D hw
  exact (hm.bound hw).mono fun p => by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hn ..), Real.norm_of_nonneg (hm.ge ..)]
    exact mul_le_mul_of_nonneg_right (h ..) (norm_nonneg _)

variable {f g e : Z d → ℝ}

private theorem injective : Function.Injective (fun p : Z d × Z d => (p.1 - p.2, p.2)) := by
  rintro ⟨k, h⟩ ⟨l, i⟩ e
  rcases Prod.mk.inj e with ⟨e, rfl⟩
  exact congrArg (·, h) (sub_left_inj.mp e)

-- Pair e with a factor on a different frequency; pair remaining factors with each other.
-- Each pair is square summable in (k,h) by an injective change of coordinates.

private theorem decay (he : SqEnvelope e C) (hf : SqEnvelope f A) (hg : SqEnvelope g B)
    (ℓ : Z d → Z d → Z d)
    (hℓ : Function.Injective (fun p : Z d × Z d => (ℓ p.1 p.2, p.2)) ∨
      Function.Injective (fun p : Z d × Z d => (ℓ p.1 p.2, p.1))) :
    Bessel (fun k h => e (ℓ k h) * f h * g (k - h)) (C * A * B) := by
  refine ⟨fun _ _ => mul_nonneg (mul_nonneg (he.ge _) (hf.ge _)) (hg.ge _), ?_⟩
  intro w D hw
  rcases hℓ with h | h
  · have h₁ : Function.Injective (fun p : Z d × Z d => (p.1 - p.2, p.1)) := by
      rintro ⟨k, j⟩ ⟨l, i⟩ e
      rcases Prod.mk.inj e with ⟨e, rfl⟩
      exact congrArg (k, ·) (sub_right_inj.mp e)
    simpa only [mul_assoc] using ((he.prod hf).comp h).sumBd_mul ((hg.prod hw).comp h₁)
  · simpa only [mul_assoc, mul_left_comm, mul_comm] using
      ((he.prod hw).comp h).sumBd_mul ((hg.prod hf).comp injective)

end Bessel

/-- Decay in the smallest of the three frequencies. -/
def tri (r : ℝ) (k h : Z d) : ℝ :=
  (min (wt k) (min (wt h) (wt (k-h)))) ^ (-r)

theorem tri_pos (r : ℝ) (k h : Z d) : 0 < tri r k h := by
  unfold tri
  positivity

/-- The square-summable mass profile at a Sobolev level. -/
def profile (a : ℝ) (u : D d) (k : Z d) : ℝ := wt k ^ a * ‖u k‖

theorem profile_nonneg (a : ℝ) (u : D d) (k : Z d) : 0 ≤ profile a u k :=
  mul_nonneg (Real.rpow_nonneg (wt_nonneg _) _) (norm_nonneg _)

theorem profile_sq (hu : (tor d).Bd a u A) : SqEnvelope (profile a u) A :=
  let hu' := bd_tor_iff.mp hu
  ⟨hu'.nonneg, profile_nonneg a u, hu'.sums⟩

theorem bessel_tri (d : ℕ) (r : ℝ) (hr : d / 2 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃a b : ℝ⦄ ⦃u v A B⦄,
      (tor d).Bd a u A → (tor d).Bd b v B →
      Bessel (fun k h => tri r k h * profile a u h * profile b v (k-h))
        (C * A * B) := by
  obtain ⟨C, hC, hc⟩ := bd_one (s := -r) (d := d) (by price)
  have he : SqEnvelope (fun k : Z d => wt k ^ (-r)) C := by
    have h := profile_sq hc
    unfold profile at h; simpa using h
  refine ⟨C+C+C, add_pos (add_pos hC hC) hC, ?_⟩
  intro a b u v A B hu hv
  have hf := profile_sq hu
  have hg := profile_sq hv
  have h₁ := Bessel.decay he hf hg (fun k _ => k) (.inl Function.injective_id)
  have h₂ := Bessel.decay he hf hg (fun _ h => h) (.inr Prod.swap_injective)
  have h₃ := Bessel.decay he hf hg (· - ·) (.inl Bessel.injective)
  simp only [add_mul]
  apply ((h₁.add h₂).add h₃).major
  · exact fun _ _ => mul_nonneg (mul_nonneg (tri_pos ..).le (hf.ge _)) (hg.ge _)
  intro k h
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hg.ge _)
  apply mul_le_mul_of_nonneg_right _ (hf.ge _)
  unfold tri
  rcases min_choice (wt k) _ with e | e
  · rw [e]
    exact (le_add_of_nonneg_right (he.ge _)).trans (le_add_of_nonneg_right (he.ge _))
  rw [e]
  rcases min_choice (wt h) _ with g | g
  · rw [g]
    exact (le_add_of_nonneg_left (he.ge _)).trans (le_add_of_nonneg_right (he.ge _))
  rw [g]
  exact le_add_of_nonneg_left (add_nonneg (he.ge _) (he.ge _))

namespace Bessel

variable {p : Z d → Z d → ℂ} {m : Z d → Z d → ℝ}
  (hm : Bessel m C) (hp : ∀ k h, wt k ^ s * ‖p k h‖ ≤ m k h)
include hm hp

theorem pair (hv : (tor d).Bd (-s) v B) :
    SumBd (fun i : Z d × Z d => p i.1 i.2 * v i.1) (C * B) := by
  refine (hm.bound (profile_sq hv)).mono ?_
  rintro ⟨k, h⟩
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hm.ge ..) (profile_nonneg ..))]
  calc
    ‖p k h‖ * ‖v k‖ = wt k ^ s * ‖p k h‖ * profile (-s) v k := by
      unfold profile
      rw [mul_mul_mul_comm, ← Real.rpow_add (wt_pos _), add_neg_cancel,
        Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hp k h) (profile_nonneg ..)

theorem summable (k : Z d) : Summable (p k) := by
  classical
  simpa only [Pi.single_eq_same, mul_one] using
    ((hm.pair hp (bd_single (-s) k 1)).row k).summable

theorem bd : (tor d).Bd s (fun k => ∑' h, p k h) C := by
  apply bd_of_pair
  intro v _ hv
  have h := (hm.pair hp hv.tor_reflect).tsum.le
  simpa only [tsum_mul_right, mul_one, Torus.pair] using h

end Bessel

/-! A mixed kernel estimate. Two regions of the interaction plane:

* Low: first input frequency smaller by a factor of two.
* High: first input frequency comparable or larger.

We allow different pairs of input levels in the two regions. This
slightly asymmetric form is convenient e.g. for multiplier commutators.
-/

/-- Bilinear convolution with multiplier `p`. -/
def bil (p : Z d → Z d → ℂ) (u v : D d) : D d :=
  fun k => ∑' h, p k h * u h * v (k-h)

/-- Kernel bounds for the two regions. -/
structure Shape (g f e q : ℝ) (p : Z d → Z d → ℂ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  low (k h : Z d) : wt h ≤ wt (k-h) / 2 →
    ‖p k h‖ ≤ K * wt h ^ g * wt (k-h) ^ f
  high (k h : Z d) : wt (k-h) / 2 ≤ wt h →
    ‖p k h‖ ≤ K * wt h ^ e * (wt k ^ q + wt (k-h) ^ q)

private theorem triple {x y z μ i j k a b c r : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≤ 3*y) (hyx : y ≤ 3*x) (hzy : z ≤ y)
    (hμ : 1 ≤ μ) (hμz : μ ≤ z) (hr : 0 ≤ r)
    (ht : i+j+k+r ≤ a+b+c) (hp : i+j ≤ a+b) :
    x^i * y^j * z^k ≤ (3:ℝ)^|i-a| * (μ^(-r) * x^a * y^b * z^c) := by
  -- First strip the target powers.
  rw [mul_assoc (μ^_), mul_assoc (μ^_), ← mul_assoc, ← div_le_iff₀ (by positivity),
    mul_div_mul_comm, mul_div_mul_comm,
    ← Real.rpow_sub hx, ← Real.rpow_sub hy, ← Real.rpow_sub hz]
  calc
    _ ≤ (3:ℝ)^|i-a| * y^(i-a) * y^(j-b) * z^(k-c) := by
      gcongr
      exact rpow_le_of_comparable hx hy (by norm_num) hxy hyx _
    _ ≤ _ := by
      rw [mul_assoc ((3:ℝ)^_), mul_assoc, ← Real.rpow_add hy]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ z^(i-a+(j-b)) * z^(k-c) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hz hzy (by price only [hp])) (by positivity)
        _ ≤ z^(-r) := by
          rw [← Real.rpow_add hz]
          exact Real.rpow_le_rpow_of_exponent_le (hμ.trans hμz) (by price only [ht])
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) hμz (neg_nonpos.mpr hr)

/-- A three-pronged template weight. `k` is output frequency,
`h` first input frequency; powers `a b c` on output, first input,
second input respectively, decay power `r` in the smallest frequency. -/
def trefoil (r a b c : ℝ) (k h : Z d) :=
  tri r k h * wt k ^ a * wt h ^ b * wt (k-h) ^ c

theorem trefoil_pos (r a b c : ℝ) (k h : Z d) : 0 < trefoil r a b c k h := by
  unfold trefoil tri; positivity

private theorem wt_joint (k h : Z d) : wt k ≤ wt h + wt (k-h) := by
  simpa only [add_sub_cancel] using wt_add h (k-h)

private theorem wt_small (k h : Z d) : 1 ≤ min (wt k) (min (wt h) (wt (k-h))) :=
  le_min (one_le_wt _) (le_min (one_le_wt _) (one_le_wt _))

theorem trefoil_low {k h : Z d} (hl : wt h ≤ wt (k-h) / 2)
    {r i j l a b c : ℝ} (hr : 0 ≤ r)
    (ht : i+j+l+r ≤ a+b+c) (hp : i+l ≤ a+c) :
    wt k ^ i * wt h ^ j * wt (k-h) ^ l ≤ (3:ℝ)^|i-a| * trefoil r a b c k h := by
  rw [trefoil, mul_right_comm, mul_right_comm (_ * wt k ^ a)]
  refine triple (wt_pos _) (wt_pos _) (wt_pos _) ?_ ?_ ?_
    (wt_small ..) (min_le_of_right_le (min_le_left ..)) hr (by price only [ht]) hp
  all_goals price only [wt_pos k, wt_joint k h, hl, wt_sub k h]

theorem trefoil_high {k h : Z d} (hl : wt (k-h) / 2 ≤ wt h)
    {r i j l a b c : ℝ} (hr : 0 ≤ r)
    (ht : i+j+l+r ≤ a+b+c) (hp : j+i ≤ b+a) (hq : j+l ≤ b+c) :
    wt k ^ i * wt h ^ j * wt (k-h) ^ l ≤ (3:ℝ)^|j-b| * trefoil r a b c k h := by
  rw [trefoil, mul_comm (wt k ^ _), mul_right_comm (tri ..)]
  have H : wt h ≤ wt k + wt (k-h) := by
    simpa only [sub_sub_cancel] using wt_sub k (k-h)
  rcases le_total (wt (k-h)) (wt k) with e | e
  · refine triple (wt_pos _) (wt_pos _) (wt_pos _) ?_ ?_ e
      (wt_small ..) (min_le_of_right_le (min_le_right ..)) hr (by price only [ht]) hp
    all_goals price only [H, e, hl, wt_pos k, wt_joint k h]
  · rw [mul_right_comm, mul_right_comm (tri .. * _)]
    refine triple (wt_pos _) (wt_pos _) (wt_pos _) ?_ ?_ e
      (wt_small ..) (min_le_left ..) hr (by price only [ht]) hq
    all_goals price only [H, e, hl, wt_pos k]

variable {g f e q K : ℝ} {p : Z d → Z d → ℂ}

private theorem Shape.node (hp : Shape g f e q p K)
    {s r t a b δ : ℝ} (hδ : 0 ≤ δ)
    (ht : s + f ≤ t)
    (hl : s + f + g + δ ≤ r + t)
    (hh : s + q + e + δ ≤ a + b)
    (ha : s + e ≤ a) (ha' : s + q + e ≤ a)
    (hb : e ≤ a + b) (hb' : q + e ≤ a + b)
    (k h : Z d) :
    wt k ^ s * ‖p k h‖ ≤
      K * (((3:ℝ)^|s| + 2*(3:ℝ)^|e-a|) * (trefoil δ 0 r t k h + trefoil δ 0 a b k h)) := by
  have P := trefoil_pos δ 0 r t k h
  have Q := trefoil_pos δ 0 a b k h
  rcases le_total (wt h) (wt (k-h) / 2) with lo | hi
  · apply (mul_le_mul_of_nonneg_left (hp.low k h lo) (by positivity)).trans
    rw [mul_assoc K, mul_left_comm, ← mul_assoc (wt k ^ s)]
    apply mul_le_mul_of_nonneg_left _ hp.nonneg
    calc
      _ ≤ (3:ℝ)^|s-0| * trefoil δ 0 r t k h :=
        trefoil_low lo hδ (by price only [hl]) (by price only [ht])
      _ ≤ _ := by rw [sub_zero]; gcongr <;> exact le_add_of_nonneg_right (by positivity)
  · apply (mul_le_mul_of_nonneg_left (hp.high k h hi) (by positivity)).trans
    rw [mul_assoc K, mul_left_comm, ← mul_assoc (wt k ^ s)]
    apply mul_le_mul_of_nonneg_left _ hp.nonneg
    calc
      _ = wt k ^ (s+q) * wt h ^ e * wt (k-h) ^ (0:ℝ) + wt k ^ s * wt h ^ e * wt (k-h) ^ q := by
        rw [mul_add, mul_right_comm, Real.rpow_zero, mul_one, Real.rpow_add (wt_pos _)]
      _ ≤ 2*(3:ℝ)^|e-a| * trefoil δ 0 a b k h := by
        rw [two_mul, add_mul]
        exact add_le_add
          (trefoil_high hi hδ (by price only [hh]) (by price only [ha']) (by price only [hb]))
          (trefoil_high hi hδ (by price only [hh]) (by price only [ha]) (by price only [hb']))
      _ ≤ _ := by gcongr <;> exact le_add_of_nonneg_left (by positivity)

/-- Kernel estimate split into two frequency regions and two input norms. -/
theorem bil_mixed (d : ℕ) (g f e q s r t a b : ℝ)
    (ht : s + f ≤ t) (hlt : d / 2 + s + f + g < r + t)
    (ha : s + e ≤ a) (ha' : s + q + e ≤ a)
    (hb : e ≤ a + b) (hb' : q + e ≤ a + b)
    (hhi : d / 2 + s + q + e < a + b) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃p : Z d → Z d → ℂ⦄ ⦃K u v A B A' B'⦄, Shape g f e q p K →
      (tor d).Bd r u A → (tor d).Bd t v B →
      (tor d).Bd a u A' → (tor d).Bd b v B' →
      (tor d).Bd s (bil p u v) (C * K * (A * B + A' * B')) := by
  let δ := min (r+t-s-f-g) (a+b-s-q-e)
  have ⟨hd, hl, hh⟩ : d/2 < δ ∧ s+f+g+δ ≤ r+t ∧ s+q+e+δ ≤ a+b := by
    unfold δ
    price only [hlt, hhi]
  obtain ⟨C, hC, H⟩ := bessel_tri d δ hd
  let F := (3:ℝ)^|s| + 2*(3:ℝ)^|e-a|
  have hF : 0 < F := by unfold F; positivity
  refine ⟨F*C, by positivity, ?_⟩
  intro p K u v A B A' B' hp hu hv hu' hv'
  have h := ((H hu hv).add (H hu' hv') |>.const_mul hF.le).const_mul hp.nonneg
  rw [mul_assoc C, mul_assoc C, ← mul_add, ← mul_assoc F, ← mul_assoc K,
    mul_comm K (F*C)] at h
  apply h.bd
  intro k i
  rw [norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  have n := hp.node (by price only [hd]) ht hl hh ha ha' hb hb' k i
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right n
    (norm_nonneg _)) (norm_nonneg _)).trans
  unfold trefoil profile F
  rw [Real.rpow_zero]
  exact le_of_eq (by ring)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

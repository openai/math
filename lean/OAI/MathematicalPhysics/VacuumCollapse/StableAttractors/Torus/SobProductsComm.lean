module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.MultBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierKernel -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsConv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsMul

-- internal

/-!
# Comparisons and commutators

Sobolev estimates for the one-sided paraproduct. Complementary
to `Para` and `Mult`. For the single-stencil operators we know
the kernel shape:

* decay away from the cone of low coefficient frequencies,
* agrees with multiplication at low coefficient frequencies up to
  symbol decay of ~ .8 × (coefficient regularity − d/2).

See `Single`. Plug into `Conv` and patch.

* `bd_mulD_sub_para_mixed`: compare to multiplication.
* `bd_para_sub_para`: compare two choices of paraproduct data.
* `bd_comm_para`: commutator with a multiplier.
* `bd_dp_para`: Leibniz rule modulo smoothing error.

Also `bd_comm_mulD_lip`: a commutator for ordinary multiplication,
different in flavor. Lipschitz multiplier; coefficient controlled in
C¹ with logarithmic loss (dyadic sum).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

public section
noncomputable section

open scoped Price

-- begin internal

open Bill

-- end internal

/-- Tame estimate when replacing a multiplication by paraproduct.
Inputs f (coefficient) and u.
* For f at low frequency relative to u: use levels r and t.
  Gain up to .8 (r − d/2) relative to u.
* For f at high frequency relative to u: use levels a and b.
  In this part a rougher level of u can be used.
Uniform in coarse frequency index.
-/
theorem bd_mulD_sub_para_mixed (d : ℕ) (r t a b s : ℝ)
    (hr : d / 2 < r) (ht : s - t < 0.8 * (r - d / 2))
    (ha : s ≤ a) (hab : 0 ≤ a + b) (hd : d / 2 < a + b - s) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (c : ConeCover d) (n : ℕ) ⦃f u A B A' B'⦄,
      (tor d).Bd r f A → (tor d).Bd t u B → (tor d).Bd a f A' → (tor d).Bd b u B' →
      (tor d).Bd s (mulD f u - para c n f u)
        (C * c.cost N ^ N * (A * B + A' * B')) := /-impl-/ by
  let g := r - d/2
  obtain ⟨X, hX, HX⟩ := bil_mixed d g (-(0.8*g)) 0 0 s r t a b
    (by dsimp [g]; price only [ht]) (by dsimp [g]; price only [ht])
    (by simpa) (by simpa) hab (by simpa) (by price only [hd])
  obtain ⟨P, HP⟩ := Stub.pm_error d g (sub_nonneg.mpr hr.le)
  obtain ⟨Q, HQ⟩ := Stub.pm_bound d
  let K := P + (Q+1)
  obtain ⟨T, HT⟩ := ConeCover.bd_patch d s
  obtain ⟨N, C, hC, H⟩ := (T * (charge hX * K)).poly
  refine ⟨N, C, hC, fun c n f u A B A' B' hf hu hf' hu' => ?_⟩
  rw [← neg_sub, para_sub c n hf.has.slow hu.has.slow (hf'.has.slow_mulD hu'.has hab)]
  have nn := add_nonneg (mul_nonneg hf.nonneg hu.nonneg) (mul_nonneg hf'.nonneg hu'.nonneg)
  refine HScale.Bd.neg (HScale.Bd.mono ?_ (mul_le_mul_of_nonneg_right (H c.tab) nn))
  rw [Bill.mul_apply, mul_assoc]
  apply HT c.fits_tab
  intro i
  -- Error kernel now for a single stencil.
  let p (k h : Z d) := (c.stub i).pmSum n h (k-h) - 1
  have he : bil p f u = (c.stub i).para n f u - mulD f u := by
    funext k
    simpa only [bil, p, sub_mul, one_mul, Pi.sub_apply, mulD] using
      (((c.stub i).para_kernel n hf.has.slow hu.has.slow k).sub
        (summable_mulD_sob hf'.has hu'.has hab k).hasSum).tsum_eq
  rw [← he]
  refine HX ?_ hf hu hf' hu'
  have ap := c.fits_tab.aperture i
  refine ⟨(K.pos _).le, fun k h _ => ?_, fun k h _ => ?_⟩
  · rw [mul_assoc]
    exact (HP _ _ ap n ..).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right ((Q+1).pos _).le) (by positivity))
  · simp only [Real.rpow_zero, mul_one, mul_add]
    refine le_add_of_le_of_nonneg ?_ (K.pos _).le
    refine le_add_of_nonneg_of_le (P.pos _).le ?_
    exact (norm_sub_le ..).trans (add_le_add (HQ _ _ ap n h (k-h)).le
      (by simp))

theorem bd_mulD_sub_para (d : ℕ) (r t s : ℝ)
    (hr : d / 2 < r) (ht : s - t < 0.8 * (r - d / 2))
    (hs : s ≤ r) (hrt : 0 ≤ r + t) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (c : ConeCover d) (b : ℕ) ⦃f u A B⦄,
      (tor d).Bd r f A → (tor d).Bd t u B →
      (tor d).Bd s (mulD f u - para c b f u) (C * c.cost N ^ N * A * B) := /-impl-/ by
  obtain ⟨N, C, hC, H⟩ := bd_mulD_sub_para_mixed d r t r t s hr ht hs hrt
    (by price only [hr, ht])
  exact ⟨N, 2*C, by positivity, fun c b _ _ _ _ hf hu =>
    (H c b hf hu hf hu).mono (le_of_eq (by ring))⟩

-- begin internal
-- Rapid decay in second region: only the first region's exponents matter.

private theorem bilRapid (d : ℕ) (g f q s r t : ℝ)
    (ht : s + f ≤ t) (hlt : d / 2 + s + f + g < r + t) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ ⦃p : Z d → Z d → ℂ⦄ ⦃K u v A B⦄,
      Shape g f (-(m:ℝ)) q p K → (tor d).Bd r u A → (tor d).Bd t v B →
      (tor d).Bd s (bil p u v) (C * K * A * B) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (s-r) (s+q-r))
    (max (max (-(r+t)) (q-(r+t))) (d/2+s+q-(r+t))))
  simp only [max_lt_iff] at hm
  obtain ⟨C, hC, H⟩ := bil_mixed d g f (-(m:ℝ)) q s r t r t ht hlt
    (by price only [hm.1.1]) (by price only [hm.1.2]) (by price only [hm.2.1.1])
    (by price only [hm.2.1.2]) (by price only [hm.2.2])
  exact ⟨m, 2*C, by positivity, fun _ _ _ _ _ _ hp hu hv =>
    (H hp hu hv hu hv).mono (le_of_eq (by ring))⟩

-- Fix one stencil as a reference; bound the difference to it.

private def home (d : ℕ) : Stub d := ⟨0, 1, one_pos, by simp⟩

private theorem bdAway (d : ℕ) (r t s : ℝ)
    (hr : d / 2 < r) (ht : s - t < 0.8 * (r - d / 2)) :
    ∃ C : Bill, ∀ (τ : Tab) (a : Stub d), a.r⁻¹ ≤ τ 0 →
      ∀ (b : ℕ), 2^b ≤ τ 0 → ∀ ⦃f u A B⦄,
      (tor d).Bd r f A → (tor d).Bd t u B →
      (tor d).Bd s (a.para b f u - (home d).para 0 f u) (C τ * A * B) := by
  let g := r - d/2
  obtain ⟨m, C, hC, H⟩ := bilRapid d g (-(0.8*g)) 0 s r t
    (by dsimp [g]; price only [ht]) (by dsimp [g]; price only [ht])
  obtain ⟨P, HP⟩ := Stub.pm_error d g (sub_nonneg.mpr hr.le)
  obtain ⟨Q, HQ⟩ := Stub.pm_high d m
  let K := (P+P) + Q
  refine ⟨charge hC * K, fun τ a ha b hb f u A B hf hu => ?_⟩
  have hd : (home d).r⁻¹ ≤ τ 0 := by simpa [home] using τ.one_le 0
  let p (k h : Z d) := a.pmSum b h (k-h) - (home d).pmSum 0 h (k-h)
  have he : bil p f u = a.para b f u - (home d).para 0 f u := funext fun k => by
    simpa only [bil, p, sub_mul, Pi.sub_apply] using
      ((a.para_kernel b hf.has.slow hu.has.slow k).sub
        ((home d).para_kernel 0 hf.has.slow hu.has.slow k)).tsum_eq
  rw [← he]
  refine H ⟨(K.pos _).le, ?_, ?_⟩ hf hu
  · intro k h _
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Q.pos τ).le) (by positivity))
    rw [Bill.add_apply, add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
      (add_le_add (HP _ _ ha b ..) (by rw [norm_sub_rev]; exact HP _ _ hd 0 ..))
  · intro k h hi
    have hi' : wt (k-h) ≤ 2 * wt h := by price only [hi]
    rw [Real.rpow_zero, Real.rpow_zero, mul_add, mul_one]
    have hq : Q τ * wt h ^ (-(m:ℝ)) ≤ K τ * wt h ^ (-(m:ℝ)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ((P+P).pos τ).le) (by positivity)
    exact (norm_sub_le ..).trans (add_le_add
      ((HQ _ _ ha b hb _ _ hi').le.trans hq)
      ((HQ _ _ hd 0 (by simpa using τ.one_le 0) _ _ hi').le.trans hq))

-- end internal

/-- Two quantizations of paraproduct differ by a lower order operator. -/
theorem bd_para_sub_para (d : ℕ) (r t s : ℝ)
    (hr : d / 2 < r) (ht : s - t < 0.8 * (r - d / 2)) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ (c c' : ConeCover d) (b b' : ℕ) ⦃f u A B⦄,
      (tor d).Bd r f A → (tor d).Bd t u B →
      (tor d).Bd s (para c b f u - para c' b' f u)
        (C * ((c.cost N * 2^b)^N + (c'.cost N * 2^b')^N) * A * B) := /-impl-/ by
  obtain ⟨Q, HQ⟩ := bdAway d r t s hr ht
  obtain ⟨P, HP⟩ := ConeCover.bd_patch d s
  obtain ⟨N, C, hC, H⟩ := (P * Q).poly
  refine ⟨N, C, hC, fun c c' b b' f u A B hf hu => ?_⟩
  have h (c : ConeCover d) (b : ℕ) : (tor d).Bd s
      (para c b f u - (home d).para 0 f u) (C * (c.cost N * 2^b)^N * A * B) := by
    rw [para_sub _ _ hf.has.slow hu.has.slow ((home d).slow_para _ hf.has.slow hu.has.slow)]
    refine HScale.Bd.mono ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (H (c.tabB b)) hf.nonneg) hu.nonneg)
    rw [Bill.mul_apply, mul_assoc (P.val _), mul_assoc (P.val _)]
    exact HP (c.fits_tabB b) fun i =>
      HQ _ _ ((c.fits_tabB b).aperture i) _ (c.coarse_tabB b) hf hu
  rw [mul_add, add_mul, add_mul]
  simpa only [sub_sub_sub_cancel_right] using (h c b).sub (h c' b')

-- begin internal
-- First the commutator with a single-stencil operator.

private theorem bcStub (d : ℕ) (q t s r : ℝ)
    (hst : s + q - 1 ≤ t) (hr : d / 2 + 1 < r) :
    ∃ C : Bill, ∀ (τ : Tab) (a : Stub d), a.r⁻¹ ≤ τ 0 →
      ∀ (b : ℕ), 2^b ≤ τ 0 → ∀ ⦃m f u M A B⦄,
      MultBd q m M → (tor d).Bd r f A → (tor d).Bd t u B →
      (tor d).Bd s (m * a.para b f u - a.para b f (m * u)) (C τ * M * A * B) := by
  obtain ⟨j, C, hC, H⟩ := bilRapid d 1 (q-1) q s r t
    (by rwa [← add_sub_assoc]) (by price only [hst, hr])
  obtain ⟨P, HP⟩ := Stub.pm_bound d
  obtain ⟨Q, HQ⟩ := Stub.pm_high d j
  refine ⟨charge hC * (P+Q), fun τ a ha b hb m f u M A B hm hf hu => ?_⟩
  have huv := (hm.op (sub_add_cancel t q).le).bd hu
  let p (k h : Z d) := a.pmSum b h (k-h) * (m k - m (k-h))
  have he : bil p f u = m * a.para b f u - a.para b f (m * u) := by
    funext k
    simpa only [bil, p, Pi.mul_apply, Pi.sub_apply, mul_sub, sub_mul,
      mul_assoc, mul_left_comm, mul_comm]
      using (((a.para_kernel b hf.has.slow hu.has.slow k).mul_left (m k)).sub
        (a.para_kernel b hf.has.slow huv.has.slow k)).tsum_eq
  rw [← he, Bill.mul_apply, mul_assoc (charge _ |>.val _)]
  refine H ⟨mul_nonneg ((P+Q).pos _).le hm.nonneg, fun k h hl => ?_, fun k h hl => ?_⟩ hf hu
  · unfold p
    rw [norm_mul, Real.rpow_one, mul_assoc ((P+Q).val _), mul_assoc ((P+Q).val _)]
    exact mul_le_mul ((HP _ _ ha b _ _).le.trans (le_add_of_nonneg_right (Q.pos _).le))
      (by simpa only [sub_sub_cancel] using hm.diff k (k-h) (by rwa [sub_sub_cancel]))
      (norm_nonneg _) ((P+Q).pos _).le
  · unfold p
    rw [norm_mul, mul_right_comm _ M, mul_assoc _ M, mul_add M]
    exact mul_le_mul ((HQ _ _ ha b hb h _ (by price only [hl])).le.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (P.pos _).le) (by positivity)))
      ((norm_sub_le ..).trans (add_le_add (hm.bound _) (hm.bound _))) (norm_nonneg _)
      (mul_nonneg ((P+Q).pos _).le (by positivity))

-- end internal

/-- Commutator gains one derivative, at all levels. -/
theorem bd_comm_para (d : ℕ) (q t s r : ℝ)
    (hst : s + q - 1 ≤ t) (hr : d / 2 + 1 < r) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (c : ConeCover d) (b : ℕ) ⦃m f u M A B⦄,
      MultBd q m M → (tor d).Bd r f A → (tor d).Bd t u B →
      (tor d).Bd s (m * para c b f u - para c b f (m * u))
        (C * (c.cost N * 2^b)^N * M * A * B) := /-impl-/ by
  obtain ⟨P, HP⟩ := bcStub d q t s r hst hr
  obtain ⟨Q, HQ⟩ := ConeCover.bd_patch d s
  obtain ⟨D, hD, HD⟩ := cBdD_of_bd d 0 (s := r) (by push_cast; price only [hr])
  obtain ⟨T, HT⟩ := Stub.bd_para d t
  obtain ⟨k, hk⟩ := exists_nat_gt (max (d/2+1:ℝ) (max (max s (s+q)) (max (-t) (q-t))))
  simp only [max_lt_iff] at hk
  obtain ⟨E, hE, HE⟩ := bd_comm_mulD d q t s k hst hk.1 hk.2.1.1.le hk.2.1.2.le
    (by price only [hk.2.2.1]) (by price only [hk.2.2.2])
  let feeK := charge (show 0 < (d+1 : ℝ)^k by positivity) * fee k ^ (k+1)
  let U := charge hE * feeK * (T * charge hD)
  obtain ⟨N, C, hC, H⟩ := (fee 0 * U + Q * P).poly
  refine ⟨N, C, hC, fun c b m f u M A B hm hf hu => ?_⟩
  let τ := c.tabB b
  have hc := c.fits_tabB b
  have hb := c.coarse_tabB b
  apply HScale.Bd.mono _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (H τ) hm.nonneg) hf.nonneg) hu.nonneg)
  rw [Bill.add_apply, add_mul, add_mul, add_mul]
  -- Split into commutators with patch weights and localized single-stencil ones.
  let v := ∑ i, c.localize i (m * (c.stub i).para b f u)
  rw [← sub_add_sub_cancel _ v]
  have TT (i) := HT τ _ (hc.aperture i) b hb (HD hf) hu
  apply HScale.Bd.add
  · unfold v
    rw [para, Finset.mul_sum, ← Finset.sum_sub_distrib, Bill.mul_apply]
    simp only [mul_assoc ((fee 0).val τ)]
    apply hc.bd_sum
    intro i
    apply (HE hm (hc.weightD_cb k i).bd (TT i)).mono
    change E*M*feeK τ*(T τ*(D*A)*B) ≤ E*feeK τ*(T τ*D)*M*A*B
    exact le_of_eq (by ac_rfl)
  · let hm' := hm.op (sub_add_cancel t q).le
    have h₁ (i) := (hm'.bd (TT i)).has.slow
    have h₂ (i) := (c.stub i).slow_para b hf.has.slow (hm'.bd hu).has.slow
    unfold v para
    rw [← Finset.sum_sub_distrib, Bill.mul_apply]
    simp only [← fun i => c.localize_sub i (h₁ i) (h₂ i), mul_assoc (Q.val τ)]
    exact HQ hc fun i => HP τ _ (hc.aperture i) b hb hm hf hu

-- begin internal
-- Leibniz exact before patching. Derivatives of partition sum to zero:
-- free to subtract any reference operator.

private theorem dpFormula {d : ℕ} (c : ConeCover d) (b : ℕ) (i : Fin d) {f u v : D d}
    (hf : Slow f) (hu : Slow u) (hv : Slow v) :
    dp i (para c b f u) - para c b f (dp i u) - para c b (dp i f) u =
    ∑ j, mulD (dp i (c.weightD j)) ((c.stub j).para b f u - v) := by
  have hw (j) := (c.fast_weightD j).dp i
  have h (j) := (c.stub j).slow_para b hf hu
  have h0 : dp i (∑ j, c.weightD j) = 0 := by
    rw [c.sum_weightD]
    funext k
    simp only [dp, Pi.single_apply]
    split
    · next hk => subst k; simp
    · simp
  simp_rw [fun j => mulD_sub ((hw j).compat (h j)) ((hw j).compat hv)]
  rw [Finset.sum_sub_distrib, ← sum_mulD _ (fun j _ => (hw j).compat hv),
    ← dp_sum, h0, zero_mulD, sub_zero]
  unfold para
  rw [dp_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ConeCover.localize_eq]
  rw [dp_mulD i ((hw j).compat (h j)) ((c.fast_weightD j).compat ((h j).dp i)),
    Stub.dp_para _ _ i hf hu,
    mulD_add ((c.fast_weightD j).compat ((c.stub j).slow_para b (hf.dp i) hu))
      ((c.fast_weightD j).compat ((c.stub j).slow_para b hf (hu.dp i)))]
  abel

-- end internal

/-- Differentiating a paradifferential product. Error from the spatial
patches gains almost .8 (r − d/2) derivatives. -/
theorem bd_dp_para (d : ℕ) (r t s : ℝ)
    (hr : d / 2 < r) (ht : s - t < 0.8 * (r - d / 2)) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ (c : ConeCover d) (b : ℕ) ⦃f u A B⦄,
        (tor d).Bd r f A → (tor d).Bd t u B → ∀ i : Fin d,
        (tor d).Bd s
          (dp i (para c b f u) - para c b f (dp i u) - para c b (dp i f) u)
          (C * (c.cost N * 2^b)^N * A * B) := /-impl-/ by
  obtain ⟨Q, HQ⟩ := bdAway d r t s hr ht
  obtain ⟨k, hk⟩ := exists_nat_ge |s|
  obtain ⟨D, hD, HD⟩ := op_mulD_cBd d k
  let P := charge hD * fee (k+1) ^ (k+1+1)
  obtain ⟨N, C, hC, H⟩ := (fee 0 * (P * Q)).poly
  refine ⟨N, C, hC, fun c b f u A B hf hu i => ?_⟩
  have hc := c.fits_tabB b
  rw [dpFormula _ _ _ hf.has.slow hu.has.slow ((home d).slow_para 0 hf.has.slow hu.has.slow)]
  apply HScale.Bd.mono _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (H (c.tabB b)) hf.nonneg) hu.nonneg)
  rw [Bill.mul_apply, Bill.mul_apply]
  simp only [mul_assoc ((fee 0).val _), mul_assoc (P.val _)]
  exact hc.bd_sum fun j => (HD ((hc.weightD_cb _ j).dp i) hk).bd
    (HQ _ _ (hc.aperture j) _ (c.coarse_tabB b) hf hu)

-- begin internal

/-!
### Lipschitz multiplier versus a band-limited coefficient

If nonzero summands involve frequencies where the multiplier varies by
at most D, one can clip the multiplier to size ≲D: pointwise in output
frequency, one of four clipped multipliers captures *all* contributing
differences. This simple trick gives a band estimate without any
differentiability of the multiplier.
-/
namespace BandComm

private def shift (b : Bool) : ℝ := if b then 0.25 else -0.25

private def rc (b : Bool) (D x : ℝ) :=
  8 * D * Int.fract (x / (8*D) + shift b)

private theorem rc_bound (b : Bool) {D : ℝ} (h : 0 ≤ D) (x : ℝ) :
    |rc b D x| ≤ 8 * D := by
  unfold rc
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
  exact mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le

private theorem good_shift (x : ℝ) :
    ∃ b, 0.25 ≤ x + shift b - ⌊x⌋ ∧ x + shift b - ⌊x⌋ ≤ 0.75 := by
  have := Int.floor_eq_iff.mp (Eq.refl ⌊x⌋)
  rcases le_total (x - ⌊x⌋) 0.5 with h | h
  · exact ⟨true, by dsimp [shift]; price⟩
  · exact ⟨false, by dsimp [shift]; price⟩

private theorem rc_at (D x : ℝ) :
    ∃ b, ∀ y, |x-y| ≤ D → rc b D x - rc b D y = x-y := by
  obtain ⟨b, hl, hr⟩ := good_shift (x/(8*D))
  refine ⟨b, fun y h => ?_⟩
  rcases lt_or_eq_of_le ((abs_nonneg _).trans h) with hD | hD
  · have e : |x/(8*D) - y/(8*D)| ≤ 1/8 := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 8*D), div_le_iff₀ (by positivity)]
      price only [h]
    have hl₁ : ⌊x/(8*D)+shift b⌋ = ⌊x/(8*D)⌋ :=
      Int.floor_eq_iff.mpr (by price only [hl, hr, e])
    have hl₂ : ⌊y/(8*D)+shift b⌋ = ⌊x/(8*D)⌋ :=
      Int.floor_eq_iff.mpr (by price only [hl, hr, e])
    unfold rc Int.fract
    rw [hl₁, hl₂, ← mul_sub, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub,
      ← sub_div, mul_div_cancel₀ _ (by positivity)]
  · have : x = y := sub_eq_zero.mp (abs_nonpos_iff.mp (h.trans hD.ge))
    simp [this]

private abbrev Box := Bool × Bool
private def clip (b : Box) (D : ℝ) (z : ℂ) : ℂ :=
  ⟨rc b.1 D z.re, rc b.2 D z.im⟩

private theorem clip_bound (b : Box) {D : ℝ} (h : 0 ≤ D) (z : ℂ) :
    ‖clip b D z‖ ≤ 16 * D := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact (add_le_add (rc_bound _ h _) (rc_bound _ h _)).trans (le_of_eq (by ring))

private theorem clip_at (D : ℝ) (z : ℂ) :
    ∃ b, ∀ w, ‖z-w‖ ≤ D → clip b D z - clip b D w = z-w :=
  let ⟨i, hi⟩ := rc_at D z.re
  let ⟨j, hj⟩ := rc_at D z.im
  ⟨(i, j), fun w h => Complex.ext (hi w.re ((Complex.abs_re_le_norm _).trans h))
    (hj w.im ((Complex.abs_im_le_norm _).trans h))⟩

variable {d : ℕ} {f u m : D d} {L A B U : ℝ}

private def com (m f u : D d) := m * mulD f u - mulD f (m * u)

private theorem row (hf : (tor d).Has 1 f) (hu : (tor d).Has 0 u)
    (hm : (tor d).Has (-1) (m * u)) (k : Z d) :
    HasSum (fun h => (m k - m (k-h)) * (f h * u (k-h))) (com m f u k) :=
  (((summable_mulD_sob hf hu (by norm_num) k).hasSum.mul_left (m k)).sub
    (summable_mulD_sob hf hm (by norm_num) k).hasSum).congr_fun
    (fun h => by simp only [Pi.mul_apply]; ring)

private theorem splice (v : Box → D d) (b : Z d → Box) (h : ∀ i, (tor d).Bd 0 (v i) A) :
    (tor d).Bd 0 (fun k => v (b k) k) (4 * A) := by
  let g (i : Box) (k : Z d) := if b k = i then v i k else 0
  have hg (i : Box) : (tor d).Bd 0 (g i) A := (h i).tor_mono fun k => by
    by_cases e : b k = i <;> simp [g, e]
  rw [show (fun k => v (b k) k) = ∑ i, g i from funext fun k => by simp [g]]
  have he : 4 * A = ∑ _i : Box, A := by norm_num [Box]
  rw [he]
  exact HScale.bd_sum (fun i _ => hg i)

private theorem cheap (hf : (tor d).Has 1 f) (hf' : CBdD 0 f A) (hu : (tor d).Bd 0 u U)
    (hm : (tor d).Has (-1) (m * u)) (hB : 0 ≤ B)
    (h : ∀ k l, f (k-l) ≠ 0 → ‖m k - m l‖ ≤ B) :
    (tor d).Bd 0 (com m f u) (128 * B * A * U) := by
  let M (i : Box) (k) := clip i B (m k)
  have bd (i) := op_multiplier (u := M i) (s := 0) (t := 0) (a := 16*B)
    (fun k => by simpa using clip_bound i hB (m k))
  have H (i) := (((bd i).bd (hf'.op_zero.bd hu)).sub (hf'.op_zero.bd ((bd i).bd hu)))
  choose b hb using fun k => clip_at B (m k)
  have e : com m f u = fun k => com (M (b k)) f u k := by
    funext k
    apply (row hf hu.has hm k).unique
    refine (row hf hu.has (((bd (b k)).bd hu).has.lower (by norm_num)) k).congr_fun ?_
    intro l
    by_cases hl : f l = 0
    · simp [hl]
    simp only [M, hb k _ (h k (k-l) (by simpa))]
  rw [e]
  exact (splice (fun i => com (M i) f u) b H).mono (le_of_eq (by ring))

private theorem plus {g : D d} (hf : (tor d).Has 1 f) (hg : (tor d).Has 1 g)
    (hu : (tor d).Has 0 u) (hm : (tor d).Has (-1) (m * u)) :
    com m (f + g) u = com m f u + com m g u := by
  rw [com, com, com,
    add_mulD (hf.compat hu (by norm_num)) (hg.compat hu (by norm_num)),
    add_mulD (hf.compat hm (by norm_num)) (hg.compat hm (by norm_num)), mul_add]
  abel

private theorem band (hl : 0 ≤ L)
    (hd : ∀ k l, ‖m k - m l‖ ≤ L * ‖lat k - lat l‖)
    (hu : (tor d).Bd 0 u U) (hm : (tor d).Has (-1) (m * u))
    (hf : (tor d).Has 1 f) {R} (hR : 0 < R) (hA : CBdD 0 f (A/R))
    (hs : ∀ k, 4*R ≤ ‖lat k‖ → f k = 0) :
    (tor d).Bd 0 (com m f u) (512 * L * A * U) := by
  refine (cheap hf hA hu hm (by positivity : 0 ≤ L * (4*R)) (fun k l h => ?_)).mono
    (le_of_eq (by rw [div_eq_mul_inv]; linear_combination 512*L*A*U*mul_inv_cancel₀ hR.ne'))
  refine (hd k l).trans (mul_le_mul_of_nonneg_left ?_ hl)
  rw [← lat_sub]
  exact le_of_not_ge (fun e => h (hs _ e))

private def bump : ContDiffBump (0 : X d) := ⟨1, 2, one_pos, one_lt_two⟩
private def ψ (x : X d) : ℂ := bump x
private def partialFreq (n : ℕ) (f : D d) (k : Z d) := ψ (((2:ℝ)^n)⁻¹ • lat k) * f k

private theorem smooth : ContDiff ℝ (d+1 : ℕ) (ψ (d := d)) :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff

private theorem inner {x : X d} (h : ‖x‖ ≤ 1) : ψ x = 1 := by
  simp [ψ, bump.one_of_mem_closedBall (x := x) (by simpa)]

private theorem outer {x : X d} (h : 2 ≤ ‖x‖) : ψ x = 0 := by
  simp [ψ, bump.zero_of_le_dist (x := x) (by simpa)]

private theorem norm_ψ (x : X d) : ‖ψ x‖ ≤ 1 := by
  simpa [ψ, abs_of_nonneg bump.nonneg] using bump.le_one (x := x)

private theorem compact : HasCompactSupport (ψ (d := d)) :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

private theorem kill (f : D d) (n : ℕ) (k : Z d) (h : 2 * 2^n ≤ ‖lat k‖) :
    partialFreq n f k = 0 := by
  rw [partialFreq, outer, zero_mul]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
  exact (le_div_iff₀ (by positivity)).mpr h

private theorem one (hf : CBdD 1 f A) (n : ℕ) :
    (tor d).Has 1 (partialFreq n f) := by
  rw [← Nat.cast_one (R := ℝ)]
  refine (hf.bd.tor_mono ?_).has
  intro k
  rw [partialFreq, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_ψ _)

-- Sum low bands. Each annulus of coefficient costs ≲ A / frequency
-- in C⁰, so by `band` has uniform commutator cost.

private theorem dyadic (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) ⦃m f u : D d⦄ ⦃L A U⦄, 0 ≤ L →
      (∀ k l, ‖m k - m l‖ ≤ L * ‖lat k - lat l‖) →
      (tor d).Bd 0 u U → (tor d).Has (-1) (m * u) →
      CBdD 1 f A → (tor d).Bd 0 (com m (partialFreq n f) u) (C*L*((n+1)*A)*U) := by
  let p (x : X d) := ψ ((2:ℝ)⁻¹ • x) - ψ x
  have hsm : ContDiff ℝ (d+1 : ℕ) p :=
    (smooth.comp ((contDiff_const (c := (2:ℝ)⁻¹)).smul contDiff_id)).sub smooth
  have hc : HasCompactSupport p := (compact.comp_smul (by norm_num)).sub compact
  have h0 : 0 ∉ tsupport p := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [Metric.closedBall_mem_nhds (0 : X d) one_pos] with x hx
    simp only [Metric.mem_closedBall, dist_zero_right] at hx
    unfold p
    rw [inner, inner hx, sub_self, Pi.zero_apply]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    price only [hx]
  obtain ⟨E, hE, HE⟩ := cBdD_annulus hc hsm h0 1
  obtain ⟨G, hG, HG⟩ := cBdD_low (d := d) compact smooth
  let K := G+E
  have he : E ≤ K := le_add_of_nonneg_left hG.le
  have hg : G ≤ K := le_add_of_nonneg_right hE.le
  refine ⟨512*K, mul_pos (by norm_num) (hE.trans_le he), ?_⟩
  intro n m f u L A U hL hd hu hm hf
  induction n with
  | zero =>
    have hb : CBdD 0 (partialFreq 0 f) (K*A/1) := by
      rw [div_one]
      exact (HG (R := (2:ℝ)^0) (by positivity) (hf.lower zero_le_one)).mono
        (mul_le_mul_of_nonneg_right hg hf.nonneg)
    exact (band hL hd hu hm (one hf 0) one_pos hb
      (fun k hk => kill _ 0 k (le_trans (by norm_num) hk))).mono
      (le_of_eq (by push_cast; ring))
  | succ n ih =>
    let v := partialFreq (n+1) f - partialFreq n f
    have hv : (tor d).Has 1 v := (one hf _).sub (one hf _)
    have hb : CBdD 0 v (K*A/2^n) := by
      have e : v = (fun k => p (((2:ℝ)^n)⁻¹ • lat k)) * f := by
        funext k
        simp only [v, partialFreq, Pi.sub_apply, Pi.mul_apply, p, pow_succ, mul_inv_rev,
          smul_smul, sub_mul]
      rw [e]
      apply (HE (by positivity) hf).mono
      rw [pow_one, mul_right_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hf.nonneg) (by positivity)
    rw [show partialFreq (n+1) f = v + partialFreq n f from (sub_add_cancel ..).symm,
      plus hv (one hf n) hu.has hm]
    refine ((band hL hd hu hm hv (by positivity) hb ?_).add ih).mono
      (le_of_eq (by push_cast; ring))
    intro k hk
    unfold v
    rw [Pi.sub_apply, kill, kill, sub_self]
    · price only [hk, show (0:ℝ)<2^n by positivity]
    · rw [pow_succ]; price only [hk]

private theorem tail {s : ℝ} (hf : (tor d).Bd s f B) (n : ℕ) :
    (tor d).Bd (s-1) (f - partialFreq n f) (B/2^n) := by
  let q (k : Z d) := 1 - ψ (((2:ℝ)^n)⁻¹ • lat k)
  have eq : f - partialFreq n f = q * f := by
    funext k
    simp only [Pi.sub_apply, partialFreq, Pi.mul_apply, q, sub_mul, one_mul]
  rw [eq, div_eq_inv_mul]
  apply hf.tor_multiplier
  intro k
  rw [sub_sub_cancel, Real.rpow_one]
  rcases le_total (wt k) (2^n) with h | h
  · unfold q
    rw [inner, sub_self, norm_zero]
    · positivity
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, norm_lat]
      exact (div_le_one (by positivity)).mpr ((norm_le_wt k).trans h)
  · rw [← div_eq_inv_mul]
    refine le_trans ?_ ((one_le_div (by positivity)).mpr h)
    have hn (x : X d) : ‖(1:ℂ)-ψ x‖ ≤ 1 := by
      rw [ψ, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr bump.le_one)]
      exact sub_le_self _ bump.nonneg
    exact hn _

private def center (m : D d) (k : Z d) := m k - m 0

private theorem uncenter (hf : (tor d).Has 1 f) (hu : (tor d).Has 0 u)
    (hc : (tor d).Has (-1) (center m * u)) :
    com m f u = com (center m) f u := by
  have e : m * u = center m * u + m 0 • u := by
    funext k
    simp [center, sub_mul]
  have hm : (tor d).Has (-1) (m * u) := e.symm ▸ hc.add ((hu.smul _).lower (by norm_num))
  funext k
  apply (row hf hu hm k).unique
  refine (row hf hu hc k).congr_fun (fun _ => ?_)
  simp only [center, sub_sub_sub_cancel_right]

private theorem mb (hl : 0 ≤ L) (hd : ∀ k l, ‖m k - m l‖ ≤ L * ‖lat k - lat l‖) :
    MultBd 1 (center m) L := by
  have h (k l) : ‖m k - m l‖ ≤ L * wt (k-l) := by
    refine (hd k l).trans (mul_le_mul_of_nonneg_left ?_ hl)
    rw [← lat_sub, norm_lat]
    exact norm_le_wt _
  exact ⟨fun k => by simpa [center] using h k 0,
    fun k l _ => by simpa [center] using h k l⟩

end BandComm

open BandComm

-- end internal

/-- C¹ (up to logarithmic loss) commutator with Lipschitz multiplier.
The integer n is free; e.g. take n ≈ log₂(B/A) when B ≥ A > 0. -/
theorem bd_comm_mulD_lip (d : ℕ) (s : ℝ) (hs : d / 2 + 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) ⦃m : D d⦄ ⦃f u L A B U⦄, 0 ≤ L →
      (∀ k l, ‖m k - m l‖ ≤ L * ‖lat k - lat l‖) →
      CBdD 1 f A → (tor d).Bd s f B → (tor d).Bd 0 u U →
      (tor d).Bd 0 (m * mulD f u - mulD f (m * u))
        (C * L * ((n+1)*A + B/2^n) * U) := /-impl-/ by
  -- Split into low dyadic bands, and a Sobolev tail spending one derivative.
  -- For the tail use the standard estimate with the centered multiplier.
  have hs' : 2 ≤ s := by price only [hs, show (0:ℝ) ≤ d/2 by positivity]
  obtain ⟨E, hE, HE⟩ := bd_comm_mulD d 1 0 0 (s-1) (by norm_num)
    (by price only [hs]) (by price only [hs']) (by price only [hs'])
    (by price only [hs']) (by price only [hs'])
  obtain ⟨G, hG, HG⟩ := dyadic d
  refine ⟨max G E, by positivity, ?_⟩
  intro n m f u L A B U hL hd hf hf' hu
  have h1 : (tor d).Has 1 f := hf'.has.lower (by price only [hs'])
  have hm := mb hL hd
  have hc := ((hm.op (by norm_num : (-1:ℝ) + 1 ≤ 0)).bd hu).has
  change (tor d).Bd _ (com m f u) _
  rw [uncenter h1 hu.has hc]
  let v := partialFreq n f
  have hv : (tor d).Has 1 v := BandComm.one hf n
  rw [show com (center m) f u = com (center m) v u + com (center m) (f-v) u by
    rw [← BandComm.plus hv (h1.sub hv) hu.has hc, add_sub_cancel]]
  have hlow := HG n hL (fun k l => by simpa [center] using hd k l) hu hc hf
  apply (hlow.add (HE hm (tail hf' n) hu)).mono
  have hA : 0 ≤ (n+1:ℝ)*A := mul_nonneg (by positivity) hf.nonneg
  have hB := div_nonneg hf'.nonneg (show 0 ≤ (2:ℝ)^n by positivity)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hu.nonneg
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hL) hA)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hL) hB)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Defs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Walsh

/-!
# Cube extraction, replacing `detec:alternatives`

We use `N=2^d` pair differences (`d` large). The size functional is the norm
of the sum with coefficients equal to the sums of `d` signs (all combinations).
If it is moderate, use the `d`-dimensional Walsh cube, whose axial norms are
controlled by averaging the signed permutation orbit (Khintchine). If it is
large, use the obvious `N`-dimensional cube.

The smoothing resolution is not governed by `N` or `d` but by the *size*
itself. Roughly, we can afford a Lipschitz constant polylogarithmic in the
size; if we cannot realize this by smoothing on a commensurate scale, the
size must halve upon smoothing; iterate (the total smoothing budget stays
bounded); but the size is always bounded below. Thus no Gevrey hypothesis
or higher-order regularity is needed.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract

open Filter

variable {G E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : G → E → E} {l : G → ℝ} {W : Set E}

lemma adaptive (R : Reservoir T l W) {B : ℝ} (hB : 1 < B) (n₀ : ℕ) :
    ∃ A : ℝ, ∀ p : Seminorm ℝ E, Continuous p → (∀ g x, p (T g x) = p x) →
      (∀ x ∈ W, A ≤ p x) →
      ∃ (n : ℕ), n₀ ≤ n ∧ ∃ y ∈ W, B^n ≤ p y ∧
        ∀ g, p (T g y - y) ≤ (n:ℝ)^4 * l g * p y := by
  obtain ⟨C,hC,step⟩ := R.step
  obtain ⟨k,hk⟩ := exists_nat_gt (4*C*B + 1)
  let m := max k n₀
  refine ⟨B^m, fun p cp ip h => ?_⟩
  by_contra bad
  have hB0 : 0 < B := by linarith
  have big (n : ℕ) (hn : m ≤ n) : ∀ x ∈ R.layer n, B^n ≤ p x := by
    induction n, hn using Nat.le_induction with
    | base => exact fun x hx => h x (R.subset _ hx)
    | succ n hn ih =>
      intro x hx
      by_contra! small
      obtain ⟨y,hy,hg⟩ := step p cp ip n x hx
      have hp := ih y hy
      have h1 : 4*C*B + 1 ≤ n := hk.le.trans (by exact_mod_cast (le_max_left ..).trans hn)
      have h2 : (1:ℝ) ≤ n := by nlinarith
      refine bad ⟨n,(le_max_right ..).trans hn,y,R.subset _ hy,hp,fun g => (hg g).trans ?_⟩
      have := R.nonneg g
      calc
        _ ≤ C * (2*n)^2 * l g * (B * p y) := by
          have hxy : p x ≤ B * p y := small.le.trans (by rw [pow_succ']; gcongr)
          have := apply_nonneg p x
          gcongr
          linarith
        _ = (4*C*B)*(n:ℝ)^2 * l g * p y := by ring
        _ ≤ _ := by
          have := apply_nonneg p y
          rw [show (n:ℝ)^4 = (n:ℝ)^2 * (n:ℝ)^2 by ring]
          gcongr; nlinarith
  obtain ⟨x,hx⟩ := R.common
  obtain ⟨n,hn,hpow⟩ := ((eventually_ge_atTop m).and
    ((tendsto_pow_atTop_atTop_of_one_lt hB).eventually (eventually_gt_atTop (p x)))).exists
  exact hpow.not_ge (big n hn x (hx _))

variable {I : Type} {D n : ℕ} {q : Seminorm ℝ (I → E)} {y : E}

def profile (q : Seminorm ℝ (I → E)) (c : I → ℝ) : Seminorm ℝ E :=
  q.comp (show E →ₗ[ℝ] (I → E) from
    { toFun := fun x i => c i • x
      map_add' := fun x y => by ext; simp [smul_add]
      map_smul' := fun s x => by ext; simp [smul_smul, mul_comm] })

lemma normalize (hy : y ∈ W)
    (c : I → ℝ) (hp : 0 < profile q c y)
    (lip : ∀ g, profile q c (T g y - y) ≤ (n:ℝ)^4 * l g * profile q c y)
    {J : Type} [Fintype J] (a : J → I → ℝ)
    (corners : ∀ b : J → Bool, ∃ (σ : Equiv.Perm I) (s : I → Bool),
      ∀ i, ∑ j : J, sign (b j) * a j i = sign (s i) * c (σ i))
    (axial : ∀ j, (2:ℝ)^(D*n) * (1 + Real.log (Fintype.card J + 1 : ℝ)) *
      q (fun i => a j i • y) ≤ profile q c y) :
    HasCube T l W q D n := by
  let p := profile q c y
  let scale (b : I → ℝ) (i : I) := b i / p
  have hs (b : I → ℝ) (z : E) : q (fun i => scale b i • z) = profile q b z / p := by
    have he : (fun i => scale b i • z) = p⁻¹ • (fun i => b i • z) := by
      ext; simp [scale, smul_smul, div_eq_mul_inv, mul_comm]
    rw [he, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      mul_comm, div_eq_mul_inv]
    rfl
  refine ⟨y,hy,scale c, ?_, ?_, J,inferInstance,fun j => scale (a j), ?_, ?_⟩
  · rw [hs]; exact div_self hp.ne'
  · intro g; rw [hs]; exact (div_le_iff₀ hp).mpr (lip g)
  · intro b
    obtain ⟨σ,s,h⟩ := corners b
    refine ⟨σ,s,fun i => ?_⟩
    simp only [scale, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, h]
  · intro j
    rw [hs, ← mul_div_assoc]
    exact (div_le_one hp).mpr (axial j)

lemma walshCube {d : ℕ} {q : Seminorm ℝ (Bits d → E)} {C : ℝ}
    (h : Family T W C q) (hy : y ∈ W)
    (hp : 0 < profile q weight y)
    (lip : ∀ g, profile q weight (T g y - y) ≤ (n:ℝ)^4 * l g * profile q weight y)
    (small : 4 * ((2:ℝ)^(D*n) * (1 + Real.log (d + 1 : ℝ))) ≤ √(d : ℝ)) :
    HasCube T l W q D n := by
  refine normalize hy weight hp lip (fun j i => sign (i j)) ?_ ?_
  · exact fun b => ⟨shift b,fun _ => true,fun i => by rw [weight_shift]; simp [sign]⟩
  · intro j
    rw [Fintype.card_fin]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right small (apply_nonneg ..)).trans (h.walsh y j)

lemma directCube {d : ℕ} {q : Seminorm ℝ (Bits d → E)} {C : ℝ}
    (h : Family T W C q) (hy : y ∈ W)
    (hp : 0 < profile q weight y)
    (lip : ∀ g, profile q weight (T g y - y) ≤ (n:ℝ)^4 * l g * profile q weight y)
    (big : (2:ℝ)^(D*n) * (1 + Real.log ((2:ℝ)^d + 1)) * (d*C) ≤ profile q weight y) :
    HasCube T l W q D n := by
  refine normalize hy weight hp lip (fun j => Pi.single j (weight j)) ?_ ?_
  · exact fun b => ⟨1,b,fun i => by simp [Pi.single_apply]⟩
  · intro j
    have he : (fun i => (Pi.single j (weight j) : Bits d → ℝ) i • y) = weight j • Pi.single j y := by
      funext i; by_cases h : i = j <;> simp [h]
    rw [he, map_smul_eq_mul, Real.norm_eq_abs]
    rw [show Fintype.card (Bits d) = 2^d by simp [Bits]]
    push_cast
    refine (mul_le_mul_of_nonneg_left ?_ ?_).trans big
    · exact mul_le_mul (abs_weight j) (h.unit y hy j).2 (apply_nonneg ..) (by positivity)
    · have := Real.log_nonneg (show 1 ≤ (2:ℝ)^d+1 by simp)
      positivity

-- Loose estimates to compare the two options.
lemma log_up (x : ℝ) (hx : 1 ≤ x) (m : ℕ) :
    1 + Real.log (x^m + 1) ≤ 2 + m*x := by
  have hx' : 0 < x := by linarith
  have h := Real.log_le_log (by positivity) (show x^m + 1 ≤ 2*x^m by
    linarith [one_le_pow₀ (n := m) hx])
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx') (Nat.cast_nonneg m)
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma small_bound (t b : ℝ) (ht : 32 ≤ t) (hb : 0 ≤ b) (h : b ≤ t) :
    4 * (b * (1 + Real.log (t^6 + 1))) ≤ √(t^6) := by
  have ht' : 0 ≤ t := by linarith
  have hl : 1 + Real.log (t^6 + 1) ≤ 8*t :=
    (log_up _ (by linarith) _).trans (by push_cast; linarith)
  calc
    _ ≤ 4 * (t * (8*t)) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hl hb).trans (by gcongr)) (by norm_num)
    _ = 32 * t^2 := by ring
    _ ≤ t * t^2 := by gcongr
    _ = _ := by rw [show t^6 = (t * t^2)^2 by ring, Real.sqrt_sq (by positivity)]

lemma big_bound (d : ℕ) (b C : ℝ) (hb : 4 ≤ b) (hd : (d:ℝ) ≤ b^6) (hC : C ≤ b) :
    b * (1 + Real.log ((2:ℝ)^d + 1)) * (d*C) ≤ b^15 := by
  have hb' : 0 ≤ b := by linarith
  have hl : 0 ≤ 1 + Real.log ((2:ℝ)^d + 1) :=
    add_nonneg zero_le_one (Real.log_nonneg (by simp))
  have hl' : 1 + Real.log ((2:ℝ)^d + 1) ≤ b*b^6 := calc
      _ ≤ (2:ℝ) + d*2 := log_up _ (by norm_num) _
      _ ≤ 4*b^6 := by linarith [one_le_pow₀ (n := 6) (show 1 ≤ b by linarith)]
      _ ≤ _ := by gcongr
  calc
    _ ≤ b * (1 + Real.log ((2:ℝ)^d + 1)) * (d*b) := by gcongr
    _ ≤ b * (b*b^6) * (b^6*b) := by gcongr
    _ = _ := by ring

/-- Extraction from symmetric readings indexed by a sufficiently large *finite*
color set (so one can symmetrize over a finite group). The number of pairs
is `2^d`; the cube has dimension `d` or `2^d`. The output scale `n` can depend
on the input family; no tag accuracy depending on `d` is required. -/
public theorem cubes (R : Reservoir T l W) (C : ℝ) (D n₀ : ℕ) :
    ∃ d : ℕ, ∀ q : Seminorm ℝ (Bits d → E), Family T W C q →
      ∃ n, n₀ ≤ n ∧ HasCube T l W q D n := by
  let B := ((2:ℝ)^(D+1))^15
  have hB : 1 < B := by
    exact one_lt_pow₀ (one_lt_pow₀ (by norm_num) (by omega)) (by decide)
  obtain ⟨A,hA⟩ := adaptive R hB n₀
  obtain ⟨t,ht⟩ := exists_nat_gt (max A (max C 32))
  rcases max_le_iff.mp ht.le with ⟨hta,h⟩
  rcases max_le_iff.mp h with ⟨htc,ht0⟩
  refine ⟨t^6,fun q hq => ?_⟩
  have large (x) (hx : x ∈ W) : A ≤ profile q weight x :=
    hta.trans ((show (t:ℝ) ≤ (↑(t^6):ℝ) from by
      push_cast
      exact le_self_pow₀ (by linarith) (by decide)).trans (hq.lower hx))
  obtain ⟨n,hn,y,hy,hsize,lip⟩ := hA _ (hq.cont weight) (hq.isom weight) large
  have hp : 0 < profile q weight y := (pow_pos (by linarith) _).trans_le hsize
  refine ⟨n,hn,?_⟩
  rcases le_total ((2:ℝ)^(D*n)) t with h|h
  · refine walshCube hq hy hp lip ?_
    push_cast
    exact small_bound _ _ ht0 (by positivity) h
  · refine directCube hq hy hp lip ?_
    refine (big_bound _ _ _ (by linarith) (by push_cast; gcongr) (htc.trans h)).trans ?_
    refine le_trans ?_ hsize
    dsimp [B]
    simp only [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract

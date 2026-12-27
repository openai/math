module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Laurent.Laurent
public import Mathlib.RingTheory.Binomial

/-!
# More Laurent calculus, for arithmetic radius bounds

* Convolution and composition coefficients of meromorphic germs.
* Euler–Hasse operators on meromorphic germs, with product rule.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius
open Laurent Filter Topology

variable {f g u : ℂ → ℂ} {k l m n : ℤ} {q : ℕ}

lemma coeff_ext (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0)
    (h : ∀ n, coeff n f = coeff n g) : f =ᶠ[𝓝[≠] 0] g := by
  by_contra hn
  obtain ⟨n, _, _, he, _, hv⟩ := leading (hf.sub hg) fun hh =>
    hn (hh.mono fun z hz => sub_eq_zero.mp hz)
  exact he (by rw [←hv, map_sub, h, sub_self])

lemma conv (hf : Starts l f) (hg : Starts m g) (n : ℤ) :
    coeff n (f*g) = ∑ i ∈ Finset.Icc m (n-l), coeff (n-i) f * coeff i g := by
  rw [Starts.convolve (ι := {i // i ∈ Finset.Icc m (n-l)}) Subtype.val_injective hf hg n
      (fun i hi hk => ⟨⟨i, Finset.mem_Icc.mpr ⟨hi,hk⟩⟩, rfl⟩)]
  symm; exact Finset.sum_subtype _ (fun _ => Iff.rfl) _

lemma conv_edge (hf : Starts l f) (hg : Starts m g) :
    coeff (l+m) (f*g) = coeff l f * coeff m g := by
  simp [conv hf hg]

lemma tends_unit (hq : 0 < q) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) :
    Tendsto (fun z => z^q * u z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa [zero_pow hq.ne'] using!
      ((continuousAt_id (x := (0:ℂ))).pow q).mul hu.continuousAt
      |>.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin,
      (hu.continuousAt.eventually_ne hu0).filter_mono nhdsWithin_le_nhds] with z hz h
    exact mul_ne_zero (pow_ne_zero _ hz) h

lemma starts_unit (hf : Starts m f) (hq : 0 < q)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) :
    Starts (q*m) (fun z => f (z^q * u z)) := by
  obtain ⟨g,hg,h⟩ := hf
  refine ⟨fun z => (u z)^m * g (z^q * u z), ?_, ?_⟩
  · refine (hu.zpow hu0).mul (AnalyticAt.comp ?_ ((analyticAt_id.pow q).mul hu))
    simpa [zero_pow hq.ne']
  · filter_upwards [(tends_unit hq hu hu0).eventually h] with z hz
    rw [hz, mul_zpow, zpow_mul, zpow_natCast, mul_assoc]

lemma coeff_unit (hf : Starts m f) (hq : 0 < q)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) (n : ℤ) :
    coeff n (fun z => f (z^q * u z)) =
      ∑ j ∈ Finset.Icc m (n / q), coeff (n - q*j) (fun z => (u z)^j) * coeff j f := by
  let I := Finset.Icc m (n / q)
  let p := poly (fun j : I => (j : ℤ)) fun j => coeff j f
  have ht : Starts (n/q+1) (f-p) := hf.tail Subtype.val_injective
    fun j hj hj' => ⟨⟨j,Finset.mem_Icc.mpr ⟨hj,by omega⟩⟩,rfl⟩
  have E : coeff n (fun z => f (z^q * u z)) = coeff n (fun z => p (z^q * u z)) :=
    Starts.coeff_ext (starts_unit ht hq hu hu0) (by
      rw [mul_comm]; exact Int.lt_ediv_add_one_mul_self _ (by omega))
  rw [E]
  unfold p poly
  rw [coeff_fun_sum, Finset.sum_subtype I (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coeff_shift, ← coeff_mul_const]
  simp_rw [mul_zpow, zpow_mul, zpow_natCast]

lemma mero_unit (hf : MeromorphicAt f 0) (hq : 0 < q) (hu : AnalyticAt ℂ u 0) :
    MeromorphicAt (fun z => f (z^q * u z)) 0 :=
  MeromorphicAt.comp_analyticAt (by simpa [zero_pow hq.ne']) ((analyticAt_id.pow q).mul hu)

lemma coeff_scale (hf : MeromorphicAt f 0) {r : ℂ} (hr : r ≠ 0) (n : ℤ) :
    coeff n (fun z => f (z*r)) = r^n * coeff n f := by
  obtain ⟨m,hf⟩ := meromorphicAt_iff.mp hf
  have h := coeff_unit hf Nat.one_pos (u := fun _ => r) analyticAt_const hr n
  simp only [pow_one, Nat.cast_one, Int.ediv_one, one_mul, coeff_const] at h
  rw [h, Finset.sum_eq_single n]
  · simp
  · intro j _ hn; rw [_root_.ite_eq_right (by omega), zero_mul]
  · intro hn; simp at hn; rw [hf.coeff_eq_zero hn, mul_zero]

lemma mero_pow (hf : MeromorphicAt f 0) (hq : 0 < q) :
    MeromorphicAt (fun z => f (z^q)) 0 := by
  simpa using mero_unit hf hq (u := fun _ => 1) analyticAt_const

lemma coeff_pow (hf : MeromorphicAt f 0) (hq : 0 < q) (n : ℤ) :
    coeff n (fun z => f (z^q)) = if (q:ℤ) ∣ n then coeff (n / q) f else 0 := by
  obtain ⟨m,hf⟩ := meromorphicAt_iff.mp hf
  have h := coeff_unit hf hq (u := fun _ => 1) analyticAt_const one_ne_zero n
  simp only [mul_one, one_zpow, coeff_const] at h
  rw [h, Finset.sum_eq_single (n / q)]
  · split
    · rename_i he; rw [_root_.ite_eq_left ⟨_, sub_eq_zero.mp he⟩, one_mul]
    · rename_i he; rw [zero_mul, _root_.ite_eq_right (fun h => he (sub_eq_zero.mpr (Int.mul_ediv_cancel' h).symm))]
  · intro j _ hj
    rw [_root_.ite_eq_right, zero_mul]
    intro e; apply hj; rw [sub_eq_zero.mp e, Int.mul_ediv_cancel_left _ (by omega)]
  · intro hn; simp at hn; simp [hf.coeff_eq_zero hn]

/-- Multiply by z^m. -/
def shift (m : ℤ) (f : ℂ → ℂ) (z : ℂ) := z^m * f z

lemma coeff_shift' (n m : ℤ) (f : ℂ → ℂ) :
    coeff n (shift m f) = coeff (n-m) f := coeff_shift ..

lemma mero_shift (hf : MeromorphicAt f 0) (m : ℤ) : MeromorphicAt (shift m f) 0 :=
  (starts_zpow m).meromorphicAt.mul hf

lemma starts_shift (hf : Starts l f) (m : ℤ) : Starts (m+l) (shift m f) :=
  (starts_zpow m).mul hf

lemma shift_mul (m : ℤ) (f g : ℂ → ℂ) : shift m (f*g) = shift m f * g := by
  ext; simp [shift, mul_assoc]

lemma mul_shift (m : ℤ) (f g : ℂ → ℂ) : f * shift m g = shift m (f*g) := by
  rw [mul_comm, ← shift_mul, mul_comm]

lemma shift_cancel (m : ℤ) (f : ℂ → ℂ) : shift m (shift (-m) f) =ᶠ[𝓝[≠] 0] f := by
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rw [shift, shift, ← mul_assoc, ← zpow_add₀ hz, add_neg_cancel, zpow_zero, one_mul]

def euler (f : ℂ → ℂ) := shift 1 (deriv f)

lemma coeff_euler (hf : MeromorphicAt f 0) (n : ℤ) :
    coeff n (euler f) = n * coeff n f := by
  simp [euler, coeff_shift', coeff_deriv hf]

lemma choose_next (x : ℂ) (j : ℕ) :
    ((j:ℂ) + 1) * Ring.choose x (j+1) = Ring.choose x j * (x-j) := by
  simpa [nsmul_eq_mul] using Ring.choose_smul_choose x (Nat.le_succ j)

/-- Euler–Hasse operators in ramification q, i.e. `choose(euler/q,j)`. -/
def H (q : ℕ) : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, f => f
  | j+1, f => ((j:ℂ)+1)⁻¹ • ((q:ℂ)⁻¹ • euler (H q j f) - (j:ℂ) • H q j f)

lemma H_zero (q : ℕ) (f : ℂ → ℂ) : H q 0 f = f := rfl

lemma mero_H (hf : MeromorphicAt f 0) (q j : ℕ) : MeromorphicAt (H q j f) 0 := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    exact (((mero_shift ih.deriv 1).const_smul _).sub (ih.const_smul _)).const_smul _

lemma coeff_H (hf : MeromorphicAt f 0) (q j : ℕ) (n : ℤ) :
    coeff n (H q j f) = Ring.choose ((n:ℂ)/q) j * coeff n f := by
  induction j with
  | zero => simp [H_zero]
  | succ j ih =>
    rw [H, map_smul, map_sub, map_smul, map_smul, coeff_euler (mero_H hf ..), ih]
    simp only [smul_eq_mul]
    rw [inv_mul_eq_iff_eq_mul₀ (Nat.cast_add_one_ne_zero _), ← mul_assoc ((j:ℂ)+1), choose_next]
    ring

lemma starts_H (hf : Starts l f) (q j : ℕ) : Starts l (H q j f) :=
  starts_iff.mpr ⟨mero_H hf.meromorphicAt .., fun n hn => by
    rw [coeff_H hf.meromorphicAt, hf.coeff_eq_zero hn, mul_zero]⟩

lemma H_mul (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0) (q j : ℕ) :
    H q j (f*g) =ᶠ[𝓝[≠] 0]
      ∑ p ∈ Finset.antidiagonal j, H q p.1 f * H q p.2 g := by
  refine coeff_ext (mero_H (hf.mul hg) ..) ?_ fun n => ?_
  · exact MeromorphicAt.sum fun _ _ => (mero_H hf ..).mul (mero_H hg ..)
  obtain ⟨l,hf'⟩ := meromorphicAt_iff.mp hf
  obtain ⟨m,hg'⟩ := meromorphicAt_iff.mp hg
  rw [coeff_H (hf.mul hg), conv hf' hg', Finset.mul_sum, map_sum]
  simp_rw [conv (starts_H hf' _ _) (starts_H hg' _ _), coeff_H hf, coeff_H hg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have E : (n:ℂ) / q = ((n-i:ℤ):ℂ) / q + (i:ℂ) / q := by push_cast; ring
  rw [E, Ring.add_choose_eq _ (Commute.all ..), Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma H_lincomb {ι : Type*} (s : Finset ι) (a : ι → ℂ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, MeromorphicAt (f i) 0) (q j : ℕ) :
    H q j (∑ i ∈ s, a i • f i) =ᶠ[𝓝[≠] 0] ∑ i ∈ s, a i • H q j (f i) := by
  have hm := MeromorphicAt.sum fun i hi => (hf i hi).const_smul (a i)
  refine coeff_ext (mero_H hm ..)
    (MeromorphicAt.sum fun i hi => (mero_H (hf i hi) ..).const_smul _) fun n => ?_
  rw [coeff_H hm, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, map_smul, coeff_H (hf i hi)]
  simp only [smul_eq_mul]
  ring

private lemma cross (x y a b : ℂ) (h : x = a + b*y) (j i : ℕ) :
    Ring.choose x (j+1) * Ring.choose y i =
    Ring.choose x j *
      ((((j:ℂ)+1)⁻¹ * (a + b*i - j)) * Ring.choose y i +
       (((j:ℂ)+1)⁻¹ * b * (i+1)) * Ring.choose y (i+1)) := by
  rw [mul_assoc (_ * b), choose_next y]
  rw [← inv_mul_cancel_left₀ (Nat.cast_add_one_ne_zero j) (Ring.choose x (j+1)), choose_next x]
  subst x
  ring

/-- Recurrence to change Euler–Hasse scale from e to q and shift. -/
lemma H_cross (hf : MeromorphicAt f 0) {e : ℕ} (he : 0 < e) (q : ℕ) (m : ℤ) (j i : ℕ) :
    ∃ c d : ℂ, H q (j+1) (shift m (H e i f)) =ᶠ[𝓝[≠] 0]
      c • H q j (shift m (H e i f)) + d • H q j (shift m (H e (i+1) f)) := by
  let a : ℂ := (m:ℂ)/q
  let b : ℂ := (e:ℂ)/q
  refine ⟨((j:ℂ)+1)⁻¹ * (a + b*i - j), ((j:ℂ)+1)⁻¹ * b * (i+1), ?_⟩
  have h := fun (i : ℕ) => mero_shift (mero_H hf e i) m
  refine coeff_ext (mero_H (h _) ..)
    (((mero_H (h _) ..).const_smul _).add ((mero_H (h _) ..).const_smul _)) fun n => ?_
  simp only [map_add, map_smul, coeff_H (h _), coeff_shift', coeff_H hf, smul_eq_mul]
  have E : (n:ℂ)/q = a + b*(((n-m:ℤ):ℂ)/e) := by
    unfold a b
    push_cast
    rw [div_mul_div_comm, mul_comm _ (e:ℂ), mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr he.ne')]
    ring
  rw [← mul_assoc, cross _ _ _ _ E]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius

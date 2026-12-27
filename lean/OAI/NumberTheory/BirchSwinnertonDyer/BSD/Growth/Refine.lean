module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Two refinements of a submultiplicative gauge

For submultiplicative functions, compare the work of Bosch, Güntzer & Remmert,
Jiang and Kedlaya. Here the refinements are in multiplicative units.
Saturation is by the powers of a single element at a time.

* `root`: infimum and limit of power roots. Controlled by
  uniform geometric bounds (`root_growth`). Preserves triangle
  constants against products: `root_triangle` pays for one factor
  at a time, via induction with two auxiliary exponents; this
  implements the binary expansion without forming the words.
* `sat`: infimum and limit after multiplying by powers of an
  element and dividing out the prescribed powers of its value.
  To use as refinement we want a positive value and power homogeneity
  there; submultiplicativity after saturation uses twice as many
  factors of that element.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Growth

open Filter Set Real
open scoped Topology

variable {M : Type*} [CommMonoid M]

structure Scale (q : M → ℝ) : Prop where
  nonneg (x) : 0 ≤ q x
  one : q 1 = 1
  mul (x y) : q (x*y) ≤ q x * q y

def root (q : M → ℝ) (x : M) :=
  sInf ((fun n : ℕ => q (x^n) ^ (n:ℝ)⁻¹) '' Ioi 0)

def sat (q : M → ℝ) (u x : M) :=
  ⨅ n : ℕ, q (x * u^n) / q u ^ n

namespace Scale

variable {q : M → ℝ} (h : Scale q) {x y z u : M} {a b : ℝ}
include h

theorem pow (x) (n : ℕ) : q (x^n) ≤ q x ^ n := by
  induction n with
  | zero => simp [h.one]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (h.mul ..).trans (mul_le_mul_of_nonneg_right ih (h.nonneg x))

private theorem root_nn : (fun n : ℕ => q (x^n) ^ (n:ℝ)⁻¹) '' Ioi 0 ⊆ Ici 0 := by
  rintro _ ⟨n,_,rfl⟩
  exact rpow_nonneg (h.nonneg _) _

theorem root_inf {n : ℕ} (hn : 0 < n) : root q x ≤ q (x^n) ^ (n:ℝ)⁻¹ :=
  csInf_le ⟨0,h.root_nn⟩ ⟨n,hn,rfl⟩

theorem root_nonneg : 0 ≤ root q x :=
  le_csInf (nonempty_Ioi.image _) h.root_nn

theorem root_le : root q ≤ q := fun _ => by simpa using h.root_inf (n:=1) zero_lt_one

theorem root_growth (ha : root q x < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, q (x^n) ≤ C * a^n := by
  have ah := h.root_nonneg.trans_lt ha
  unfold Growth.root at ha
  obtain ⟨_,⟨n,hn,rfl⟩,k⟩ := exists_lt_of_csInf_lt (nonempty_Ioi.image _) ha
  change 0 < n at hn
  have hx := pow_le_pow_left₀ (rpow_nonneg (h.nonneg _) _) k.le n
  rw [rpow_inv_natCast_pow (h.nonneg _) hn.ne'] at hx
  obtain ⟨C,hC⟩ := (finite_range (fun i : Fin n => q (x^i.val) / a^i.val)).bddAbove
  have hs (i : ℕ) (hi : i < n) : q (x^i) ≤ C * a^i :=
    (div_le_iff₀ (pow_pos ah i)).mp (hC ⟨⟨i,hi⟩,rfl⟩)
  have hc : 0 < C := zero_lt_one.trans_le (by simpa [h.one] using hs 0 hn)
  refine ⟨C,hc,fun m => ?_⟩
  rw [← Nat.mod_add_div m n,pow_add,pow_add,pow_mul,pow_mul, ← mul_assoc]
  exact (h.mul ..).trans (mul_le_mul (hs _ (Nat.mod_lt m hn))
    ((h.pow ..).trans (pow_le_pow_left₀ (h.nonneg _) hx _))
    (h.nonneg _) (by positivity))

private theorem upper {C : ℝ} (hC : 0 < C) (ha : 0 ≤ a)
    (bound : ∀ n : ℕ, q (x^n) ≤ C * a^n) (hb : a < b) :
    ∀ᶠ n : ℕ in atTop, q (x^n) ^ (n:ℝ)⁻¹ < b := by
  have hc : Tendsto (fun n : ℕ => C ^ (n:ℝ)⁻¹ * a) atTop (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x:=C)).rpow tendsto_natCast_atTop_atTop.inv_tendsto_atTop
      (.inl hC.ne')).mul_const a
  filter_upwards [hc.eventually (gt_mem_nhds hb), eventually_gt_atTop 0] with n hn hpos
  have k := rpow_le_rpow (h.nonneg _) (bound n) (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [mul_rpow hC.le (by positivity),pow_rpow_inv_natCast ha hpos.ne'] at k
  exact k.trans_lt hn

theorem tendstoRoot (x) :
    Tendsto (fun n : ℕ => q (x^n) ^ (n:ℝ)⁻¹) atTop (𝓝 (root q x)) := by
  refine tendsto_order.mpr
    ⟨fun _ ha => (eventually_gt_atTop 0).mono fun _ hn => ha.trans_le (h.root_inf hn), ?_⟩
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨C,hC,hx⟩ := h.root_growth ha
  exact h.upper hC (h.root_nonneg.trans ha.le) hx hab

theorem le_root (ha : 0 ≤ a) (bound : ∀ n : ℕ, a^n ≤ q (x^n)) :
    a ≤ root q x :=
  ge_of_tendsto (h.tendstoRoot x) ((eventually_gt_atTop 0).mono fun n hn =>
    (pow_rpow_inv_natCast ha hn.ne').symm.trans_le (rpow_le_rpow
      (pow_nonneg ha n) (bound n) (by positivity)))

theorem root_constant (eq : ∀ n : ℕ, q (x^n) = a^n) : root q x = a :=
  have e : q x = a := by simpa using eq 1
  (h.root_le x |>.trans_eq e).antisymm (h.le_root ((h.nonneg _).trans_eq e) fun n => (eq n).ge)

theorem root_scale : Scale (root q) where
  nonneg _ := h.root_nonneg
  one := h.root_constant (by simp [h.one])
  mul x y := le_of_tendsto_of_tendsto' (h.tendstoRoot _) ((h.tendstoRoot x).mul (h.tendstoRoot y))
    (fun _ => by
      rw [← mul_rpow (h.nonneg _) (h.nonneg _),mul_pow]
      exact rpow_le_rpow (h.nonneg _) (h.mul ..) (by positivity))

theorem root_pow (x) (k : ℕ) : root q (x^k) = root q x ^ k :=
  (h.root_scale.pow ..).antisymm (h.le_root (pow_nonneg h.root_nonneg _)
    fun n => by
      rw [← pow_mul, ← pow_mul]
      rcases Nat.eq_zero_or_pos (k*n) with e|e
      · rw [e,pow_zero,pow_zero,h.one]
      · exact (pow_le_pow_left₀ h.root_nonneg (h.root_inf e) _).trans_eq
          (rpow_inv_natCast_pow (h.nonneg _) e.ne'))

theorem root_mono (bound : ∀ n : ℕ, q (x^n) ≤ q (y^n)) :
    root q x ≤ root q y := by
  exact le_of_tendsto_of_tendsto' (h.tendstoRoot x) (h.tendstoRoot y) (fun _ =>
    rpow_le_rpow (h.nonneg _) (bound _) (by positivity))

theorem root_triangle (f : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry f))
    (step : ∀ {a b a' b'}, 0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' → f a b ≤ f a' b')
    (hom : ∀ {c}, 0 ≤ c → ∀ a b, f (c*a) (c*b) = c * f a b)
    (cost : ∀ i j n : ℕ, let w := x^i * y^j * z^n; q (z*w) ≤ f (q (x*w)) (q (y*w))) :
    root q z ≤ f (root q x) (root q y) := by
  have sub (a b : ℝ) (ha : root q x < a) (hb : root q y < b) : root q z ≤ f a b := by
    obtain ⟨A,hA,hx⟩ := h.root_growth ha
    obtain ⟨B,hB,hy⟩ := h.root_growth hb
    have hn := h.root_nonneg.trans_lt ha
    have hm := h.root_nonneg.trans_lt hb
    have hf : 0 ≤ f a b := by
      simpa using (hom (c:=0) le_rfl a b).symm.trans_le (step (by positivity)
        (by positivity) (show 0*a ≤ a by simp [hn.le]) (show 0*b ≤ b by simp [hm.le]))
    have all (n i j : ℕ) : q (x^i * y^j * z^n) ≤ A*B * (a^i * b^j) * (f a b)^n := by
      induction n generalizing i j with
      | zero =>
        simp only [pow_zero,mul_one,mul_mul_mul_comm A B]
        exact (h.mul ..).trans (mul_le_mul (hx i) (hy j) (h.nonneg _) (by positivity))
      | succ n ih =>
        rw [pow_succ' z, mul_left_comm _ z, pow_succ, ← mul_assoc _ _ (f a b), ← hom (by positivity)]
        refine (cost i j n).trans (step (h.nonneg _) (h.nonneg _) ?_ ?_)
        · rw [← mul_assoc, ← mul_assoc x, ← pow_succ']
          exact (ih _ _).trans_eq (by ring)
        · rw [← mul_assoc, mul_left_comm y, ← pow_succ']
          exact (ih _ _).trans_eq (by ring)
    by_contra! k
    obtain ⟨n,hpos,l⟩ := ((eventually_gt_atTop 0).and
      (h.upper (mul_pos hA hB) hf (fun n => by simpa using all n 0 0) k)).exists
    exact l.not_ge (h.root_inf hpos)
  have hs : Ioi (root q x) ×ˢ Ioi (root q y) ⊆ {p | root q z ≤ f p.1 p.2} :=
    fun p hp => sub p.1 p.2 hp.1 hp.2
  exact closure_minimal hs (isClosed_le continuous_const hc)
    (show (root q x, root q y) ∈ _ by rw [closure_prod_eq]; simp)

theorem root_add (cost : ∀ w, q (z*w) ≤ q (x*w) + q (y*w)) :
    root q z ≤ root q x + root q y :=
  h.root_triangle (· + ·) (continuous_fst.add continuous_snd)
    (fun _ _ => add_le_add) (fun _ _ _ => (mul_add ..).symm) (fun _ _ _ => cost _)

theorem root_max {K : ℝ} (hK : 0 ≤ K)
    (cost : ∀ w, q (z*w) ≤ K * max (q (x*w)) (q (y*w))) :
    root q z ≤ K * max (root q x) (root q y) := by
  refine h.root_triangle (fun a b => K * max a b)
    (continuous_const.mul (continuous_fst.max continuous_snd))
    (fun _ _ ha hb => mul_le_mul_of_nonneg_left (max_le_max ha hb) hK)
    (fun {_} hc _ _ => ?_) (fun _ _ _ => cost _)
  rw [← mul_max_of_nonneg _ _ hc,mul_left_comm]

variable (hu : 0 < q u)
include hu

private theorem sat_lb (x) :
    0 ∈ lowerBounds (range (fun n : ℕ => q (x*u^n) / q u ^ n)) := by
  rintro _ ⟨_,rfl⟩; exact div_nonneg (h.nonneg _) (by positivity)

theorem sat_inf (x) (n : ℕ) : sat q u x ≤ q (x*u^n) / q u ^ n :=
  ciInf_le ⟨0,h.sat_lb hu x⟩ n

theorem sat_le : sat q u ≤ q := fun x => by simpa using h.sat_inf hu x 0

theorem sat_step (x) : sat q u x * q u ≤ q (x*u) := by
  rw [← le_div_iff₀ hu]
  simpa using h.sat_inf hu x 1

theorem tendstoSat (x) :
    Tendsto (fun n : ℕ => q (x*u^n) / q u ^ n) atTop (𝓝 (sat q u x)) := by
  refine tendsto_atTop_ciInf (antitone_nat_of_succ_le ?_) ⟨0,h.sat_lb hu x⟩
  intro n
  rw [pow_succ,pow_succ, ← mul_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination q u ^ n * h.mul (x*u^n) u

theorem sat_lower (bound : ∀ n : ℕ, a * q u ^ n ≤ q (x*u^n)) :
    a ≤ sat q u x :=
  ge_of_tendsto' (h.tendstoSat hu x) fun n =>
    (le_div_iff₀ (pow_pos hu n)).mpr (bound n)

theorem sat_constant (eq : ∀ n : ℕ, q (x*u^n) = a * q u ^ n) :
    sat q u x = a :=
  le_antisymm ((h.sat_le hu x).trans_eq (by simpa using eq 0))
    (h.sat_lower hu fun n => (eq n).ge)

theorem sat_scale (hom : ∀ n : ℕ, q (u^n) = q u ^ n) :
    Scale (sat q u) where
  nonneg x := h.sat_lower hu fun n => by simpa using h.nonneg (x*u^n)
  one := h.sat_constant hu (by simp [hom])
  mul x y := by
    refine ge_of_tendsto' ((h.tendstoSat hu x).mul (h.tendstoSat hu y)) fun n => ?_
    apply (h.sat_inf hu _ (n+n)).trans
    rw [pow_add,pow_add,mul_mul_mul_comm x, div_mul_div_comm]
    exact div_le_div_of_nonneg_right (h.mul ..) (by positivity)

theorem sat_mono (bound : ∀ n : ℕ, q (x*u^n) ≤ q (y*u^n)) :
    sat q u x ≤ sat q u y :=
  le_of_tendsto_of_tendsto' (h.tendstoSat hu x) (h.tendstoSat hu y)
    (fun _ => div_le_div_of_nonneg_right (bound _) (by positivity))

theorem sat_add (cost : ∀ w, q (z*w) ≤ q (x*w) + q (y*w)) :
    sat q u z ≤ sat q u x + sat q u y :=
  le_of_tendsto_of_tendsto' (h.tendstoSat hu z) ((h.tendstoSat hu x).add (h.tendstoSat hu y))
    (fun _ => by rw [← add_div]; exact div_le_div_of_nonneg_right (cost _) (by positivity))

theorem sat_max {K : ℝ} (cost : ∀ w, q (z*w) ≤ K * max (q (x*w)) (q (y*w))) :
    sat q u z ≤ K * max (sat q u x) (sat q u y) := by
  refine le_of_tendsto_of_tendsto' (h.tendstoSat hu z)
    (((h.tendstoSat hu x).max (h.tendstoSat hu y)).const_mul _) (fun _ => ?_)
  rw [max_div_div_right (by positivity), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (cost _) (by positivity)

end Scale
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Growth

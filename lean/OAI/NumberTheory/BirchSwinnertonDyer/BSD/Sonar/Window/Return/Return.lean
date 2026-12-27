module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Shoal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Coffer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Phase


set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Return

open BSDSpec.Sonar Cut Real Filter
open scoped Topology

/-! ## Pigeonhole for finitely many phases -/

private theorem phases {ι : Type} [Fintype ι] (t : ι → ℝ)
    {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    ∃ L : ℝ, a ≤ L ∧ L ≤ a * ((2*m+1 : ℝ)^2)^Fintype.card ι ∧
      ∀ i, ‖coord (t i) (phase L) - 1‖ ≤ 2 / m := by
  let N := 2*m+1
  have mp : 0 < (m:ℝ) := by positivity
  let pack (x : ℝ) (hx : |x| ≤ 1) : Fin N :=
    ⟨⌊(x+1)*m⌋₊, by
      obtain ⟨_, _⟩ := abs_le.mp hx
      rw [Nat.floor_lt (by nlinarith)]
      dsimp [N]
      push_cast
      nlinarith⟩
  have near (x y : ℝ) (hx hy) (e : pack x hx = pack y hy) : |x-y| ≤ 1/m := by
    have f := congrArg (fun j : Fin N => (j.val:ℝ)) e
    dsimp [pack] at f
    have b (z : ℝ) (hz : |z| ≤ 1) :=
      And.intro (Nat.lt_floor_add_one ((z+1)*m))
        (Nat.floor_le (show 0 ≤ (z+1)*m by nlinarith [(abs_le.mp hz).1]))
    rw [le_div_iff₀ mp, ← abs_of_pos mp, ← abs_mul, abs_le]
    constructor <;> linarith [b x hx, b y hy]
  let p := (N^2)^Fintype.card ι
  let x (j : Fin (p+1)) (i) := coord (t i) (phase (a*j.val))
  have unit (j i) : ‖x j i‖ ≤ 1 := by simp [x]
  have ur (j i) := (Complex.abs_re_le_norm _).trans (unit j i)
  have ui (j i) := (Complex.abs_im_le_norm _).trans (unit j i)
  classical
  let f (j) (i) := (pack _ (ur j i), pack _ (ui j i))
  obtain ⟨j,k,hjk,e⟩ : ∃ j k, j < k ∧ f j = f k := by
    obtain ⟨j,k,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
      simp [p, sq])
    exact h.lt_or_gt.elim (fun hj => ⟨j,k,hj,e⟩) (fun hk => ⟨k,j,hk,e.symm⟩)
  let L := a*(k.val - (j.val:ℝ))
  refine ⟨L, ?_, ?_, fun i => ?_⟩
  · apply le_mul_of_one_le_right ha.le
    rw [le_sub_iff_add_le']
    exact_mod_cast (show j.val+1 ≤ k.val from hjk)
  · apply mul_le_mul_of_nonneg_left _ ha.le
    have kp : k.val ≤ p := Nat.lt_succ_iff.mp k.isLt
    exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast kp)
  have r : x k i = coord (t i) (phase L) * x j i := by
    unfold x
    rw [← coord_mul, ← phase_add, show L + a * j.val = a * k.val by unfold L; ring]
  rw [← mul_one ‖_ - _‖, ← show ‖x j i‖ = 1 from norm_coord _ _, ← norm_mul,
    sub_mul, one_mul, ← r]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  obtain ⟨r', u⟩ := Prod.mk.inj (congrFun e.symm i)
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add (near _ _ (ur k i) (ur j i) r') (near _ _ (ui k i) (ui j i) u)).trans
    (by rw [← add_div]; norm_num)

/-! ## Controlling the return time -/

private lemma absorb (D : ℝ) {v : ℝ} (hv : 1 < v) :
    ∀ᶠ x in atTop, D*x^4*exp x ≤ exp (v*x) := by
  have g := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr hv))).const_mul D
  rw [mul_zero] at g
  have pos : 0 < (v-1)^4 := by positivity
  filter_upwards [g.eventually (ge_mem_nhds pos)] with x hx
  change D*(((v-1)*x)^4*exp (-((v-1)*x))) ≤ (v-1)^4 at hx
  rw [show -((v-1)*x)=x - v*x by ring, exp_sub] at hx
  have := sub_pos.mpr hv
  field_simp at hx
  exact hx

private lemma max_time (C : ℝ) {v : ℝ} (hv : 1 < v) :
    ∀ᶠ x in (atTop : Filter ℝ), ∀ a : ℝ, 0 < a → a ≤ exp x → ∀ (k : ℕ), (k:ℝ) ≤ C*x*exp x →
      log (2*(a*((2*x^3+1)^2)^k)) ≤ exp (v*x) := by
  filter_upwards [absorb (2+4*C) hv, eventually_ge_atTop 1] with x hx xp a ha ax k hk
  have u : log (2*a) ≤ 2*x^4*exp x := by
    calc
      _ ≤ 2*a := log_le_self (by positivity)
      _ ≤ _ := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ xp)
  have w : log ((2*x^3+1)^2) ≤ 4*x^3 := by
    rw [log_pow]; push_cast
    linarith [log_le_sub_one_of_pos (show 0 < 2*x^3+1 by positivity)]
  rw [← mul_assoc, log_mul (by positivity) (by positivity), log_pow]
  refine (add_le_add u (mul_le_mul_of_nonneg_left w (by positivity))).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (by positivity))).trans ?_)
  exact le_trans (le_of_eq (by ring)) hx

/-! ## Returns of the finite sum -/

variable {m : ℂ → ℝ} {δ : ℝ} (h : Shoal m δ)

/-- The axis sum out to shell n (exclusive). -/
@[expose] def truncated (n : ℕ) (y : ℝ) : ℂ :=
  ∑ z ∈ h.through n, crest m z (phase y)

/-- At large cutoff exp(n), find a return preserving the truncated sum
up to an O(1/n) error, with log-log of the return time at most v n. -/
theorem recurrent (k : Taut m δ) (hint : ∀ z : ℂ, z.re = 0 → m z ≠ 0 → 1 ≤ |m z|)
    {v : ℝ} (hv : 1 < v) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 < a → a ≤ exp n → ∃ L : ℝ, a ≤ L ∧
      log (2*L) ≤ exp (v*n) ∧
      ∀ y, ‖truncated h n (y+L) - truncated h n y‖ ≤ D / n := by
  obtain ⟨C, _, hc⟩ := h.low (a := 1) k one_pos
  obtain ⟨K,hK,hk⟩ := h.slab_total (a := 1) k one_pos
  refine ⟨2*C, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (max_time (2*K) hv)] with n n1 nt a ha ax
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast n1
  let s := (h.through n).filter (fun z => z.re = 0 ∧ z ≠ 0)
  have size (z) (hz : z ∈ h.through n) : ‖z‖ ≤ exp n := by
    apply (norm_lt_exp_shell z).le.trans
    rw [exp_le_exp]
    exact_mod_cast (show shell z + 1 ≤ n from (h.mem_through.mp hz).1)
  have mass : ∑ z ∈ h.through n, Cut.weight m 1 z ≤ C*(n:ℝ)^2 := by
    simpa using hc (exp n) (by linarith [add_one_le_exp (n:ℝ)]) (h.through n)
      (fun z hz => (Complex.abs_im_le_norm z).trans (size z hz))
  have count : (Fintype.card ↥s : ℝ) ≤ (2*K)*n*exp n := by
    let u (j : ℕ) := 2*K*n*exp j
    calc
      _ = ∑ _z ∈ s, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ Finset.range n, (u (j+1)-u j) := by
        refine group_bound (g := shell) (fun z hz => Finset.mem_range.mpr
          (h.mem_through.mp (Finset.mem_filter.mp hz).1).1) (fun j hj t ht => ?_)
        have le := hk j t (fun z hz => (ht z hz).2 ▸ slab_shell z)
        calc
          _ ≤ ∑ z ∈ t, Cut.weight m 1 z * exp (j+1) := by
            apply Finset.sum_le_sum; intro z hz
            obtain ⟨zt,zr,z0⟩ := Finset.mem_filter.mp (ht z hz).1
            rw [← (ht z hz).2]
            apply le_trans _ (mul_le_mul_of_nonneg_left (norm_lt_exp_shell z).le weight_nonneg)
            simpa [Cut.weight, zr, z0] using hint z zr (h.mem_through.mp zt).2
          _ ≤ K*n*exp (j+1) := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right (le.trans ?_) (exp_pos _).le
            gcongr
            exact_mod_cast (show j+1 ≤ n from Finset.mem_range.mp hj)
          _ ≤ _ := by
            unfold u
            push_cast; rw [exp_add]
            nlinarith only [add_one_le_exp 1, show 0 ≤ K*n*exp j from by positivity]
      _ ≤ _ := by
        rw [Finset.sum_range_sub]
        exact sub_le_self _ (by unfold u; positivity)
  obtain ⟨L, lo, hi, near⟩ := phases (fun z : ↥s => z.val.im) ha (m := n^3) (by positivity)
  push_cast at hi near
  refine ⟨L, lo, (log_le_log (by linarith) (mul_le_mul_of_nonneg_left hi (by norm_num))).trans
    (nt a ha ax _ count), fun y => ?_⟩
  unfold truncated
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ h.through n, Cut.weight m 1 z * (2 / (n:ℝ)^3) := by
      apply norm_sum_le_of_le
      intro z hz
      by_cases zr : z.re = 0
      · by_cases z0 : z = 0
        · simp [z0, crest, Cut.weight]
        rw [crest, crest, _root_.ite_eq_left zr, _root_.ite_eq_left zr, phase_add, coord_mul, ← mul_sub,
          ← mul_sub_one, norm_mul, norm_mul, norm_coord, one_mul, Cut.weight,
          zr, mul_zero, exp_zero, mul_one]
        exact mul_le_mul_of_nonneg_left
          (near ⟨z, Finset.mem_filter.mpr ⟨hz,zr,z0⟩⟩) (norm_nonneg _)
      · rw [crest, crest, _root_.ite_eq_right zr, _root_.ite_eq_right zr, sub_zero, norm_zero]
        exact mul_nonneg weight_nonneg (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right mass (by positivity)).trans ?_
      field_simp; exact le_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Return

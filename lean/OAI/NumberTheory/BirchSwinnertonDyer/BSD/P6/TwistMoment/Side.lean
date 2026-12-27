module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.First
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Off.Series
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Off.Kernel

/-!
# Side estimate

Poisson, zero frequency, large frequencies cut;
Mellin inversion and contour shift for nonzero frequencies. Per-slice error.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.TwistMoment.Off

open scoped Real Complex Topology Classical

variable (s : Setup) (Φ : Weight) (X : ℝ) (a : ℕ+)

private def gate (n : ℕ+) (x : ZMod s.M0) :=
  if (a : ZMod s.M0)^2 * x = s.κ then chi n s.κ else 0

private def loc (n : ℕ+) (x : ZMod (s.M0*n : ℕ+)) :=
  gate s a n (red (dvd_mul_right s.M0 n) x) * zchi n (red (dvd_mul_left n s.M0) x)

private lemma tf_loc (ha : a.Coprime s.M0) {n : ℕ+} (hn : n.Coprime s.M0) (ℓ : ℤ) :
    tf (s.M0*n) (loc s a n) ℓ =
      cexp (-(ht s.M0 : ℂ) - 0.5 * ht n) * chi n (s.κ * s.M0) * spark s a ℓ n * G ℓ n := by
  rw [tf_crt rfl hn.symm (loc s a n) (gate s a n) (zchi n) (by intro; rw [loc, map_intCast, map_intCast])]
  simp_rw [map_mul, zchi_nat]
  rw [tf_const_mul]
  have pick (x : ZMod s.M0) : gate s a n (n*x) =
      if x = point s a n then chi n s.κ else 0 := by
    have u := ((cp_unit.mp ha).pow 2).mul (cp_unit.mp hn)
    have eq : (a : ZMod s.M0)^2 * (n*x) = s.κ ↔ x = point s a n := by
      symm
      rw [← u.mul_right_inj, point, ← mul_assoc _ _ (s.κ : ZMod s.M0), ZMod.mul_inv_of_unit _ u,
        one_mul, mul_assoc]
    simp [gate, eq]
  rw [tf]
  simp only [pick, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [spark, chi_mul, div_eq_mul_inv, ← cexp_ht, ← Complex.exp_neg, G]
  simp only [fuse]
  congr 1 <;> ring

/-! ## Spatial side -/

variable (t : ℝ)

private def value (d : ℕ+) : ℂ :=
  packet s (cap Φ) t (rexp (ht d - X))

private lemma spatial {n : ℕ+} (hn : n.Coprime s.M0) (cp : a.Coprime n) :
    (∑' i : ℤ, packet s (cap Φ) t (i / rexp (X - 2*ht a)) * loc s a n i) =
    ∑ d ∈ s.mass X a, value s Φ X t d * chi d n := by
  have val (u : ℕ+) :
      (u : ℝ) / rexp (X - 2*ht a) = rexp (ht (a^2*u) - X) := by
    rw [← exp_ht u, ← Real.exp_sub, ht_mul, ht_pow]
    push_cast
    ring_nf
  choose k eq using fun d : s.mass X a => ((s.mem_mass ..).mp d.2).1
  rw [← Finset.sum_attach]
  apply HasSum.tsum_eq
  refine listVia (hasSum_fintype (fun d : s.mass X a => value s Φ X t d * chi d n))
    (fun d => (k d : ℤ)) ?_ ?_ ?_
  · intro d e h
    have : k d = k e := PNat.coe_inj.mp (Int.ofNat_inj.mp h)
    exact Subtype.ext ((eq d).trans (by rw [this, ← eq e]))
  · intro i h
    have hi := Φ.supp (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
    have p : 0 < i := by
      have g := (le_div_iff₀ (Real.exp_pos _)).mp hi.1
      exact_mod_cast show (0:ℝ) < i from lt_of_lt_of_le (by positivity) g
    obtain ⟨u,rfl⟩ : ∃ u : ℕ+, (u : ℤ) = i := ⟨⟨i.toNat,by omega⟩, Int.toNat_of_nonneg p.le⟩
    rw [loc, gate, map_intCast, Int.cast_natCast, Int.cast_natCast] at h
    rw [Int.cast_natCast, val] at hi
    have du : a^2*u ∈ s.mass X a := by
      refine (s.mem_mass ..).mpr ⟨dvd_mul_right .., ?_, sub_nonneg.mp (Real.one_le_exp_iff.mp hi.1), ?_⟩
      · push_cast
        split at h
        · assumption
        · exact absurd (by rw [zero_mul,mul_zero]) h
      · linarith [Real.exp_le_exp.mp hi.2]
    have : u = k ⟨_,du⟩ := mul_left_cancel (eq ⟨_,du⟩)
    exact ⟨⟨_,du⟩,by rw [← this]⟩
  · intro d
    have hd := ((s.mem_mass ..).mp d.2).2.1
    have ed : (a : ZMod s.M0)^2 * k d = s.κ := by
      rw [eq d] at hd
      push_cast at hd
      exact hd
    rw [Int.cast_natCast, val, ← eq d, value]
    congr 1
    rw [loc, gate, map_intCast, map_intCast, zchi_cast, Int.cast_natCast, _root_.ite_eq_left ed,
      chi_rec (Setup.good_odd (split_eq hd)) (cp_odd s.eight hn), shade_split s.pm s.eight hd, eq d]
    push_cast
    rw [chi_mul, sq, chi_mul, chi_sq_one cp, one_mul]

def dual (ℓ : ℤ) (n : ℕ+) :=
  term s a ℓ 0 n * H s (cap Φ) a ℓ (ht n-X)

def factor :=
  (2 / (s.M0:ℂ)) * cexp (-2 * ht a)

private def pre (n : ℕ+) :=
  if n.Coprime s.M0 then
    2 * cexp (-(X:ℂ)) * s.L n * cexp (-(ht n:ℂ)/2) *
      ∑ d ∈ s.mass X a, value s Φ X (ht n-X) d * chi d n
  else 0

private lemma link (ha : a.Coprime s.M0) (n : ℕ+) :
    HasSum (fun ℓ => factor s a * dual s Φ X a ℓ n) (pre s Φ X a n) := by
  unfold pre
  split
  swap
  · rename_i hn
    exact hasSum_zero.congr_fun fun ℓ => by simp [dual,term,twist,cp_mul₂,hn]
  rename_i hn
  by_cases cp : a.Coprime n
  · obtain ⟨c,d,q⟩ := packet_ok s (cap Φ) (ht n-X)
    rw [← spatial s Φ X a _ hn cp]
    refine ((poisson c d q _ (Real.exp_pos _)).mul_left _).congr_fun fun ℓ => ?_
    rw [dual,term,twist,_root_.ite_eq_left (cp_mul₂.mpr ⟨cp.symm,hn⟩),tf_loc s a ha hn,
      mul_comm (rexp _), mul_div_assoc,← exp_ht,← Real.exp_sub,ht_mul,H,ν,
      show X-2*ht a-(ht s.M0+ht n) = -ht s.M0-2*ht a-(ht n-X) by ring,
      factor,div_eq_mul_inv,← cexp_ht,← Complex.exp_neg]
    push_cast
    simp only [fuse]
    congr 1 <;> ring
  · rw [Finset.sum_eq_zero, mul_zero]
    · exact hasSum_zero.congr_fun fun ℓ => by simp [dual,term,twist,cp_mul₂,show ¬n.Coprime a from fun h => cp h.symm]
    · intro d hd
      have dv := (dvd_pow_self a (by decide : 2 ≠ 0)).trans ((s.mem_mass ..).mp hd).1
      have : chi d n = 0 := by_contra fun e => cp ?_
      rw [this,mul_zero]
      obtain ⟨u,rfl⟩ := dv
      exact (cp_mul₂.mp (chi_ne.mp e)).1.symm

private lemma pre_sum : HasSum (pre s Φ X a) (s.dawnSlice Φ X a) := by
  unfold Setup.dawnSlice
  have h := (hasSum_sum (s:=s.mass X a) fun d _ =>
    (s.first_sum d).mul_right (Φ.f (rexp (ht d-X)):ℂ)).mul_right (cexp (-(X:ℂ)))
  refine listVia h _ Subtype.val_injective ?_ ?_
  · intro n ne
    exact ⟨⟨n,by_contra fun e => ne (by simp [pre,e])⟩,rfl⟩
  · intro n
    rw [pre, _root_.ite_eq_left n.2, Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Setup.rayTerm,Setup.spoke,value,packet,cap,Real.log_exp,
      show ht n.1-X-(ht d-X) = ht n.1-ht d by ring]
    ring

/-! ## Absolute convergence and swapping -/

def size (ℓ : ℤ) : ℕ+ := ⟨max ℓ.natAbs 1, by positivity⟩

lemma signed {ℓ : ℤ} (h : ℓ ≠ 0) : ℓ = size ℓ ∨ ℓ = - (size ℓ : ℤ) := by
  change ℓ = ((max ℓ.natAbs 1 : ℕ) : ℤ) ∨ ℓ = -((max ℓ.natAbs 1 : ℕ) : ℤ)
  omega

lemma pays_int (r : ℝ) (h : r < -1) :
    Pays (fun ℓ => r*ht (size ℓ)) := by
  have d := (pays_ht r h).exp.comp_injective (i:=fun n => size ((n+1:ℕ):ℤ)) (by
    intro n m e
    have v := congrArg Subtype.val e
    simp [size] at v
    omega)
  refine summable_int_iff_summable_nat_and_neg.mpr
    ⟨(summable_nat_add_iff 1).mp d, (summable_nat_add_iff 1).mp ?_⟩
  exact d.congr fun n => by simp only [Function.comp_apply,size,Int.natAbs_neg]

lemma dual_bound {R : ℝ} (hr : 0 ≤ R) :
    ∃ C, ∀ X a ℓ n, Tab (dual s Φ X a ℓ n)
      (C + 2*X - R*(ht (size ℓ)-2*ht a) - 2*ht n) := by
  obtain ⟨A,b⟩ := term_zero_bound s
  obtain ⟨C,c⟩ := H_cost s (cap Φ) (L:=2) (by norm_num)
  obtain ⟨D,d⟩ := H_trade s (cap Φ) hr (L:=2) (by linarith)
  refine ⟨A+max C D,fun X a ℓ n => ?_⟩
  by_cases e : ℓ = 0
  · subst ℓ
    rw [show size 0 = 1 from rfl, ht_one]
    exact ((b ..).mul (c ..)).mono (by nlinarith [le_max_left C D, ht_nonneg a])
  · exact ((b ..).mul (d (signed e) a _)).mono (by linarith [le_max_right C D])

lemma dual_summable : Summable (Function.uncurry (dual s Φ X a)) := by
  obtain ⟨C,c⟩ := dual_bound s Φ (R:=2) (by norm_num)
  refine (((pays_int (-2) (by norm_num)).prod (pays_ht (-2) (by norm_num))).const_add
    (C+2*X+4*ht a)).summable ?_
  rintro ⟨ℓ,n⟩
  exact (c X a ℓ n).mono (by linarith)

def row (ℓ : ℤ) := ∑' n, dual s Φ X a ℓ n

theorem poisson_sum (ha : a.Coprime s.M0) :
    HasSum (fun ℓ => factor s a * row s Φ X a ℓ) (s.dawnSlice Φ X a) := by
  have u := dual_summable s Φ X a
  have e (n) : pre s Φ X a n = factor s a * ∑' ℓ, dual s Φ X a ℓ n := by
    rw [← (link s Φ X a ha n).tsum_eq, tsum_mul_left]
  rw [← (pre_sum s Φ X a).tsum_eq, funext e, tsum_mul_left, u.tsum_comm]
  exact u.prod.hasSum.mul_left _

/-! ## Zero frequency -/

private lemma spurZero {m : ℕ+} (cp : m.Coprime s.M0) :
    chi (m^2) (s.κ*s.M0) = 1 := by
  have odd := cp_odd s.eight cp
  have hs : chi (m^2) s.κ = 1 := by
    rcases s.pm with k|k
    · simp [k]
    · rw [k, chi_neg_one, shade_sq odd, Int.cast_one]
      simpa using odd.pow (n:=2)
  rw [chi_mul,hs,sq,mul_chi,chi_sq_one cp.symm,one_mul]

theorem row_zero :
    factor s a * row s Φ X a 0 = s.zeroSlice Φ X a := by
  rw [factor,Setup.zeroSlice]
  congr 1
  symm
  refine (listFrom ((dual_summable s Φ X a).prod_factor 0).hasSum
    (fun m => m.1^2) ?_ ?_ ?_).tsum_eq
  · intro x y e
    have : x.1.val^2 = y.1.val^2 := congrArg Subtype.val e
    exact Subtype.ext (PNat.coe_inj.mp (by nlinarith))
  · intro n h
    change dual s Φ X a 0 n ≠ 0 at h
    have cp : n.Coprime s.M0 := by_contra fun e => h (by simp [dual,term,twist,cp_mul₂,e])
    obtain ⟨m,rfl⟩ := G_zero (cp_odd s.eight cp)
      (fun e => h (by simp [dual,term,twist,e]))
    exact ⟨⟨_,cp_sq₁.mp cp⟩,rfl⟩
  · rintro ⟨m,cp⟩
    simp only [Function.uncurry, dual,term,twist,H_zero,Setup.bill,cp_sq₁,cp_mul₂,cp,and_true]
    split
    · rw [spurZero s cp,G_sq,ht_pow,spark,Int.cast_zero,zero_mul,eZero,
        div_eq_mul_inv, ← cexp_ht, ← Complex.exp_neg]
      push_cast
      simp only [fuse]
      congr 1 <;> ring
    · ring

end BSD.P6.TwistMoment.Off

/-! ## Nonzero frequencies -/

namespace BSD.P6.TwistMoment
namespace Off

open scoped Real Complex Classical

variable (s : Setup) (Φ : Weight) (X : ℝ) (a : ℕ+) {ℓ : ℤ} {j : ℕ+}

private lemma row_integral (hℓ : ℓ = j ∨ ℓ = -j) {F : ℂ → ℂ}
    (hs : ∀ z, 1 < z.re → HasSum (term s a ℓ z) (F z)) :
    row s Φ X a ℓ =
      scan 2 (fun z => F z * damp (star s (cap Φ) a ℓ) (-X) z) := by
  obtain ⟨C,c⟩ := term_zero_bound s
  obtain ⟨D,d⟩ := star_bound s (cap Φ) (by norm_num) (le_refl 2) 2
  let V := star s (cap Φ) a ℓ
  have h n : Line 2 (fun z => term s a ℓ z n * damp V (-X) z) (dual s Φ X a ℓ n) := by
    refine ((star_inverse s (cap Φ) a hℓ _).scale _).congr fun z _ => ?_
    rw [term_exp,damp,damp]
    unfold V
    push_cast
    simp only [fuse]
    congr 1 <;> ring
  refine (((pays_ht (-2) (by norm_num)).const_add
    (C+D+ht a+X*2)).scan_sum h
    (fun z hz => (hs z (by linarith)).mul_right _) ?_).tsum_eq
  intro n z hz
  rw [term_exp]
  refine (((c ..).mul (tab_exp _)).mul ((d hℓ a z hz.ge hz.le).mul (tab_exp _))).mono ?_
  simp [hz]
  linarith

private lemma row_shift (h : s.Panorama) {η : ℝ} (he : 0 < η) (hs : η < 1/2) :
    ∃ C, ∀ {ℓ : ℤ} {j : ℕ+}, (ℓ = j ∨ ℓ = -j) →
      ∀ X, 0 ≤ X → ∀ a,
      Tab (row s Φ X a ℓ) (C + (1+η)*ht a + (1/2+η)*ht j + X*(-1/2+η)) := by
  obtain ⟨C,c⟩ := term_continues s h he hs
  have hy : -1/2+η ≤ 2 := by linarith
  obtain ⟨D,d⟩ := star_bound s (cap Φ) (by linarith) hy 3
  refine ⟨C+D, ?_⟩
  intro ℓ j hℓ X hX a
  obtain ⟨F,f,g⟩ := c hℓ a
  let integrand z := F z * damp (star s (cap Φ) a ℓ) (-X) z
  let M := C+D + (1+η)*ht a + (1/2+η)*ht j
  have b (z : ℂ) (l : -1/2+η ≤ z.re) (r : z.re ≤ 2) :
      Tab (integrand z) (M + X*z.re - 2*wind z.im) := by
    refine ((g z l).2.mul ((d hℓ a z l r).mul (tab_exp _))).mono ?_
    simp [M]
    linarith [wind_nonneg z.im]
  have float : FloatOn (-1/2+η) 2 integrand :=
    ⟨fun z l _ => (g z l).1.mul
        ((star_diff _ _ _ hℓ z).mul (by fun_prop)),
      M + X*2, fun z l r => (b z l r).mono (by gcongr)⟩
  rw [row_integral _ _ _ _ hℓ f, ← float.slide hy]
  exact (float.line le_rfl hy).tab _ (fun z hz =>
    (b z hz.ge (hz.le.trans hy)).mono (by rw [hz]))

/-- Beyond a² X^η, arbitrary power savings from dual decay alone. -/
private lemma far {η : ℝ} (he : 0 < η) (D : ℝ) (hd : 0 ≤ D) :
    ∃ C, ∀ X, 0 ≤ X → ∀ a, ht a ≤ X/12 →
      ∀ ℓ, 2*ht a + η*X ≤ ht (size ℓ) →
        Tab (row s Φ X a ℓ) (C - D*X - 2*ht (size ℓ)) := by
  obtain ⟨C,c⟩ := dual_bound s Φ (R:=2+(D+3)/η) (by positivity)
  refine ⟨fee (fun n => -2*ht n) + C, fun X hX a ha ℓ hℓ => ?_⟩
  refine ((pays_ht (-2) (by norm_num)).total
    (C - D*X - 2*ht (size ℓ)) ?_).mono (by linarith)
  intro n
  refine (c X a ℓ n).mono ?_
  have k := mul_le_mul_of_nonneg_left (show η*X ≤ ht (size ℓ)-2*ht a by linarith)
    (show 0 ≤ (D+3)/η by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ he.ne'] at k
  linarith

private lemma row_total (h : s.Panorama) {η : ℝ} (he : 0 < η) (hs : η < 1/2) :
    ∃ C, ∀ X, 0 ≤ X → ∀ a, ht a ≤ X/12 →
      Tab (∑' ℓ, if ℓ = 0 then 0 else row s Φ X a ℓ)
        (C + (-1/2 + 4*η)*X + 4*ht a) := by
  obtain ⟨A,lo⟩ := row_shift s Φ h he hs
  obtain ⟨B,hi⟩ := far s Φ he 1 zero_le_one
  refine ⟨fee (fun ℓ => (-1-η)*ht (size ℓ)) + max A B, fun X hX a ha =>
    ((pays_int (-1-η) (by linarith)).total
      (max A B + (-1/2 + 4*η)*X + 4*ht a) ?_).mono (by linarith)⟩
  intro ℓ
  split
  · exact tab_zero _
  rename_i ne
  rcases le_total (ht (size ℓ)) (2*ht a + η*X) with b|b
  · refine (lo (signed ne) X hX a).mono ?_
    linarith [le_max_left A B, mul_le_mul_of_nonneg_left b
      (show 0 ≤ 1.5+2*η by linarith), mul_le_mul_of_nonneg_left ha he.le,
      mul_le_mul_of_nonneg_right hs.le (mul_nonneg he.le hX),
      mul_nonneg he.le hX]
  · exact (hi X hX a ha ℓ b).mono (by
      nlinarith [le_max_right A B, ht_nonneg a, ht_nonneg (size ℓ)])

private lemma off (ha : a.Coprime s.M0) :
    s.dawnSlice Φ X a - s.zeroSlice Φ X a =
      factor s a * ∑' ℓ, if ℓ = 0 then 0 else row s Φ X a ℓ := by
  rw [← row_zero, ← tsum_mul_left]
  refine HasSum.tsum_eq ?_ |>.symm
  refine ((poisson_sum s Φ X a ha).sub (hasSum_ite_eq 0 _)).congr_fun fun ℓ => ?_
  by_cases hℓ : ℓ = 0
  · simp [hℓ]
  · simp [hℓ]

end Off

open Off

public theorem Setup.Panorama.side {s : Setup} (h : s.Panorama) : s.Side := by
  intro Φ ε he
  obtain ⟨C,c⟩ := row_total s Φ h (η:=min (ε/4) (1/4)) (by positivity)
    ((min_le_right ..).trans_lt (by norm_num))
  refine ⟨‖2 / (s.M0:ℂ)‖ + C, fun X hX a cp ha => ?_⟩
  rw [off s Φ X a cp,factor]
  refine (((tab_self _).mul (tab_exp _)).mul (c X hX a ha)).mono ?_
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  norm_num
  linarith [mul_le_mul_of_nonneg_right (min_le_left (ε/4) (1/4)) hX]

end BSD.P6.TwistMoment

end OAI.NumberTheory.BirchSwinnertonDyer

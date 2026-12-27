module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.R.Cell
import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Timepiece.R
open Common Hodge Cyc WeilGroup

variable {p : Nat.Primes}

/-!
# Cancelling differences on two-filtration lattices

Regularity of mixed differences follows from exact translations in both
directions and separation. And an intersection of infinitely many principal
difference images on a fixed lattice contains no p-torsion.
-/

open scoped Pointwise

variable {C : Cell p} {x y : C.M} {u w : Ax p} {d e i j : ℝ}

/-- Scalar reflects lattice membership on bounded elements. -/
def Detect (C : Cell p) (u : Ax p) : Prop :=
  ∀ ⦃x i j⦄, x ∈ C.L i j → ∀ ⦃d e⦄, u • x ∈ C.L d e → x ∈ C.L d e

theorem Detect.mul (h : Detect C u) (k : Detect C w) : Detect C (u*w) := by
  intro x i j hx d e hy
  rw [mul_smul] at hy
  exact k hx (h (Submodule.smul_mem _ _ hx) hy)

theorem Detect.pow (h : Detect C u) (n : ℕ) : Detect C (u^n) := by
  induction n with
  | zero => simp [Detect]
  | succ n ih => rw [pow_succ]; exact ih.mul h

namespace Cell.Complete

variable (H : C.Complete)
include H

theorem cancel (h : Detect C u) (hx : x ∈ C.L d e) (k : u • x = 0) :
    x = 0 :=
  H.sep fun D => C.highX (e := D) le_rfl (h hx (by rw [k]; exact Submodule.zero_mem _))

theorem muted (h : Detect C u) (hx : x ∈ C.L d e) (k : Mute (u • x)) :
    Mute x :=
  H.cancel h (Submodule.smul_mem _ _ hx) (by rw [smul_comm]; exact k)

variable {a b : TiltInt p} {r : ℝ}

theorem detect (hr : 0 < r) (ha : v a = ↑r) (hb : v b = ↑r) :
    Detect C (gap a b) := by
  intro x i j hx d e hy
  -- High powers of both terms are deep: mod the difference, we can trade
  -- x-depth for y-depth and vice versa.
  obtain ⟨n, hn⟩ := exists_nat_gt (max (d-i) (e-j) / r)
  rw [div_lt_iff₀ hr, max_lt_iff] at hn
  have hg : X a^n • x - Y b^n • x ∈ C.L d e := by
    obtain ⟨u,hu⟩ := sub_dvd_pow_sub_pow (X a) (Y b) n
    rw [← sub_smul, hu, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ hy
  have hX := (H.xp_iff ha n).mpr hx
  have hY := (H.yp_iff hb n).mpr hx
  constructor
  · have k : Y b^n • x ∈ C.L d (j + n*r) := by
      refine ⟨?_, hY.2⟩
      simpa using (C.xt d).sub_mem (C.xanti (by linarith) hX.1) hg.1
    exact ((H.yp_iff hb n).mp k).1
  · have k : X a^n • x ∈ C.L (i + n*r) e := by
      refine ⟨hX.1, ?_⟩
      simpa using (C.yt e).add_mem hg.2 (C.yanti (by linarith) hY.2)
    exact ((H.xp_iff ha n).mp k).2

/-- Stripping one difference off an intersection element:
the result stays divisible at the other branches. -/
private theorem strip {c : TiltInt p} (hne : b ≠ c) (hc : Detect C (gap a c))
    (hx : x ∈ C.L d e) (hm : Mute x)
    (k : gap a b • x ∈ gap a c • C.L d e) :
    x ∈ gap a c • C.L d e := by
  obtain ⟨y,hy,he⟩ := in_image.mp k
  have eqn : gap a c • (x-y) = Y (b-c) • x := by
    rw [smul_sub, he, ← sub_smul,
      show gap a c - gap a b = Y b - Y c by unfold gap; abel]
    exact hm.replace (mp_Y ..)
  obtain ⟨r,hr⟩ := v_real (sub_ne_zero.mpr hne)
  have hit : x-y ∈ Y (b-c) • C.L d e := by
    rw [H.ylat hr]
    apply hc (Submodule.sub_mem _ hx hy)
    rw [eqn]
    exact (H.y_iff hr).mpr hx
  obtain ⟨z,hz,e⟩ := in_image.mp hit
  refine in_image.mpr ⟨z,hz,H.yinj (ne_zero_of_v hr) ?_⟩
  dsimp only
  rw [smul_comm, e, eqn]

section

variable (hr : 0 < r) (ha : v a = ↑r) {c : ℕ → TiltInt p}
  (hc : ∀ k, v (c k) = ↑r) (hi : Function.Injective c)
include hr ha hc hi

private theorem intersect_high
    {s : ℕ} (hx : x ∈ C.L d e) (hm : Mute x)
    (k : ∀ l ≥ s, x ∈ gap a (c l) • C.L d e)
    (D : ℝ) (m n : ℕ) (hd : D ≤ d + m*r) (he : D ≤ e + n*r) :
    x ∈ C.E D := by
  induction m generalizing d e x n s with
  | zero => exact C.highX (by simpa using hd) hx
  | succ m ih =>
    induction n generalizing e x s with
    | zero => exact C.highY (by simpa using he) hx
    | succ n jh =>
      have detect l := H.detect hr ha (hc l)
      obtain ⟨y,hy,rfl⟩ := in_image.mp (k _ le_rfl)
      have hm := H.muted (detect s) hy hm
      have strip l (hl : s+1 ≤ l) : y ∈ gap a (c l) • C.L d e :=
        H.strip (hi.ne (by omega)) (detect l) hy hm (k l (by omega))
      rw [gap, sub_smul]
      push_cast at hd he
      apply Submodule.sub_mem
      · apply ih (s := s+1) ((H.x_iff ha).mpr hy) (hm.smul _) _ (n+1) (by linarith)
          (by push_cast; exact he)
        intro l hl
        obtain ⟨z,hz,rfl⟩ := in_image.mp (strip l hl)
        exact in_image.mpr ⟨_, (H.x_iff ha).mpr hz, smul_comm ..⟩
      · apply jh (s := s+1) ((H.y_iff (hc s)).mpr hy) (hm.smul _) _ (by linarith)
        intro l hl
        obtain ⟨z,hz,rfl⟩ := in_image.mp (strip l hl)
        exact in_image.mpr ⟨_, (H.y_iff (hc s)).mpr hz, smul_comm ..⟩

theorem intersect (hx : x ∈ C.L d e) (hm : Mute x)
    (k : ∀ l, x ∈ gap a (c l) • C.L d e) : x = 0 := by
  apply H.sep
  intro D
  obtain ⟨n,hn⟩ := exists_nat_gt (max (D-d) (D-e) / r)
  rw [div_lt_iff₀ hr, max_lt_iff] at hn
  exact H.intersect_high hr ha hc hi hx hm (fun i (_ : 0 ≤ i) => k i)
    D n n (by linarith) (by linarith)

end

/-- On p-torsion, difference powers vary continuously with the two tilt inputs. -/
theorem near_gap (hx : x ∈ C.L d e) (hm : Mute x) {D : ℝ} {c z : TiltInt p}
    (ha : ↑(D-d) ≤ v (a-c)) (hb : ↑(D-e) ≤ v (b-z)) (n : ℕ) :
    gap a b ^ n • x - gap c z ^ n • x ∈ C.E D := by
  obtain ⟨u,hu⟩ := sub_dvd_pow_sub_pow (gap a b) (gap c z) n
  rw [← sub_smul, hu, mul_comm, mul_smul]
  apply Submodule.smul_mem
  rw [show gap a b - gap c z = (X a - X c) - (Y b - Y z) by unfold gap; abel,
    sub_smul, hm.replace (mp_X ..), hm.replace (mp_Y ..)]
  exact Submodule.sub_mem _
    (C.highX le_rfl (H.xdeep ha hx))
    (C.highY le_rfl (H.ydeep hb hx))

/-- Cancel to leave at least one factor. -/
theorem divide (h : Detect C u) (hx : x ∈ C.L d e) {m n : ℕ}
    (h' : u^m • x ∈ u^n • C.L d e) (hm : m < n) : x ∈ u • C.L d e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨y,hy,e⟩ := in_image.mp h'
  refine in_image.mpr ⟨_, Submodule.smul_mem _ (u^k) hy, sub_eq_zero.mp ?_⟩
  apply H.cancel (h.pow m) (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hy)) hx)
  rw [smul_sub, ← e, pow_add, pow_succ, mul_smul, mul_smul, sub_self]

end Cell.Complete

/-- Difference data after independent inertia translations at x and y. -/
def Branch (a b : TiltInt p) : Prop :=
  ∃ (z : Chart p) (i j : WeilGroup p),
    i.deg = 0 ∧ j.deg = 0 ∧ gal i • z.t = a ∧ gal j • z.t = b

theorem baseBranch (z : Chart p) : Branch z.t z.t := ⟨z,1,1,by simp⟩

variable {a b : TiltInt p}

theorem Cell.Complete.branch (H : C.Complete) (h : Branch a b) :
    Detect C (gap a b) := by
  obtain ⟨z,i,j,_,_,rfl,rfl⟩ := h
  exact H.detect z.pos ((v_smul ..).trans z.v_t) ((v_smul ..).trans z.v_t)

private theorem Branch.to_step (h : Branch a b) :
    ∃ (z : Chart p) (k : WeilGroup p), k.deg = 0 ∧ gap a b = step z k := by
  obtain ⟨z,i,j,hi,hj,rfl,rfl⟩ := h
  have hk : (i*j⁻¹).deg = 0 := by simp [hi,hj]
  exact ⟨z.translate j, _, hk, by rw [step, hatTilt_inertia _ hk]; simp [mul_smul]⟩

variable {D : Cell p}

/-- Workhorse case: map killed by p on lattices. -/
structure Thin (l : ℝ) (k : ℕ) (f : C.M →+ D.M) : Prop extends Flows l k f where
  src : C.Complete
  dst : D.Complete
  dead : Dead f p

namespace Thin
variable {l : ℝ} {k : ℕ} {f : C.M →+ D.M} (T : Thin l k f)
include T

/-- The preimage in propagation is itself killed by p. -/
theorem send (h : Branch a b) (hx : x ∈ C.L d e)
    {m n : ℕ} (hm : (p:ℕ)^k ∣ m) (hn : (p:ℕ)^k ∣ n) (lt : n < l*m) :
    ∃ y ∈ D.L (l*d) (l*e), Mute y ∧
      f (gap a b ^ m • x) = gap a b ^ n • y := by
  obtain ⟨z,i,hi,hz⟩ := h.to_step
  have h' := T.move hx z i hi hm hn lt
  rw [← hz] at h'
  obtain ⟨y,hy,e⟩ := in_image.mp h'
  refine ⟨y,hy,T.dst.muted ((T.dst.branch h).pow n) hy ?_, e.symm⟩
  rw [e]
  exact T.dead.mute (Submodule.smul_mem _ _ hx)

/-- Intertwining for arbitrarily close tilt approximants suffices. -/
theorem of_close (hx : x ∈ C.L d e) (m n : ℕ) (a : TiltInt p)
    (h : ∀ s : ℝ, ∃ b, ↑s ≤ v (b-a) ∧ f (X b ^ m • x) = X b ^ n • f x) :
    f (X a ^ m • x) = X a ^ n • f x := by
  apply sub_eq_zero.mp
  apply T.dst.sep
  intro s
  obtain ⟨b,hv,k⟩ := h (max (s/l-d) (s-l*d))
  rw [WithTop.coe_max, max_le_iff] at hv
  have near : f (X b ^ m • x) - f (X a ^ m • x) ∈ D.E s := by
    obtain ⟨u,hu⟩ := sub_dvd_pow_sub_pow (X b) (X a) m
    rw [← map_sub, ← sub_smul, hu, mul_smul,
      T.dead.replace (Submodule.smul_mem _ _ hx) (mp_X ..)]
    exact D.highX (by rw [mul_div_cancel₀ _ T.pos.ne'])
      (T.lat (T.src.xdeep hv.1 (Submodule.smul_mem _ _ hx)))
  have near' : X b ^ n • f x - X a ^ n • f x ∈ D.E s := by
    obtain ⟨u,hu⟩ := sub_dvd_pow_sub_pow (X b) (X a) n
    rw [← sub_smul, hu, mul_smul, ((T.dead.mute hx).smul u).replace (mp_X ..)]
    exact D.highX le_rfl (T.dst.xdeep hv.2 (Submodule.smul_mem _ _ (T.lat hx)))
  rw [k] at near
  simpa using (D.E s).sub_mem near' near

end Thin
end BSD.P3.Timepiece.R

namespace BSD.P3.Timepiece.R
open Common Hodge Cyc WeilGroup

variable {p : Nat.Primes}

/-!
# The non-aligned case: no carry

Unless the propagation slope is an integral power of p, an asymmetric
binomial expansion forces vanishing.
-/

open scoped Pointwise
open Filter

private theorem digit {m n : ℕ} (lo : (p:ℕ)^n ≤ m) (hi : m < (p:ℕ)^(n+1)) :
    ¬ (p:ℕ) ∣ m.choose ((p:ℕ)^n) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, Nat.zero_add, pow_one, Nat.choose_one_right] at *
    exact fun h => hi.not_ge (Nat.le_of_dvd lo h)
  | succ n ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := m) (k := (p:ℕ)^(n+1)) (p := p)
    rw [pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ p.2.pos, Nat.choose_zero_right,
      one_mul] at h
    rw [pow_succ, h.dvd_iff (dvd_refl _)]
    apply ih
    · rwa [Nat.le_div_iff_mul_le p.2.pos, ← pow_succ]
    · rwa [Nat.div_lt_iff_lt_mul p.2.pos, ← pow_succ]

variable {l : ℝ}

private theorem noCarry (hl : 0 < l) (hne : ∀ k : ℤ, l ≠ (p:ℝ)^k) :
    ∃ i j k : ℕ, ¬ (p:ℕ) ∣ (i+j).choose i ∧
      l*i < (p:ℝ)^k ∧ l*j < (p:ℝ)^k ∧ (p:ℝ)^k < l*(i+j : ℝ) := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast p.2.one_lt
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans hp
  obtain ⟨a,ha,ha'⟩ := exists_mem_Ico_zpow hl hp
  let r := (p:ℝ) ^ (a+1) / l
  have r1 : 1 < r := (one_lt_div hl).mpr ha'
  have rp : r < p := by
    rw [show r = _ from rfl, div_lt_iff₀ hl, zpow_add_one₀ hp0.ne', mul_comm]
    exact mul_lt_mul_of_pos_left (ha.lt_of_ne (hne a).symm) hp0
  have h := tendsto_pow_atTop_atTop_of_one_lt hp
  obtain ⟨n,hn,hn1,hn2⟩ := ((eventually_ge_atTop (-a).toNat).and
    ((h.eventually (eventually_gt_atTop 1)).and
     (h.eventually (eventually_gt_atTop (1/(p-r)))))).exists
  change 1 < (p:ℝ)^n at hn1
  change 1/(p-r) < (p:ℝ)^n at hn2
  rw [div_lt_iff₀ (by linarith)] at hn2
  let k := ((n:ℤ) + (a+1)).toNat
  have hk : (p:ℝ)^k / l = p^n*r := by
    rw [← zpow_natCast, show (k:ℤ) = n + (a+1:ℤ) by dsimp [k]; omega, zpow_add₀ hp0.ne',
      zpow_natCast, mul_div_assoc]
  have gt : (p:ℝ)^n < (p:ℝ)^n*r := lt_mul_of_one_lt_right (by linarith) r1
  let j := ⌊(p:ℝ)^n*r - p^n⌋₊ + 1
  have lo : (p:ℝ)^n*r - p^n < j := by simpa [j] using Nat.lt_floor_add_one ((p:ℝ)^n*r - p^n)
  have hi : (j:ℝ) ≤ (p:ℝ)^n*r - p^n + 1 := by
    simpa [j] using Nat.floor_le (sub_nonneg.mpr gt.le)
  refine ⟨(p:ℕ)^n, j, k, digit (Nat.le_add_right ..) ?_, ?_, ?_, ?_⟩
  · exact_mod_cast show (p:ℝ)^n+j < (p:ℝ)^(n+1) by rw [pow_succ]; linarith
  · rwa [← lt_div_iff₀' hl, hk, Nat.cast_pow]
  · rw [← lt_div_iff₀' hl, hk]; linarith
  · rw [← div_lt_iff₀' hl, hk, Nat.cast_pow]; linarith

variable {C D : Cell p} {k : ℕ} {f : C.M →+ D.M}

/-- Extract a binomial term with nonvanishing coefficient mod p,
provided all other terms die in the test quotient. -/
private theorem extract {n i : ℕ} {a b : Ax p} {y : C.M}
    {S : Submodule (Ax p) D.M} (hi : i ≤ n)
    (hc : ¬ (p:ℕ) ∣ n.choose i)
    (hm : Mute (f (a^i • b^(n-i) • y)))
    (hs : f ((a-b)^n • y) ∈ S)
    (h : ∀ j, j ≠ i → f (a^j • b^(n-j) • y) ∈ S) :
    f (a^i • b^(n-i) • y) ∈ S := by
  let c : ℕ → ℤ := fun j => (-1)^(j+n) * n.choose j
  have eqn : (a-b)^n = ∑ j ∈ Finset.range (n+1), ↑(c j) * (a^j * b^(n-j)) := by
    rw [sub_pow]
    apply Finset.sum_congr rfl
    intros
    dsimp [c]
    push_cast
    ring
  rw [eqn, Finset.sum_smul, map_sum] at hs
  simp only [mul_smul, Int.cast_smul_eq_zsmul, map_zsmul] at hs
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)),
    S.add_mem_iff_right (S.sum_mem (fun j hj => S.smul_of_tower_mem _
      (h j (Finset.mem_erase.mp hj).1)))] at hs
  have hc' : IsCoprime (p:ℤ) (c i) :=
    isCoprime_one_right.neg_right.pow_right.mul_right
      ((p.2.coprime_iff_not_dvd.mpr hc).isCoprime)
  obtain ⟨u,v,e⟩ := hc'
  rw [← one_smul ℤ (f _), ← e, add_smul, mul_smul, mul_smul]
  refine S.add_mem (S.smul_of_tower_mem _ ?_) (S.smul_of_tower_mem _ hs)
  unfold Mute at hm
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul (Ax p), hm]
  exact S.zero_mem

namespace Thin
variable (T : Thin l k f)
include T

/-- Scaled difference power drops into the noise if both outgoing
depths suffice. -/
private theorem deep (z : Chart p) {y : C.M} {d e s : ℝ} (hy : y ∈ C.L d e)
    (N m n : ℕ) (hN : ∃ j : ℕ, N = (p:ℕ)^j) (hn : ∃ j : ℕ, n = (p:ℕ)^j)
    (hm : (p:ℕ)^k ∣ N*m) (hn' : (p:ℕ)^k ∣ n) (hl : n < l * ((N*m : ℕ) : ℝ))
    (hd : s ≤ l*d + n*z.wt) (he : s ≤ l*e + n*z.wt) :
    f ((X z.t ^ N - Y z.t ^ N)^m • y) ∈ D.E s := by
  obtain ⟨u, hu, mute, eqn⟩ := T.send (baseBranch z) hy hm hn' hl
  unfold gap at eqn
  have h : mp ((X z.t ^ N - Y z.t ^ N)^m) = mp ((X z.t - Y z.t)^(N*m)) := by
    rw [pow_mul, map_pow, mp_fresh hN, ← map_pow]
  rw [T.dead.replace hy h, eqn, ← mute.replace (mp_fresh hn ..), sub_smul]
  exact Submodule.sub_mem _
    (D.highX hd ((T.dst.xp_iff z.v_t n).mpr hu))
    (D.highY he ((T.dst.yp_iff z.v_t n).mpr hu))

omit T in
private theorem gain (hl : 0 < l) (r : ℝ) (hr : 0 < r) {d s : ℝ}
    {N i j : ℕ} (h : i < j) (h' : s ≤ l*(d+N*r)) :
    s ≤ l*(d-↑(N*i : ℕ)*r + ↑(N*j : ℕ)*r) := by
  apply h'.trans (mul_le_mul_of_nonneg_left _ hl.le)
  have h'' : (N:ℝ)*(i+1) ≤ N*(j:ℝ) := by gcongr; exact_mod_cast h
  push_cast
  linarith [mul_le_mul_of_nonneg_right h'' hr.le]

/-- Off-center terms gain at least one full step in one axis. -/
private theorem tail (z : Chart p) {y : C.M} {d e s : ℝ} {N i j : ℕ}
    (hy : y ∈ C.L (d-↑(N*i : ℕ)*z.wt) (e-↑(N*j : ℕ)*z.wt))
    (hd : s ≤ l*(d+N*z.wt)) (he : s ≤ l*(e+N*z.wt))
    (t : ℕ) (ht : t ≠ i) :
    f ((X z.t ^ N)^t • (Y z.t ^ N)^(i+j-t) • y) ∈ D.E s := by
  rw [← pow_mul, ← pow_mul]
  have h := T.lat ((T.src.xp_iff z.v_t (N*t)).mpr
    ((T.src.yp_iff z.v_t (N*(i+j-t))).mpr hy))
  rcases lt_or_gt_of_ne ht with ht|ht
  · exact D.highY (gain T.pos _ z.pos (by omega) he) h
  · exact D.highX (gain T.pos _ z.pos ht hd) h

private theorem large {i q : ℕ} (h : l*i < q)
    (d s r : ℝ) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop,
      let N := (p:ℕ)^m
      s ≤ l * (d + N*r) ∧ s ≤ l * (d-↑(N*i : ℕ)*r) + ↑(N*q : ℕ)*r := by
  have grow := tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < (p:ℝ) by exact_mod_cast p.2.one_lt)
  filter_upwards [grow.eventually (eventually_ge_atTop ((s-l*d)/(r*l))),
    grow.eventually (eventually_ge_atTop ((s-l*d)/(r*(q-l*i))))] with m h1 h2
  change _ ≤ (p:ℝ)^m at h1 h2
  rw [div_le_iff₀ (mul_pos hr T.pos)] at h1
  rw [div_le_iff₀ (mul_pos hr (sub_pos.mpr h))] at h2
  dsimp only
  push_cast
  constructor <;> linarith

theorem off (z : Chart p) (hne : ∀ q : ℤ, l ≠ (p:ℝ)^q)
    {x : C.M} {d e} (hx : x ∈ C.L d e) : f x = 0 := by
  obtain ⟨i,j,q,hc,hi,hj,hl⟩ := noCarry T.pos hne
  let Q := (p:ℕ)^q
  rw [← Nat.cast_pow] at hi hj hl
  apply T.dst.sep
  intro s
  obtain ⟨m,hm,⟨hd,hd'⟩,he,he'⟩ := ((eventually_ge_atTop k).and
    ((T.large hi d s _ z.pos).and (T.large hj e s _ z.pos))).exists
  let N := (p:ℕ)^m
  have hN : (p:ℕ)^k ∣ N := pow_dvd_pow _ hm
  have hlt : ↑(N*Q : ℕ) < l * ↑(N*(i+j) : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, mul_left_comm l]
    exact mul_lt_mul_of_pos_left hl (Nat.cast_pos.mpr (pow_pos p.2.pos _))
  -- Back off the two depths to arrange for x as the central term.
  obtain ⟨w,hw,rfl⟩ := T.src.xpre z.v_t hx (N*i)
  obtain ⟨y,hy,rfl⟩ := T.src.ypre z.v_t hw (N*j)
  have hs := T.deep z hy N (i+j) (N*Q) ⟨_,rfl⟩ ⟨m+q,(pow_add ..).symm⟩
    (dvd_mul_of_dvd_left hN _) (dvd_mul_of_dvd_left hN _) hlt hd' he'
  rw [pow_mul, pow_mul, show j = i+j-i by omega] at hx ⊢
  exact extract (Nat.le_add_right ..) hc (T.dead.mute hx) hs (T.tail z hy hd he)

end Thin
end BSD.P3.Timepiece.R

namespace BSD.P3.Timepiece.R
open Common Hodge Cyc WeilGroup

variable {p : Nat.Primes}

/-!
# The aligned case: triple comparison

Concentrate first on maps with p-torsion output. We recover scalar action
from three propagated difference steps, using a sequence of configurations
converging to a common difference. Work at high Frobenius powers so that
the small relative loss in step propagation is harmless.
-/

open scoped Pointwise

/-- A limiting configuration: the difference of `t₀` and `u₀` is
approximated by a triple with prescribed ratio `a` on the x-axis. -/
def Cluster (a t₀ u₀ : TiltInt p) : Prop :=
  ∀ d : ℝ, ∃ t u s, s ≠ 0 ∧ Branch t u ∧ ↑d ≤ v (t-t₀) ∧ ↑d ≤ v (u-u₀) ∧
    (∀ c : TiltInt p, c = 1 ∨ c = a →
      Branch (t-c*s) u ∧ ↑d ≤ v ((t-c*s)-t₀))

/-- Infinitely many distinct y-terms, admitting a triple with this ratio. -/
def Ratio (a : TiltInt p) : Prop :=
  ∃ (r : ℝ) (t : TiltInt p) (u : ℕ → TiltInt p),
    0 < r ∧ v t = ↑r ∧ (∀ i, v (u i) = ↑r) ∧ Function.Injective u ∧
      ∀ i, Cluster a t (u i)

namespace Thin

private structure Powers (p : Nat.Primes) (l : ℝ) (k m n h w : ℕ) : Prop where
  source : ∃ j : ℕ, m = (p:ℕ)^j
  target : ∃ j : ℕ, n = (p:ℕ)^j
  scaled : (n : ℝ) = l*m
  m_ok : (p:ℕ)^k ∣ m
  w_ok : (p:ℕ)^k ∣ w
  shorter : w < l*(m:ℝ)
  split : h + w = n
  room : h < w

variable {m n h w : ℕ}

private theorem compare (t u c s : TiltInt p) (hm : ∃ j : ℕ, m = (p:ℕ)^j) :
    mp (gap t u ^ m - gap (t-c*s) u ^ m) =
      mp (X c ^ m * X s ^ m) := by
  rw [mp_fresh hm, ← mul_pow, ← map_mul, gap, gap, sub_sub_sub_cancel_right,
    map_pow, mp_X, sub_sub_cancel, map_pow]

variable {C D : Cell p} {l : ℝ} {k : ℕ} {f : C.M →+ D.M}
  {x : C.M} {d e : ℝ} {a t₀ u₀ t u s : TiltInt p}
  (T : Thin l k f)

include T

/-- Finite step comparison. Same `z` works for both tests. -/
private theorem compare_all (powers : Powers p l k m n h w)
    (hx : x ∈ C.L d e) (ht : Branch t u) (hs : s ≠ 0) :
    ∃ z : D.M, ∀ c, Branch (t-c*s) u →
      ∃ v' ∈ D.L (l*d) (l*e), Mute v' ∧
        gap t u ^ h • f (X c ^ m • x) - X c ^ n • z =
          gap (t-c*s) u ^ w • v' := by
  obtain ⟨r,hr⟩ := v_real hs
  obtain ⟨y,hy,rfl⟩ := T.src.xpre hr hx m
  obtain ⟨z,hz,mz,ez⟩ := T.send ht hy powers.m_ok powers.w_ok powers.shorter
  have hzz : X s ^ n • z ∈ D.L (l*d) (l*e) := by
    have k := (T.dst.xp_iff hr n).mpr hz
    rwa [powers.scaled, show l*(d-m*r)+l*m*r = l*d by ring] at k
  refine ⟨X s ^ n • z, fun c hc => ?_⟩
  obtain ⟨z',hz',mz',ez'⟩ := T.send hc hy powers.m_ok powers.w_ok powers.shorter
  let v' := gap (t-c*s) u ^ h • z - gap t u ^ h • z'
  -- Compare source and target powers, using the reserved h to
  -- complete the propagated powers to a full Frobenius power.
  have eqn :
      gap t u ^ h • f (X c ^ m • X s ^ m • y) - X c ^ n • X s ^ n • z =
        gap (t-c*s) u ^ w • v' := by
    rw [← mul_smul, ← T.dead.replace hy (compare t u c s powers.source),
      sub_smul, map_sub, ez, ez', ← mul_smul (X c ^ n),
      ← mz.replace (compare t u c s powers.target), ← powers.split]
    dsimp only [v']
    module
  refine ⟨v', ?_, (mz.smul _).sub (mz'.smul _), eqn⟩
  -- Right-hand side landed in the original (deeper) lattice, so v' did too.
  apply (T.dst.branch hc).pow w
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hz'))
  rw [← eqn]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (T.lat (Submodule.smul_mem _ _ hx)))
    (Submodule.smul_mem _ _ hzz)

private theorem compare_limit (powers : Powers p l k m n h w)
    (hx : x ∈ C.L d e) (hc : Cluster a t₀ u₀) :
    gap t₀ u₀ ^ h • (f (X a ^ m • x) - X a ^ n • f x) ∈
      gap t₀ u₀ ^ w • D.L (l*d) (l*e) := by
  apply T.dst.closed
  intro R
  let L := D.L (l*d) (l*e)
  let S := gap t₀ u₀ ^ w • L ⊔ D.E R
  have hs : D.E R ≤ S := le_sup_right
  obtain ⟨t,u,s,hs0,b,ht,hu,branches⟩ := hc (max (R-l*d) (R-l*e))
  obtain ⟨z, hz⟩ := T.compare_all powers hx b hs0
  rw [WithTop.coe_max, max_le_iff] at ht hu
  have cmp (c : TiltInt p) (hc : c = 1 ∨ c = a) :
      gap t₀ u₀ ^ h • f (X c ^ m • x) - X c ^ n • z ∈ S := by
    obtain ⟨bc,hc⟩ := branches c hc
    rw [WithTop.coe_max, max_le_iff] at hc
    obtain ⟨v', hv, mv, eqn⟩ := hz c bc
    have moved : gap (t-c*s) u ^ w • v' ∈ S := by
      have h0 : gap t₀ u₀ ^ w • v' ∈ S :=
        (show _ ≤ S from le_sup_left) (in_image.mpr ⟨_, hv, rfl⟩)
      simpa using S.add_mem (hs (T.dst.near_gap hv mv hc.1 hu.2 w)) h0
    rw [← eqn] at moved
    have hy := Submodule.smul_mem _ (X c ^ m) hx
    have near := hs (T.dst.near_gap (T.lat hy) (T.dead.mute hy) ht.1 hu.2 h)
    simpa using S.sub_mem moved near
  have base := cmp 1 (Or.inl rfl)
  rw [map_one, one_pow, one_pow, one_smul, one_smul] at base
  have k := S.sub_mem (cmp a (Or.inr rfl)) (S.smul_mem (X a ^ n) base)
  rw [smul_sub, smul_comm, sub_sub_sub_cancel_right] at k
  rwa [smul_sub]

private theorem ratio (powers : Powers p l k m n h w)
    (hx : x ∈ C.L d e) (ha : Ratio a) :
    f (X a ^ m • x) = X a ^ n • f x := by
  obtain ⟨r,t,u,hr,ht,hu,hi,clusters⟩ := ha
  have hy := Submodule.smul_mem _ (X a ^ m) hx
  have head := Submodule.sub_mem _ (T.lat hy) (Submodule.smul_mem _ (X a ^ n) (T.lat hx))
  apply sub_eq_zero.mp
  apply T.dst.intersect hr ht hu hi head ((T.dead.mute hy).sub ((T.dead.mute hx).smul _))
  intro i
  exact T.dst.divide (T.dst.detect hr ht (hu i)) head
    (T.compare_limit powers hx (clusters i)) powers.room

omit T in
private theorem phi_iter (a : TiltInt p) (j : ℕ) :
    (TiltInt.phi ^ (j:ℤ)) a = a ^ ((p:ℕ)^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show ((j+1 : ℕ):ℤ) = 1+j by omega, zpow_add, RingAut.mul_apply, zpow_one,
      ih, TiltInt.phi_apply, ← pow_mul, pow_succ]

omit T in
private theorem exponents (k : ℕ) (q : ℤ) :
    ∃ i j h w : ℕ, Powers p ((p:ℝ)^q) k ((p:ℕ)^i) ((p:ℕ)^j) h w ∧ q + i = j := by
  let i := k + 2 + (-q).toNat
  let j := k + 2 + q.toNat
  have ij : q + i = (j:ℤ) := by dsimp [i,j]; omega
  have eqn : ↑((p:ℕ)^j) = (p:ℝ)^q * ↑((p:ℕ)^i) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← zpow_natCast, ← ij, zpow_add₀, zpow_natCast]
    exact_mod_cast p.2.ne_zero
  have big : 2 * (p:ℕ)^k < (p:ℕ)^j := calc
    _ < (p:ℕ)^2 * (p:ℕ)^k := by
      have := p.2.two_le
      exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (pow_pos p.2.pos _)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right p.2.pos (by dsimp [j]; omega)
  refine ⟨i,j,(p:ℕ)^k,(p:ℕ)^j - (p:ℕ)^k, ⟨⟨_, rfl⟩, ⟨_, rfl⟩, eqn,
    pow_dvd_pow _ (by dsimp [i]; omega),
    Nat.dvd_sub (pow_dvd_pow _ (by dsimp [j]; omega)) dvd_rfl,
    ?_, by omega, by omega⟩, ij⟩
  rw [← eqn, Nat.cast_lt]
  exact Nat.sub_lt (pow_pos p.2.pos _) (pow_pos p.2.pos _)

theorem aligned {q : ℤ} (hl : l = (p:ℝ)^q)
    (h : ∀ (a : TiltInt p) (s : ℝ), ∃ b, ↑s ≤ v (b-a) ∧ Ratio b)
    (hx : x ∈ C.L d e) (a : TiltInt p) :
    f (X a • x) = X ((TiltInt.phi ^ q) a) • f x := by
  subst l
  obtain ⟨i,j,_,_,powers,hq⟩ := exponents (p := p) k q
  obtain ⟨a, rfl⟩ := (TiltInt.phi ^ (i:ℤ)).surjective a
  rw [← RingAut.mul_apply, ← zpow_add, hq, phi_iter, phi_iter, map_pow, map_pow]
  apply T.of_close hx
  intro s
  obtain ⟨b,hv,hb⟩ := h a s
  exact ⟨_, hv, T.ratio powers hx hb⟩

end Thin
end BSD.P3.Timepiece.R

end OAI.NumberTheory.BirchSwinnertonDyer

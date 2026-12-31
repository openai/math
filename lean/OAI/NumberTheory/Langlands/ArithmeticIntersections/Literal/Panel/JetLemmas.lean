module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Jet

/-!
# Working with sheet jets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

/-!
## Interchanging jets in separately analytic functions
-/

section

open Study Polynomial

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

namespace Pin

variable {b : Pin p} {x y : Pt P} {f : Pt P → Cp p} {M : ℝ}
local notation "D" => diskArena K

/-- Separately analytic on two banks of disks. -/
structure Bi (b : Pin p) (x y : Pt P) (f : Pt P → Pt P → K) (M : ℝ) : Prop where
  left (w) : dist w y ≤ ‖b.a‖ → b.Small x (fun v => f v w) M
  right (v) : dist v x ≤ ‖b.a‖ → b.Small y (f v) M

variable {F : Pt P → Pt P → Cp p}

lemma Bi.swap (h : b.Bi x y F M) : b.Bi y x (fun w v => F v w) M :=
  ⟨h.right,h.left⟩

lemma Bi.small_coef (h : b.Bi x y F M) (n : ℕ) :
    b.Small x (fun v => b.coef y (F v) n) (M * b.R ^ n) :=
  ⟨reg_coef (fun _ => h.right _ (b.ball_mem ..))
    (fun _ => (h.left _ (b.ball_mem ..)).reg) _,
    fun _ hv => (h.right _ hv).coef n⟩

lemma Bi.small_jet (h : b.Bi x y F M) {c : K} (hc : ‖c‖ ≤ 1) (n i : ℕ) :
    b.Small x (fun v => b.jet y c n (F v) i) (M * b.R ^ n) :=
  ⟨reg_jet (reg_const _ y) (fun _ => h.right _ (b.ball_mem ..))
    (fun _ => (h.left _ (b.ball_mem ..)).reg) ..,
    fun _ hv => (h.right _ hv).jet hc n i⟩

lemma coef_congr {g : Pt P → K} (h : ∀ w, dist w x ≤ ‖b.a‖ → f w = g w) (n : ℕ) :
    b.coef x f n = b.coef x g n := by
  simp only [coef, h _ (b.ball_mem ..)]

lemma jet_congr {g : Pt P → K} (h : ∀ w, dist w x ≤ ‖b.a‖ → f w = g w)
    (c : K) (n i : ℕ) : b.jet x c n f i = b.jet x c n g i := by
  simp only [jet, coef_congr h]

lemma coef_sum {ι : Type*} {s : Finset ι} {f : ι → Pt P → K} (h : ∀ i ∈ s, b.On x (f i))
    (n : ℕ) :
    b.coef x (fun v => ∑ i ∈ s, f i v) n = ∑ i ∈ s, b.coef x (f i) n := by
  simp only [coef, diskCoeff_sum h, Finset.sum_div]

lemma coef_mul_const (hf : b.On x f) (c : K) (n : ℕ) :
    b.coef x (fun v => f v * c) n = b.coef x f n * c := by
  rw [coef,diskCoeff_mul_const hf,coef]
  ring

lemma jet_mul_const (hf : b.On x f) (d c : K) (n i : ℕ) :
    b.jet x c n (fun v => f v * d) i = b.jet x c n f i * d := by
  simp only [jet,coef_mul_const hf, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

lemma Bi.coef_comm (h : b.Bi x y F M) (m n : ℕ) :
    b.coef x (fun v => b.coef y (F v) n) m = b.coef y (fun w => b.coef x (fun v => F v w) m) n := by
  have hyr t := (h.right _ (b.ball_mem x t)).reg
  have hxr t := (h.left _ (b.ball_mem y t)).reg
  have hb t s := (h.right _ (b.ball_mem x t)).ball s
  simp only [coef, div_eq_mul_inv]
  rw [diskCoeff_mul_const ((D).reg_diskCoeff hyr hxr hb n),
    diskCoeff_mul_const ((D).reg_diskCoeff hxr hyr (fun s t => hb t s) m),
    diskCoeff_comm hyr hxr hb, mul_right_comm]

lemma Bi.coef_jet (h : b.Bi x y F M) (c : K) (m n i : ℕ) :
    b.coef x (fun v => b.jet y c n (F v) i) m =
      b.jet y c n (fun w => b.coef x (fun v => F v w) m) i := by
  simp only [jet]
  rw [coef_sum]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [coef_mul_const (h.small_coef j).reg, h.coef_comm]
  · exact fun j _ => (D).mul (h.small_coef j).reg ((D).const _)

lemma Bi.jet_comm (h : b.Bi x y F M) (c d : K) (m n i j : ℕ) :
    b.jet x c m (fun v => b.jet y d n (F v) j) i =
      b.jet y d n (fun w => b.jet x c m (fun v => F v w) i) j := by
  conv_rhs => rw [jet]
  rw [jet]
  simp only [h.coef_jet,h.swap.coef_jet]
  simp only [jet,h.coef_comm,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm ..

end Pin
end Panel

end

/-!
## Two Taylor identities
-/

section

open Study Polynomial

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

namespace Pin

variable {b : Pin p} {x y : Pt P} {f : Pt P → Cp p} {M : ℝ}
local notation "D" => diskArena K

lemma coef_sub {g} (hf : b.On x f) (hg : b.On x g) (n : ℕ) :
    b.coef x (fun v => f v - g v) n = b.coef x f n - b.coef x g n := by
  rw [coef,diskCoeff_sub hf hg,sub_div]
  rfl

private lemma diskCoeff_tmul {g : DiskPt K → K} (hg : (D).Reg g) (n : ℕ) :
    diskCoeff (fun t => g t * t.val) n =
    if 0 < n then diskCoeff g (n-1) else 0 := by
  rw [diskCoeff_mul hg disk_reg_val]
  cases n with
  | zero => simp [diskCoeff_val]
  | succ n =>
    rw [Finset.sum_eq_single (n,1)]
    · simp [diskCoeff_val]
    · rintro ⟨i,j⟩ h hn
      simp at h hn
      simp [diskCoeff_val, show j ≠ 1 by omega]
    · simp

lemma coef_tmul (hf : b.On x f) (n : ℕ) :
    b.coef x (fun v => f v * (v.z-x.z)) n =
    if 0 < n then b.coef x f (n-1) else 0 := by
  rw [coef]
  simp only [ball_z, add_sub_cancel_left, mul_left_comm _ b.a]
  rw [diskCoeff_const_mul _ ((D).mul hf disk_reg_val), diskCoeff_tmul hf]
  cases n with
  | zero => simp
  | succ n => simp [coef,pow_succ',mul_div_mul_left _ _ b.nz]

lemma telescope (hf : b.On x f) (z : K) {g}
    (hg : ∀ v, dist v x ≤ ‖b.a‖ → g v = f v * (z-v.z)) (i : ℕ) :
    ∑ j ∈ Finset.range (i+1), b.coef x g j * (z-x.z) ^ j =
      b.coef x f i * (z-x.z) ^ (i+1) := by
  have eq j : b.coef x g j =
      b.coef x f j * (z-x.z) - if 0 < j then b.coef x f (j-1) else 0 := by
    rw [← coef_tmul hf, ← coef_mul_const hf, ← coef_sub]
    · exact coef_congr (fun v h => by rw [hg v h]; ring) _
    · exact (D).mul hf ((D).const _)
    · exact (D).mul hf ((D).sub (b.reg_ball x).1 ((D).const _))
  induction i with
  | zero => simp [eq]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, eq, ite_eq_left (by omega), Nat.add_sub_cancel,
      pow_succ _ (i+1)]
    ring

lemma coef_eq {g} (hf : b.On x f) (hg : b.On x g) {n : ℕ}
    (ht : ∀ t : DiskPt K, dist (f (b.ball x t)) (g (b.ball x t)) ≤ M * ‖t.val‖ ^ n)
    {i : ℕ} (hi : i < n) : b.coef x f i = b.coef x g i := by
  rw [coef,coef,eq_diskCoeff hf hg ht hi]

lemma coef_power (c : K) (n i : ℕ) :
    b.coef x (fun v => (v.z-c)^n) i = shiftCoeff (x.z-c) n i := by
  rw [coef,show (fun t => ((b.ball x t).z-c)^n) =
      (fun t => (b.a * t.val + (x.z-c))^n) by funext; rw [ball_z]; ring,
    diskCoeff_power,mul_div_cancel_right₀ _ (pow_ne_zero _ b.nz)]

lemma coef_zero (i : ℕ) : b.coef x (fun _ => 0) i = 0 := by simp [coef,diskCoeff_const]

end Pin
end Panel

end

/-!
## Thin variation of jet matrices

Across a tiny disk, the difference of two jets of length n in fixed
coordinates is approximately low rank, both on the source and target sides.
The error decays exponentially with the rank budget. Both spans only
depend on the anchor, not the second point.

Key estimate: approximating the coefficient i<n by the translate of the
Taylor polynomial truncated at s≥n made at a nearby point has error
gaining s−n powers of the small radius ratio. Apply two ways.

-/

section

open Study Polynomial

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

namespace Pin

variable {b : Pin p} {x y : Pt P} {f : Pt P → Cp p} {M : ℝ}
local notation "D" => diskArena K

lemma Small.compare (h : b.Small x f M) (hy : b.On y f) (t : Pin p)
    (hd : dist y x ≤ ‖b.a‖ * ‖t.a‖)
    {i n s d : ℕ} (hi : i ≤ n) (hs : i + d ≤ s) :
    dist (b.coef y f i) (b.jet x y.z s f i) ≤ M * b.R ^ n * ‖t.a‖ ^ d := by
  let T (u : DiskPt K) :=
    ∑ j ∈ Finset.range s, b.coef x f j * (b.a * u.val + (y.z-x.z))^j
  have ry := (D).add ((D).mul ((D).const b.a) disk_reg_val) ((D).const (y.z-x.z))
  have rj j := (D).mul ((D).const (b.coef x f j)) ((D).pow ry j)
  have rt : (D).Reg T := (D).sum (fun j _ => rj j)
  have eq : diskCoeff T i = b.jet x y.z s f i * b.a ^ i := by
    rw [diskCoeff_sum (fun j _ => rj j), Pin.jet, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [diskCoeff_const_mul _ ((D).pow ry _), diskCoeff_power, mul_assoc]
  have bound u (hu : ‖(u : DiskPt K).val‖ ≤ ‖t.a‖) :
      ‖f (b.ball y u) - T u‖ ≤ M * ‖t.a‖ ^ s := by
    have hdu : dist (b.ball y u) x ≤ ‖b.a‖ * ‖t.a‖ :=
      (dist_triangle_max _ y _).trans (max_le (by rw [dist_ball]; gcongr) hd)
    obtain ⟨v,hv⟩ := b.exists_ball (hdu.trans (mul_le_of_le_one_right b.pos.le t.lt_one.le))
    rw [← hv, dist_ball] at hdu
    have ht := h.tail v s
    rw [hv,ball_z,show y.z + b.a * u.val - x.z = b.a * u.val + (y.z-x.z) by ring] at ht
    rw [← dist_eq_norm]
    exact ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((mul_le_mul_iff_right₀ b.pos).mp hdu) s) h.nonneg)
  have hc := diskCoeff_radius ((D).sub hy rt) t.lt_one bound i
  have hc' := hc.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one t.pos.le t.lt_one.le (show d+i ≤ s by omega)) h.nonneg)
  rw [diskCoeff_sub hy rt, eq, pow_add, ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos t.pos i)] at hc'
  rw [Pin.coef, dist_eq_norm, div_sub' (pow_ne_zero i b.nz), mul_comm (b.a^i),
    norm_div, norm_pow, div_eq_mul_inv, ← inv_pow, mul_right_comm M]
  exact mul_le_mul hc' (pow_le_pow_right₀ b.R_ge hi) (by positivity)
    (mul_nonneg h.nonneg (by positivity))

lemma forward (hx : b.On x f) (hy : b.Small y f M) (t : Pin p)
    (hd : dist y x ≤ ‖b.a‖ * ‖t.a‖) {c : K} (hc : ‖c‖ ≤ 1)
    {n d : ℕ} (hn : d ≤ n) (i : ℕ) :
    dist (b.jet y c n f i - b.jet x c n f i)
      (∑ j ∈ Finset.range d,
        (b.jet y x.z n f (n-d+j) - b.jet x x.z n f (n-d+j)) *
        shiftCoeff (c-x.z) (n-d+j) i)
      ≤ M * b.R ^ n * ‖t.a‖ ^ d := by
  let g (j : ℕ) := (b.jet y x.z n f j - b.jet x x.z n f j) * shiftCoeff (c-x.z) j i
  have eq : b.jet y c n f i - b.jet x c n f i = ∑ j ∈ Finset.range (n-d+d), g j := by
    rw [b.jet_shift (x:=y) c x.z, b.jet_shift (x:=x) c x.z, ← Finset.sum_sub_distrib,
      Nat.sub_add_cancel hn]
    simp [g,sub_mul]
  change dist _ (∑ j ∈ Finset.range d, g (n-d+j)) ≤ _
  rw [eq, Finset.sum_range_add, dist_eq_norm, add_sub_cancel_right]
  have := hy.nonneg
  have := b.R_pos
  apply Ultra.sum (by positivity)
  intro j hj
  rw [Finset.mem_range] at hj
  refine Ultra.right ?_ (norm_shiftCoeff (Ultra.sub hc x.norm_z) ..)
  rw [b.jet_center (x:=x) (by omega : j < n), ← dist_eq_norm, dist_comm]
  exact hy.compare hx t ((dist_comm ..).trans_le hd) (by omega) (by omega)

def mix (x y : Pt P) (c : K) (n i j : ℕ) : K :=
  ∑ k ∈ Finset.range n, shiftCoeff (y.z-x.z) j k * shiftCoeff (c-y.z) k i

lemma mix_mem {E : Subfield K} (hx : Over E x) (hy : Over E y) {c : K} (hc : c ∈ E)
    (n i j : ℕ) : mix x y c n i j ∈ E :=
  sum_mem (fun _ _ => E.mul_mem (shiftCoeff_mem (E.sub_mem hy.1 hx.1) ..)
    (shiftCoeff_mem (E.sub_mem hc hy.1) ..))

lemma backward (hx : b.Small x f M) (hy : b.On y f) (t : Pin p)
    (hd : dist y x ≤ ‖b.a‖ * ‖t.a‖) {c : K} (hc : ‖c‖ ≤ 1) (n d i : ℕ) :
    dist (b.jet y c n f i - b.jet x c n f i)
      (∑ j ∈ Finset.range d, b.coef x f (n+j) * mix x y c n i (n+j))
      ≤ M * b.R ^ n * ‖t.a‖ ^ d := by
  have eq :
      b.jet x c n f i + ∑ j ∈ Finset.range d, b.coef x f (n+j) * mix x y c n i (n+j)
        = ∑ k ∈ Finset.range n, b.jet x y.z (n+d) f k * shiftCoeff (c-y.z) k i := by
    rw [b.jet_shift c y.z]
    simp only [jet, Finset.sum_range_add, add_mul, Finset.sum_add_distrib, add_right_inj,
      mix, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [dist_eq_norm, ← sub_add_eq_sub_sub, eq, jet, ← Finset.sum_sub_distrib]
  have := hx.nonneg
  have := b.R_pos
  apply Ultra.sum (by positivity)
  intro k hk
  rw [Finset.mem_range] at hk
  rw [← sub_mul]
  refine Ultra.right ?_ (norm_shiftCoeff (Ultra.sub hc y.norm_z) ..)
  rw [← dist_eq_norm]
  exact hx.compare hy t hd hk.le (by omega)

end Pin
end Panel

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

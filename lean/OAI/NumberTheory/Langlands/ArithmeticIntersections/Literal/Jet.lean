module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Disk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.PolyBound

/-!
# Sheet jets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

/-!
## Coefficient tools for Taylor jets on disks
-/

section

open Polynomial

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [IsAlgClosed K] {f g : DiskPt K → K}
local notation "D" => diskArena K

lemma diskCoeff_sub (hf : (D).Reg f) (hg : (D).Reg g) (i : ℕ) :
    diskCoeff (fun x => f x - g x) i = diskCoeff f i - diskCoeff g i := by
  rw [eq_sub_iff_add_eq, ← diskCoeff_add ((D).sub hf hg) hg]
  simp

lemma diskCoeff_const_mul (b : K) (hf : (D).Reg f) (i : ℕ) :
    diskCoeff (fun x => b * f x) i = b * diskCoeff f i := by
  rw [diskCoeff_mul ((D).const b) hf, Finset.sum_eq_single (0, i)]
  · simp [diskCoeff_const]
  · rintro ⟨j,k⟩ h hn
    simp at h hn
    simp [diskCoeff_const, show j ≠ 0 by omega]
  · simp

lemma diskCoeff_mul_const (hf : (D).Reg f) (b : K) (i : ℕ) :
    diskCoeff (fun x => f x * b) i = diskCoeff f i * b := by
  simp only [mul_comm _ b]
  exact diskCoeff_const_mul b hf i

lemma diskCoeff_sum {ι : Type*} {s : Finset ι} {f : ι → DiskPt K → K}
    (hf : ∀ j ∈ s, (D).Reg (f j)) (i : ℕ) :
    diskCoeff (fun x => ∑ j ∈ s, f j x) i = ∑ j ∈ s, diskCoeff (f j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diskCoeff_const]
  | insert j s h ih =>
    simp only [Finset.sum_insert h]
    have hr : ∀ j ∈ s, (D).Reg (f j) := fun j hj => hf j (by simp [hj])
    rw [diskCoeff_add (hf j (by simp)) ((D).sum hr), ih hr]

lemma diskCoeff_val_pow (m n : ℕ) :
    diskCoeff (fun x : DiskPt K => x.val ^ m) n = if m = n then 1 else 0 := by
  simpa [coeff_X_pow,eq_comm] using diskCoeff_poly (X ^ m : K[X]) n

/-- Finite Taylor sum. -/
lemma diskCoeff_taylor (a : ℕ → K) (m n : ℕ) :
    diskCoeff (fun x : DiskPt K => ∑ i ∈ Finset.range m, a i * x.val ^ i) n =
      if n < m then a n else 0 := by
  rw [diskCoeff_sum (fun _ _ => (D).mul ((D).const _) ((D).pow disk_reg_val _))]
  simp [diskCoeff_const_mul _ ((D).pow disk_reg_val _), diskCoeff_val_pow]

lemma dist_diskCoeff (hf : (D).Reg f) (hg : (D).Reg g) {c : ℝ} (hb : ∀ x, dist (f x) (g x) ≤ c)
    (n : ℕ) : dist (diskCoeff f n) (diskCoeff g n) ≤ c := by
  rw [dist_eq_norm, ← diskCoeff_sub hf hg]
  exact diskCoeff_bound ((D).sub hf hg) (by simpa [dist_eq_norm] using hb) n

lemma diskCoeff_radius (hf : (D).Reg f) {a : K} (ha : ‖a‖ < 1)
    {c : ℝ} (hb : ∀ x : DiskPt K, ‖x.val‖ ≤ ‖a‖ → ‖f x‖ ≤ c) (n : ℕ) :
    ‖diskCoeff f n‖ * ‖a‖ ^ n ≤ c := by
  obtain ⟨b,bf⟩ := (D).bdd hf
  let z : DiskPt K := ⟨0,by simp⟩
  have pc := (norm_nonneg _).trans (hb z (by simp [z]))
  have pb := (norm_nonneg _).trans (bf z)
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha).const_mul b
  rw [mul_zero] at hh
  obtain ⟨m,hm,hn⟩ := ((hh.eventually (gt_mem_nhds (pc.trans_lt hd))).and (eventually_gt_atTop n)).exists
  rw [← norm_pow, ← norm_mul, ← ite_eq_left (show n < m from hn) (t := diskCoeff f n * a ^ n) (e := 0),
    ← diskCoeff_taylor (fun i => diskCoeff f i * a ^ i) m n]
  apply diskCoeff_bound ((D).sum (fun _ _ => (D).mul ((D).const _) ((D).pow disk_reg_val _)))
  intro x
  simp only [mul_assoc, ← mul_pow]
  have hx : ‖a * x.val‖ ≤ ‖a‖ := Ultra.right le_rfl x.property
  let y : DiskPt K := ⟨_,hx.trans ha.le⟩
  apply Ultra.via _ ((hb y hx).trans hd.le)
  rw [dist_comm]
  exact (diskCoeff_tail hf bf y m).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx m) pb).trans hm.le)

lemma eq_diskCoeff (hf : (D).Reg f) (hg : (D).Reg g)
    {c : ℝ} {m : ℕ} (hb : ∀ x, dist (f x) (g x) ≤ c * ‖x.val‖ ^ m)
    {n : ℕ} (hn : n < m) : diskCoeff f n = diskCoeff g n := by
  rw [← dist_le_zero, dist_eq_norm, ← diskCoeff_sub hf hg]
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨a,pa,ha⟩ := NormedField.exists_norm_lt K (lt_min zero_lt_one
    (div_pos hε (by positivity : 0 < |c|+1)))
  obtain ⟨ha,h⟩ := lt_min_iff.mp ha
  rw [← mul_le_mul_iff_left₀ (pow_pos pa n)]
  apply diskCoeff_radius ((D).sub hf hg) ha
  intro x hx
  rw [← dist_eq_norm]
  refine (hb x).trans ?_
  calc
    _ ≤ (|c|+1) * ‖a‖ ^ m := mul_le_mul (by linarith [le_abs_self c]) (by gcongr)
      (by positivity) (by positivity)
    _ ≤ (|c|+1) * ‖a‖ ^ (n+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one pa.le ha.le hn) (by positivity)
    _ ≤ _ := by rw [pow_succ', ← mul_assoc]; gcongr; exact ((lt_div_iff₀' (by positivity)).mp h).le

lemma diskCoeff_comm {f : DiskPt K → DiskPt K → K}
    (hy : ∀ x, (D).Reg (f x)) (hx : ∀ y, (D).Reg (fun x => f x y))
    {c : ℝ} (hb : ∀ x y, ‖f x y‖ ≤ c) (m n : ℕ) :
    diskCoeff (fun x => diskCoeff (f x) n) m =
      diskCoeff (fun y => diskCoeff (fun x => f x y) m) n := by
  have hr := (D).reg_diskCoeff hx hy (fun y x => hb x y)
  rw [← ite_eq_left (Nat.lt_succ_self m) (t := diskCoeff _ n) (e := 0),
    ← diskCoeff_taylor (fun i => diskCoeff (fun y => diskCoeff (fun x => f x y) i) n) (m+1)]
  apply eq_diskCoeff ((D).reg_diskCoeff hy hx hb n)
    ((D).sum (fun i _ => (D).mul ((D).const _) ((D).pow disk_reg_val _))) (c := c)
    (m := m+1) _ (by omega)
  intro x
  have h := dist_diskCoeff (hy x)
    ((D).sum (fun i (_ : i ∈ Finset.range (m+1)) => (D).mul (hr i) ((D).const (x.val ^ i))))
    (fun y => diskCoeff_tail (hx y) (fun x => hb x y) x (m+1)) n
  rw [diskCoeff_sum (fun i _ => (D).mul (hr i) ((D).const _))] at h
  simp only [diskCoeff_mul_const (hr _)] at h
  exact h

end

/-!
## Change of polynomial origin
-/

section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Coefficient of `t^i` in `(t+a)^m`. -/
def shiftCoeff (a : K) (m i : ℕ) : K :=
  a ^ (m-i) * m.choose i

omit [IsUltrametricDist K] in
lemma shiftCoeff_eq_zero (a : K) {m i : ℕ} (h : m < i) : shiftCoeff a m i = 0 := by
  simp [shiftCoeff,Nat.choose_eq_zero_of_lt h]

omit [IsUltrametricDist K] in
lemma shiftCoeff_zero (m i : ℕ) : shiftCoeff (0 : K) m i = if i = m then 1 else 0 := by
  rcases lt_trichotomy m i with h|rfl|h
  · simp [shiftCoeff_eq_zero _ h,h.ne']
  · simp [shiftCoeff]
  · simp [shiftCoeff,h.ne,zero_pow (by omega : m - i ≠ 0)]

lemma norm_shiftCoeff {a : K} (ha : ‖a‖ ≤ 1) (m i : ℕ) : ‖shiftCoeff a m i‖ ≤ 1 :=
  Ultra.right (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha)
    (IsUltrametricDist.norm_natCast_le_one ..)

omit [IsUltrametricDist K] in
lemma shiftCoeff_mem {E : Subfield K} {a : K} (ha : a ∈ E) (m i : ℕ) :
    shiftCoeff a m i ∈ E :=
  E.mul_mem (E.pow_mem ha _) (natCast_mem _ _)

omit [IsUltrametricDist K] in
lemma Arena.reg_shiftCoeff {Ω : Type*} (A : Arena K Ω) {f} (hf : A.Reg f) (m i : ℕ) :
    A.Reg (fun x => shiftCoeff (f x) m i) :=
  A.mul (A.pow hf _) (A.const _)

omit [IsUltrametricDist K] in
lemma shift_eval (t a : K) {m n : ℕ} (hm : m < n) :
    ∑ i ∈ Finset.range n, shiftCoeff a m i * t ^ i = (t + a) ^ m := by
  rw [← Finset.sum_subset (Finset.range_mono (show m+1 ≤ n from hm)), add_pow]
  · exact Finset.sum_congr rfl fun i _ => by rw [shiftCoeff]; ring
  · intro i _ h
    rw [shiftCoeff_eq_zero _ (Nat.lt_of_succ_le (by simpa using h)), zero_mul]

variable [CompleteSpace K] [IsAlgClosed K]
local notation "D" => diskArena K

lemma diskCoeff_power (b a : K) (m i : ℕ) :
    diskCoeff (fun t => (b * t.val + a) ^ m) i = shiftCoeff a m i * b ^ i := by
  rw [show (fun t : DiskPt K => (b * t.val + a) ^ m) =
      (fun t => ∑ j ∈ Finset.range (m+i+1), (shiftCoeff a m j * b ^ j) * t.val ^ j) by
      funext t
      simp only [mul_assoc, ← mul_pow]
      exact (shift_eval _ _ (by omega)).symm,
    diskCoeff_taylor, ite_eq_left (by omega)]

lemma diskCoeff_shift (a : K) (m i : ℕ) :
    diskCoeff (fun t => (t.val + a) ^ m) i = shiftCoeff a m i := by
  simpa using diskCoeff_power 1 a m i

lemma shiftCoeff_add (a b : K) {m n : ℕ} (hm : m < n) (i : ℕ) :
    shiftCoeff (a+b) m i = ∑ j ∈ Finset.range n, shiftCoeff a m j * shiftCoeff b j i := by
  rw [← diskCoeff_shift, show (fun t : DiskPt K => (t.val + (a+b)) ^ m) =
      (fun t => ∑ j ∈ Finset.range n, shiftCoeff a m j * (t.val+b)^j) by
      funext t
      rw [shift_eval _ _ hm, add_comm a b, add_assoc],
    diskCoeff_sum (fun _ _ => (D).mul ((D).const _)
      ((D).pow ((D).add disk_reg_val ((D).const _)) _))]
  exact Finset.sum_congr rfl fun j _ => by
    rw [diskCoeff_const_mul _ ((D).pow ((D).add disk_reg_val ((D).const _)) _), diskCoeff_shift]

end

/-!
## Sheet Taylor coefficients and fixed-coordinate jets
-/

section

open Study Polynomial

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

/-- Disk scaling factor used to take jets. -/
structure Pin (p : ℕ) [Fact p.Prime] where
  a : Cp p
  alg : a ∈ algField p
  pos : 0 < ‖a‖
  le : ‖a‖ ≤ 3/4

lemma pin_small (p : ℕ) [Fact p.Prime] {r : ℝ} (hr : 0 < r) : ∃ b : Pin p, ‖b.a‖ < r := by
  obtain ⟨z,hz,h⟩ := NormedField.exists_norm_lt (Cp p) (lt_min hr (show (0:ℝ) < 3/4 by norm_num))
  obtain ⟨a,ha,hd⟩ := exists_alg z hz
  rw [dist_comm] at hd
  rw [← Ultra.norm_eq hd] at hz h
  exact ⟨⟨a,ha,hz,(lt_min_iff.mp h).2.le⟩,(lt_min_iff.mp h).1⟩

namespace Pin

variable (b : Pin p)
local notation "D" => diskArena K

lemma nz : b.a ≠ 0 := norm_pos_iff.mp b.pos

lemma lt_one : ‖b.a‖ < 1 := b.le.trans_lt (by norm_num)

def R : ℝ := ‖b.a‖⁻¹

lemma R_ge : 1 ≤ b.R := (one_lt_inv₀ b.pos |>.mpr b.lt_one).le

lemma R_pos : 0 < b.R := zero_lt_one.trans_le b.R_ge

def ball (x : Pt P) (t : DiskPt K) : Pt P :=
  move x (x.z + b.a * t.val) (by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact Ultra.right b.le t.property)

lemma ball_z (x : Pt P) (t : DiskPt K) : (b.ball x t).z = x.z + b.a * t.val := rfl

lemma dist_ball (x : Pt P) (t : DiskPt K) :
    dist (b.ball x t) x = ‖b.a‖ * ‖t.val‖ := by
  rw [ball, dist_move, dist_eq_norm, add_sub_cancel_left, norm_mul]

lemma ball_mem (x : Pt P) (t : DiskPt K) : dist (b.ball x t) x ≤ ‖b.a‖ := by
  rw [dist_ball]
  exact mul_le_of_le_one_right b.pos.le t.property

lemma exists_ball {x y : Pt P} (h : dist y x ≤ ‖b.a‖) : ∃ t, b.ball x t = y := by
  let t : DiskPt K := ⟨(y.z-x.z)/b.a, by
    rw [norm_div, div_le_one b.pos, ← dist_eq_norm]
    exact (dist_z ..).trans h⟩
  refine ⟨t,dist_eq_zero.mp ?_⟩
  rw [dist_small ((IsUltrametricDist.dist_triangle_max _ x _).trans
    ((max_le (b.ball_mem x t) ((dist_comm ..).trans_le h)).trans b.le)), ball_z]
  simp [t,mul_div_cancel₀ _ b.nz]

lemma reg_ball (x : Pt P) : Reg D (b.ball x) :=
  (reg_const _ x).move ((D).add ((D).const _) ((D).mul ((D).const _) disk_reg_val)) _

lemma reg_ball_at {Ω : Type*} {A : Arena K Ω} {x : Ω → Pt P}
    (hx : Reg A x) (t : DiskPt K) : Reg A (fun s => b.ball (x s) t) :=
  hx.move (A.add hx.1 (A.const _)) _

structure FieldOK (b : Pin p) (P : Panel p) (E : Subfield (Cp p)) : Prop extends BaseField P E where
  scale : b.a ∈ E

lemma fieldOK (P : Panel p) : ∀ᶠ E in stages p, b.FieldOK P E := by
  filter_upwards [baseField P, stages_mem b.alg] with E h₁ h₂
  exact ⟨h₁,h₂⟩

-- Scaled Taylor coefficient.
def coef (x : Pt P) (f : Pt P → K) (n : ℕ) : K :=
  diskCoeff (fun t => f (b.ball x t)) n / b.a ^ n

-- Jet in fixed polynomial coordinates centered at c.
def jet (x : Pt P) (c : K) (n : ℕ) (f : Pt P → K) (i : ℕ) : K :=
  ∑ j ∈ Finset.range n, b.coef x f j * shiftCoeff (c-x.z) j i

/-- `f` regular on the sheet disk at x. -/
def On (x : Pt P) (f : Pt P → K) : Prop :=
  (D).Reg (fun t => f (b.ball x t))

/-- Regular on the disk, with bound. -/
structure Small (x : Pt P) (f : Pt P → K) (M : ℝ) : Prop where
  reg : b.On x f
  bound (y) : dist y x ≤ ‖b.a‖ → ‖f y‖ ≤ M

variable {b} {x : Pt P} {f g : Pt P → Cp p} {M : ℝ}

lemma over_ball {E : Subfield K} (hE : b.FieldOK P E) (hx : Over E x) {t : DiskPt K}
    (ht : t.val ∈ E) : Over E (b.ball x t) :=
  over_move hE.toBaseField hx (E.add_mem hx.1 (E.mul_mem hE.scale ht)) _

lemma coef_mem {E : Subfield K} (hE : b.FieldOK P E) (hx : Over E x) (hf : b.On x f)
    (he : ∀ y, dist y x ≤ ‖b.a‖ → Over E y → f y ∈ E) (n : ℕ) :
    b.coef x f n ∈ E :=
  E.div_mem (diskCoeff_mem hf hE.closed hE.scale b.nz b.lt_one
    (fun _ ht => he _ (b.ball_mem ..) (over_ball hE hx ht)) n) (E.pow_mem hE.scale _)

lemma jet_mem {E : Subfield K} (hE : b.FieldOK P E) (hx : Over E x) {c : K} (hc : c ∈ E)
    (hf : b.On x f) (he : ∀ y, dist y x ≤ ‖b.a‖ → Over E y → f y ∈ E) (n i : ℕ) :
    b.jet x c n f i ∈ E :=
  sum_mem (fun j _ => E.mul_mem (coef_mem hE hx hf he j) (shiftCoeff_mem (E.sub_mem hc hx.1) ..))

lemma Small.nonneg (h : b.Small x f M) : 0 ≤ M :=
  (norm_nonneg _).trans (h.bound x (by simp))

lemma Small.ball (h : b.Small x f M) (t : DiskPt K) : ‖f (b.ball x t)‖ ≤ M :=
  h.bound _ (b.ball_mem ..)

lemma Small.coef (h : b.Small x f M) (n : ℕ) : ‖b.coef x f n‖ ≤ M * b.R ^ n := by
  rw [Pin.coef, R, norm_div, norm_pow, div_eq_mul_inv, inv_pow]
  exact mul_le_mul_of_nonneg_right (diskCoeff_bound h.reg h.ball n) (by positivity)

lemma Small.jet (h : b.Small x f M) {c : K} (hc : ‖c‖ ≤ 1) (n i : ℕ) :
    ‖b.jet x c n f i‖ ≤ M * b.R ^ n := by
  have hp := b.R_pos
  refine Ultra.sum (mul_nonneg h.nonneg (by positivity)) fun j hj =>
    (Ultra.right (h.coef j) (norm_shiftCoeff (Ultra.sub hc x.norm_z) ..)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b.R_ge (Finset.mem_range.mp hj).le) h.nonneg

lemma reg_coef {Ω : Type*} {A : Arena K Ω} {x : Ω → Pt P} {f : Ω → Pt P → K}
    (hf : ∀ s, b.Small (x s) (f s) M)
    (hr : ∀ t, A.Reg (fun s => f s (b.ball (x s) t))) (n : ℕ) :
    A.Reg (fun s => b.coef (x s) (f s) n) := by
  simp only [coef,div_eq_mul_inv]
  exact A.mul (A.reg_diskCoeff (fun s => (hf s).reg) hr (fun s => (hf s).ball) n) (A.const _)

lemma reg_jet {Ω : Type*} {A : Arena K Ω} {x : Ω → Pt P} {f : Ω → Pt P → K}
    (hx : Reg A x) (hf : ∀ s, b.Small (x s) (f s) M)
    (hr : ∀ t, A.Reg (fun s => f s (b.ball (x s) t))) (c : K) (n i : ℕ) :
    A.Reg (fun s => b.jet (x s) c n (f s) i) :=
  A.sum (fun j _ => A.mul (reg_coef hf hr j)
    (A.reg_shiftCoeff (A.sub (A.const _) hx.1) j i))

lemma Small.tail (h : b.Small x f M) (t : DiskPt K) (n : ℕ) :
    dist (f (b.ball x t)) (∑ i ∈ Finset.range n, b.coef x f i * ((b.ball x t).z - x.z)^i)
      ≤ M * ‖t.val‖ ^ n := by
  simpa [Pin.coef,ball_z,mul_pow,← mul_assoc,b.nz] using diskCoeff_tail h.reg h.ball t n

variable (b)

lemma jet_center {n i : ℕ} (hi : i < n) : b.jet x x.z n f i = b.coef x f i := by
  simp [jet,shiftCoeff_zero,hi]

lemma jet_shift (c d : K) (n i : ℕ) :
    b.jet x c n f i = ∑ j ∈ Finset.range n, b.jet x d n f j * shiftCoeff (c-d) j i := by
  simp only [jet,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ hj => by
    rw [← Finset.mul_sum, ← shiftCoeff_add _ _ (Finset.mem_range.mp hj), show d - x.z + (c-d) = c-x.z by ring]

lemma jet_eval (c t : K) (n : ℕ) :
    ∑ i ∈ Finset.range n, b.jet x c n f i * (t-c)^i =
      ∑ j ∈ Finset.range n, b.coef x f j * (t-x.z)^j := by
  simp only [jet,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ hj => by
    rw [← Finset.mul_sum, shift_eval _ _ (Finset.mem_range.mp hj), show t-c+(c-x.z)=t-x.z by ring]

end Pin

end Panel

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

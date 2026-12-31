module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Alias

/-!
# Regular coefficients

The book: grows at most like E_.85 in all arch places;
integral after paying O(k^.85)!.
The grid scales (ℓ+1)^ceil(k^a) both for η and for wider boosts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter



abbrev wave (a : ℝ) (k : ℕ) := (k : ℝ)^a

lemma wave_top {a} (ha : 0 < a) : Tendsto (wave a) home.f atTop :=
  (tendsto_rpow_atTop ha).comp home.grow

lemma wave_gap {a b} (lt : a < b) (C : ℝ) :
    ∀ᶠ k in home.f, C * wave a k ≤ wave b k := by
  filter_upwards [(wave_top (sub_pos.mpr lt)).eventually (eventually_ge_atTop C),
      home.grow.eventually (eventually_gt_atTop 0)] with k h hk
  change 0 < (k : ℝ) at hk
  change C ≤ (k : ℝ)^(b - a) at h
  rw [Real.rpow_sub hk] at h
  exact (le_div_iff₀ (by positivity)).mp h

variable {D : Hub}

abbrev High (x : ℕ → ℂ) := Budget (home.scale 0.85) x
abbrev StackHeight (x : ℕ → ℝ) := home.M 0.85 x
abbrev ArchOf (D : Hub) := D.E →+* ℂ
abbrev ocular (σ : ArchOf D) : D.R →+* ℂ := σ.comp D.R.subtype

def Cleared (n : ℕ) (x : D.R) := IsIntegral ℤ ((n : D.E) * x.val)

structure Entry (x : ℕ → D.R) : Prop where
  cleared : ∃ C : ℝ, ∀ᶠ k in home.f, ∃ n : ℕ, (n : ℝ) ≤ C * wave 0.85 k ∧
    Cleared n.factorial (x k)
  high (σ : ArchOf D) : High (fun k => ocular σ (x k))

namespace Cleared

variable {n m : ℕ} {x y : D.R}

lemma weaken (h : Cleared n x) (l : n ∣ m) : Cleared m x := by
  obtain ⟨r,rfl⟩ := l
  unfold Cleared
  rw [mul_comm n, Nat.cast_mul,mul_assoc]
  exact (isIntegral_natCast ..).mul h

lemma mul (h : Cleared n x) (e : Cleared m y) : Cleared (n*m) (x*y) := by
  unfold Cleared
  rw [Nat.cast_mul, MulMemClass.coe_mul, mul_mul_mul_comm]
  exact IsIntegral.mul h e

lemma add (h : Cleared n x) (e : Cleared n y) : Cleared n (x+y) := by
  unfold Cleared
  rw [AddMemClass.coe_add, mul_add]
  exact IsIntegral.add h e

lemma neg (h : Cleared n x) : Cleared n (-x) := by
  unfold Cleared
  rw [NegMemClass.coe_neg,mul_neg]
  exact IsIntegral.neg h

lemma exists_cleared (x : D.R) : ∃ n : ℕ, Cleared n.factorial x := by
  have h : IsIntegral ℚ x.val := Algebra.IsIntegral.isIntegral _
  obtain ⟨m,e⟩ := h.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x.val
  rw [Submonoid.smul_def,zsmul_eq_mul] at e
  let j := m.val
  have p : j ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp m.property
  refine ⟨j.natAbs, weaken ?_ (Nat.dvd_factorial (Int.natAbs_pos.mpr p) le_rfl)⟩
  unfold Cleared
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 j with s|s
  · rw [abs_of_nonneg s]
    exact e
  · rw [abs_of_nonpos s,Int.cast_neg,neg_mul]
    exact e.neg

end Cleared

namespace Entry
variable {x y : ℕ → D.R}

lemma mul (h : Entry x) (e : Entry y) : Entry (fun k => x k * y k) where
  high σ := by simp only [map_mul]; exact (h.high σ).mul (e.high σ)
  cleared := by
    obtain ⟨A,a⟩ := h.cleared
    obtain ⟨B,b⟩ := e.cleared
    refine ⟨A+B, ?_⟩
    filter_upwards [a,b] with k ⟨n,N,X⟩ ⟨m,M,Y⟩
    exact ⟨n+m,by rw [Nat.cast_add,add_mul]; exact add_le_add N M,
      (X.mul Y).weaken (Nat.factorial_mul_factorial_dvd_factorial_add ..)⟩

lemma add (h : Entry x) (e : Entry y) : Entry (fun k => x k + y k) where
  high σ := by simp only [map_add]; exact (h.high σ).add (e.high σ)
  cleared := by
    obtain ⟨A,a⟩ := h.cleared
    obtain ⟨B,b⟩ := e.cleared
    refine ⟨A+B, ?_⟩
    filter_upwards [a,b] with k ⟨n,N,X⟩ ⟨m,M,Y⟩
    exact ⟨n+m,by rw [Nat.cast_add,add_mul]; exact add_le_add N M,
      (X.weaken (Nat.factorial_dvd_factorial (by omega))).add
        (Y.weaken (Nat.factorial_dvd_factorial (by omega)))⟩

lemma neg (h : Entry x) : Entry (fun k => -x k) where
  high σ := by simp only [map_neg]; exact (h.high σ).neg
  cleared := by
    obtain ⟨A,a⟩ := h.cleared
    exact ⟨A,a.mono fun _ ⟨n,N,X⟩ => ⟨n,N,X.neg⟩⟩

lemma congr (h : Entry x) (e : x =ᶠ[home.f] y) : Entry y where
  high σ := (h.high σ).congr (e.mono fun _ => congrArg _)
  cleared := by
    obtain ⟨A,a⟩ := h.cleared
    exact ⟨A,(a.and e).mono fun _ ⟨t,w⟩ => by rw [←w]; exact t⟩

lemma const (x : D.R) : Entry (fun _ => x) where
  high _ := .const _
  cleared := by
    obtain ⟨n,e⟩ := Cleared.exists_cleared x
    refine ⟨1,((wave_top (by norm_num : (0:ℝ)<0.85)).eventually
      (eventually_ge_atTop (n : ℝ))).mono fun _ a => ⟨n,by simpa using a,e⟩⟩

lemma pow (h : Entry x) (n : ℕ) : Entry (fun k => x k ^ n) := by
  induction n with
  | zero => simpa using const (1 : D.R)
  | succ _ ih => simpa [pow_succ] using ih.mul h

lemma integral (arch : ∀ σ, High (fun k => ocular σ (x k)))
    (nat : ∀ᶠ k in home.f, IsIntegral ℤ (x k).val) : Entry x where
  high := arch
  cleared := ⟨0,nat.mono fun _ a => ⟨0,by simp,by simpa [Cleared]⟩⟩

lemma integers (D : Hub) {z : ℕ → ℤ} (h : StackHeight (fun k => (z k : ℝ))) :
    Entry (fun k => (z k : D.R)) := by
  apply integral
  · intro σ
    change StackHeight _
    simpa using h.abs
  · exact .of_forall fun k => by simp; exact isIntegral_intCast ..

lemma natural (D : Hub) {z : ℕ → ℕ} (h : StackHeight (fun k => (z k : ℝ))) :
    Entry (fun k => (z k : D.R)) := by
  simpa using integers D (z := fun k => z k) (by simpa using h)

lemma wheel (D : Hub) {i} (h : Wheel i) :
    Entry (fun k => (i k : D.R)) :=
  natural D (((Run.M.self (a := 0.812)).weaken (by norm_num)).lower
    (h.mono fun _ l => ⟨by positivity,l⟩))

lemma proper (h : Entry x) : ∀ᶠ k in home.f, Proper D k (x k) := by
  have arch : ∀ᶠ k in home.f, ∀ σ, ‖ocular σ (x k)‖ ≤ Noise.bound k :=
    eventually_all.mpr fun σ =>
      (Run.M.ev (p := home) (a := 0.85) (h.high σ) (by norm_num)
        (b := 0.87) (by norm_num)).mono fun _ l => (le_abs_self _).trans l
  obtain ⟨A,a⟩ := h.cleared
  filter_upwards [arch,a,wave_gap (by norm_num : (0.85:ℝ) < 0.86) A]
    with k b ⟨n,N,X⟩ w
  exact ⟨(x k).property,X.weaken (Nat.factorial_dvd_factorial
    (Nat.le_floor (N.trans w))),b⟩

end Entry

variable (D)

/-- A local unit is an actual unit of R. -/
lemma loc_unit {x : D.R} (h : 1 ≤ ‖D.ι x‖) : IsUnit x := by
  have y : x.val⁻¹ ∈ D.R := by
    rw [D.mem_R,map_inv₀,norm_inv]
    exact inv_le_one_of_one_le₀ h
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,y⟩,Subtype.ext (mul_inv_cancel₀ ?_)⟩
  intro z
  norm_num [z] at h

/-- If x small. -/
lemma add_sturdy {x : D.R} (h : ‖D.ι x‖ < 1) : IsUnit (x + 1) := by
  apply loc_unit
  have e := IsUltrametricDist.norm_add_le_max (-D.ι x) (D.ι x + 1)
  rw [neg_add_cancel_left,norm_one,norm_neg,le_max_iff] at e
  simp only [AddMemClass.coe_add,OneMemClass.coe_one,map_add,map_one]
  exact e.resolve_left h.not_ge

def stud : ℕ := D.ℓ.val + 1

lemma stud_large : 1 < (stud D : ℝ) := by unfold stud; exact_mod_cast Nat.succ_lt_succ D.ℓ.prop.pos
lemma stud_pos : 0 < (stud D : ℝ) := zero_lt_one.trans (stud_large D)
lemma log_stud : 0 < Real.log (stud D) := Real.log_pos (stud_large D)

lemma stud_unit : IsUnit (stud D : D.R) := by
  simp only [stud,Nat.cast_add,Nat.cast_one]
  apply add_sturdy
  rw [Subring.coe_natCast,map_natCast,norm_resChar]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast D.ℓ.prop.one_lt)

def count (a : ℝ) (k : ℕ) := ⌈wave a k / Real.log (stud D)⌉₊
def grid (a : ℝ) (k : ℕ) := stud D ^ count D a k
def stretch (a : ℝ) (k : ℕ) : ℝ := grid D a k
def mast (a : ℝ) (k : ℕ) : D.Rˣ := (stud_unit D).unit ^ count D a k

lemma mast_eq (a k) : (mast D a k).val = (grid D a k : D.R) := by
  simp [mast,grid]

lemma ratio (a k) : 0 ≤ wave a k / Real.log (stud D) := by
  have := log_stud D
  unfold wave
  positivity

lemma stretch_bounds (a k) :
    EE a k ≤ stretch D a k ∧ stretch D a k ≤ EE a k * stud D := by
  have p := stud_pos D
  have l := log_stud D
  have u := (div_le_iff₀ l).mp (Nat.le_ceil (wave a k / Real.log (stud D)))
  have v := Nat.ceil_lt_add_one (ratio D a k)
  have w : count D a k * Real.log (stud D) ≤ wave a k + Real.log (stud D) :=
    (mul_le_mul_of_nonneg_right v.le l.le).trans_eq (by rw [add_mul, one_mul, div_mul_cancel₀ _ l.ne'])
  unfold EE stretch grid
  rw [Nat.cast_pow]
  exact ⟨by simpa [count,Real.exp_nat_mul,Real.exp_log p] using Real.exp_le_exp.mpr u,
    by simpa [Real.exp_nat_mul,Real.exp_add,Real.exp_log p] using Real.exp_le_exp.mpr w⟩

lemma stretch_one (a k) : 1 ≤ stretch D a k :=
  (Real.one_le_exp_iff.mpr (Real.rpow_nonneg (by positivity) a)).trans (stretch_bounds D a k).1

lemma stretch_pos (a k) : 0 < stretch D a k := zero_lt_one.trans_le (stretch_one D a k)

lemma stretch_m (a) : home.M a (stretch D a) :=
  (Run.M.self.mul (.const _)).lower
    (.of_forall fun k => ⟨(stretch_pos D a k).le,(stretch_bounds ..).2⟩)

lemma stretch_n {a b} (h : 0 < a) (l : a < b) :
    home.N a (fun k => (stretch D b k)⁻¹) :=
  (Run.N.inv h l).lower (.of_forall fun k =>
    ⟨(inv_pos.mpr (stretch_pos D b k)).le,
      inv_anti₀ (EE_pos ..) (stretch_bounds ..).1⟩)

lemma mast_map (σ : D.R →+* ℂ) (a k) :
    σ (mast D a k) = stretch D a k := by
  simp [mast_eq,stretch]

lemma unit_map_rev (σ : D.R →+* ℂ) (u : D.Rˣ) :
    σ u⁻¹.val = (σ u.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul,Units.inv_mul,map_one])

lemma mast_norm (σ : D.R →+* ℂ) (a k) :
    ‖σ (mast D a k)‖ = stretch D a k := by
  rw [mast_map,Complex.norm_real,Real.norm_of_nonneg (stretch_pos ..).le]

lemma mast_entry {a} (l : a ≤ 0.85) :
    Entry (fun k => (mast D a k).val) := by
  simp only [mast_eq]
  exact Entry.natural D ((stretch_m D a).weaken l)

lemma grid_dvd (a k) :
    grid D a k ∣ (count D a k * stud D).factorial := by
  have s : stud D ∣ (stud D).factorial := Nat.dvd_factorial (by exact_mod_cast stud_pos D) le_rfl
  unfold grid
  induction count D a k with
  | zero => simp
  | succ _ ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul ih s).trans (Nat.factorial_mul_factorial_dvd_factorial_add ..)

lemma rev_entry {a} (l : a ≤ 0.85) :
    Entry (fun k => (mast D a k)⁻¹.val) where
  high σ := by
    change StackHeight _
    simp only [unit_map_rev,norm_inv,mast_norm]
    exact (Run.M.const 1).lower (.of_forall fun k =>
      ⟨(inv_pos.mpr (stretch_pos D a k)).le, inv_le_one_of_one_le₀ (stretch_one ..)⟩)
  cleared := by
    refine ⟨((Real.log (stud D))⁻¹ + 1) * stud D, ?_⟩
    filter_upwards [home.grow.eventually (eventually_ge_atTop 1)] with k w
    change 1 ≤ (k : ℝ) at w
    refine ⟨_, ?_, Cleared.weaken ?_ (grid_dvd D a k)⟩
    · rw [Nat.cast_mul, mul_right_comm _ (stud D : ℝ) (wave _ _)]
      refine mul_le_mul_of_nonneg_right ((Nat.ceil_lt_add_one (ratio D a k)).le.trans ?_)
        (stud_pos D).le
      rw [add_mul, one_mul, ← div_eq_inv_mul]
      exact add_le_add (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le w l)
        (log_stud D).le) (Real.one_le_rpow w (by norm_num))
    · unfold Cleared
      rw [← Subring.coe_natCast D.R, ← mast_eq, ← MulMemClass.coe_mul,
        Units.mul_inv, OneMemClass.coe_one]
      exact isIntegral_one

def folio : Ledger D where
  book := {
    carrier := {x | Entry x}
    mul_mem' := Entry.mul
    add_mem' := Entry.add
    neg_mem' := Entry.neg
    zero_mem' := Entry.const _
    one_mem' := Entry.const _
  }
  proper := Entry.proper
  germ := Entry.congr
  wheel := Entry.wheel D
  eta k := (mast D 0.83 k)⁻¹
  entry := rev_entry D (by norm_num)
  invert := by simp only [inv_inv]; exact mast_entry D (by norm_num)
  cheap := by
    simp only [unit_map_rev,norm_inv,mast_norm]
    exact stretch_n D (by norm_num) (by norm_num)
  sane := by
    simp only [inv_inv,mast_norm]
    exact (stretch_m D 0.83).weaken (by norm_num)

abbrev Good (x : ℕ → D.R) := Small (folio D) x

variable {D}
lemma Room.high {x} (h : Room x) : High x := h.mono (home.scales (by norm_num))

lemma Good.fixed (x : D.R) : Good D (fun _ => x) := ⟨Entry.const _, .const _⟩

lemma Small.pow {L : Ledger D} {x} (h : Small L x) (n : ℕ) :
    Small L (fun k => x k ^ n) := by
  induction n with
  | zero => simpa using Small.one L
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma Entry.zpow {u : ℕ → D.Rˣ} (h : Entry (fun k => (u k).val))
    (e : Entry (fun k => (u k)⁻¹.val)) (m : ℤ) :
    Entry (fun k => (u k ^ m).val) := by
  cases m with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    simp only [zpow_negSucc,← inv_pow,Units.val_pow_eq_pow_val]
    exact e.pow _


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit

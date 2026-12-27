module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Growth

/-!
# Center positions and packing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real Filter Finset

namespace InRat

variable {x y : ℝ}

lemma zero : InRat 0 := ⟨0, by simp⟩

lemma one : InRat 1 := ⟨1, by simp⟩

lemma natCast (n : ℕ) : InRat n := ⟨n, by simp⟩

lemma ofNat (n : ℕ) [n.AtLeastTwo] : InRat ofNat(n) := natCast n

lemma neg (h : InRat x) : InRat (-x) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨-q, by simp⟩

lemma add (h : InRat x) (k : InRat y) : InRat (x+y) := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨p,rfl⟩ := k
  exact ⟨q+p, by simp⟩

lemma sub (h : InRat x) (k : InRat y) : InRat (x-y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma mul (h : InRat x) (k : InRat y) : InRat (x*y) := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨p,rfl⟩ := k
  exact ⟨q*p, by simp⟩

lemma div (h : InRat x) (k : InRat y) : InRat (x/y) := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨p,rfl⟩ := k
  exact ⟨q/p, by simp⟩

lemma pow (h : InRat x) (n : ℕ) : InRat (x^n) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨q^n, by simp⟩

end InRat

namespace Round

variable {ι : Type} (r : Round ι)

lemma pitch_eq : r.pitch = (1-r.ε)*r.ε := by unfold pitch ε; ring

lemma one_sub_pos : 0 < 1-r.ε := sub_pos.mpr r.ε_lt

lemma one_sub_le : 1-r.ε ≤ 1 := sub_le_self _ r.ε_pos.le

lemma pitch_pos : 0 < r.pitch := r.pitch_eq.symm ▸ mul_pos r.one_sub_pos r.ε_pos

lemma spacing_pos : 0 < r.spacing := div_pos r.pitch_pos (by exact_mod_cast r.M_pos)

lemma pitch_le : r.pitch ≤ r.ε := by
  rw [r.pitch_eq]; exact mul_le_of_le_one_left r.ε_pos.le r.one_sub_le

lemma pitch_lo : r.ε/3 ≤ r.pitch := by
  rw [r.pitch_eq]
  nlinarith only [r.ε_le,r.ε_pos]

lemma spacing_le : r.spacing ≤ 1/r.M :=
  div_le_div_of_nonneg_right (r.pitch_le.trans r.ε_lt.le) (by positivity)

lemma ε_mul : r.ε*r.k = 1 := by
  have : (0:ℝ) < r.k := by exact_mod_cast r.k_pos
  exact one_div_mul_cancel this.ne'

lemma pitch_mul : r.pitch*r.k = 1-r.ε := by
  rw [r.pitch_eq, mul_assoc, r.ε_mul, mul_one]

lemma spacing_mul : r.spacing*r.M = r.pitch :=
  div_mul_cancel₀ _ (by exact_mod_cast r.M_pos.ne')

lemma mid_bound (b) : |r.mid b| ≤ (1-r.ε)^2/2 := by
  have l := mul_nonneg (show (0:ℝ) ≤ b by positivity) r.pitch_pos.le
  have h := mul_le_mul_of_nonneg_right
    (show (b:ℝ)+1 ≤ r.k by exact_mod_cast Nat.succ_le_of_lt b.isLt) r.pitch_pos.le
  unfold mid
  exact abs_le.mpr ⟨by linear_combination l - r.pitch_eq/2,
    by linear_combination h + r.pitch_mul - r.pitch_eq/2⟩

lemma mid_sub (b b') : r.mid b - r.mid b' = ((b:ℝ)-b')*r.pitch := by unfold mid; ring

lemma mid_sep {b b' : r.Bin} (h : b < b') : r.pitch ≤ r.mid b' - r.mid b := by
  rw [r.mid_sub]
  exact le_mul_of_one_le_left r.pitch_pos.le (by
    have : (b:ℝ)+1 ≤ b' := by exact_mod_cast (show b.val + 1 ≤ b'.val from h)
    linarith only [this])

lemma center_sub (b c d) :
    r.center b c - r.center b d = ((c:ℝ)-d)*r.spacing := by unfold center; ring

lemma center_dist (b c d) :
    |r.center b c - r.center b d| = |(c:ℝ)-d| *r.spacing := by
  rw [r.center_sub, abs_mul, abs_of_pos r.spacing_pos]

lemma center_in (b c) : |r.center b c - r.mid b| < r.pitch/2 := by
  have l := mul_pos (show (0:ℝ) < c+1/2 by positivity) r.spacing_pos
  have h := mul_lt_mul_of_pos_right
    (show (c:ℝ)+1/2 < r.M by
      have : (c:ℝ)+1 ≤ r.M := by exact_mod_cast Nat.succ_le_of_lt c.isLt
      linarith only [this]) r.spacing_pos
  unfold center
  exact abs_lt.mpr ⟨by linear_combination l,
    by linear_combination h + r.spacing_mul⟩

lemma center_close (b c) : |r.center b c - r.mid b| ≤ r.ε/2 :=
  (r.center_in b c).le.trans (by gcongr; exact r.pitch_le)

lemma center_bound (b c) : |r.center b c| ≤ (1-r.ε)/2 := by
  obtain ⟨a,a'⟩ := abs_le.mp (r.mid_bound b)
  obtain ⟨h,h'⟩ := abs_lt.mp (r.center_in b c)
  rw [abs_le]
  constructor <;> linarith only [a,a',h,h',r.pitch_eq]

/-- Cover the closed bin by the cell intervals. -/
lemma center_cover (b : r.Bin) {x : ℝ} (hx : |x-r.mid b| ≤ r.pitch/2) :
    ∃ c, |x-r.center b c| ≤ r.spacing/2 := by
  let y := (x-r.mid b+r.pitch/2)/r.spacing
  have y0 : 0 ≤ y := div_nonneg (by linarith only [(abs_le.mp hx).1]) r.spacing_pos.le
  have y1 : y ≤ r.M := by
    apply (div_le_iff₀ r.spacing_pos).mpr
    linarith only [(abs_le.mp hx).2, r.spacing_mul]
  let c : r.Cell := ⟨min ⌊y⌋₊ (r.M-1), by have := r.M_pos; omega⟩
  have lo : (c:ℝ) ≤ y :=
    le_trans (by exact_mod_cast (min_le_left ⌊y⌋₊ (r.M-1))) (Nat.floor_le y0)
  have hi : y ≤ (c:ℝ)+1 := by
    change _ ≤ ((min ⌊y⌋₊ (r.M-1) : ℕ):ℝ)+1
    rw [Nat.cast_min, Nat.cast_sub r.M_pos, Nat.cast_one, ← min_add_add_right]
    exact le_min (Nat.lt_floor_add_one y).le (by linarith only [y1])
  refine ⟨c, abs_le.mpr ?_⟩
  have l := (le_div_iff₀ r.spacing_pos).mp lo
  have h := (div_le_iff₀ r.spacing_pos).mp hi
  unfold center
  exact ⟨by linear_combination l, by linear_combination h⟩

lemma ε_rat : InRat r.ε := .div .one (.natCast _)

lemma scale_rat (x) : InRat (r.scale x) :=
  .pow (.natCast _) _

lemma pad_rat : InRat r.pad := .add (.natCast _) .one

lemma ratio_rat : InRat r.ratio := .add (.natCast _) .one

lemma depth_rat (i x) : InRat (r.depth i x) := by
  cases i with
  | bot =>
    rw [r.depth_bot]
    exact .div (.mul (r.scale_rat x) r.pad_rat) (.mul (.pow (.natCast _) _) r.ratio_rat)
  | coe =>
    rw [r.depth_coe]
    exact .div (r.scale_rat x) (.natCast _)

lemma sweep_rat (x) : InRat (r.sweep x) := by
  rw [r.sweep_def]
  exact .div (.mul (.mul (r.scale_rat x) r.pad_rat) r.ratio_rat) (.pow (.natCast _) _)

lemma pitch_rat : InRat r.pitch := .div (.sub .one r.ε_rat) (.natCast _)

lemma spacing_rat : InRat r.spacing := .div r.pitch_rat (.natCast _)

lemma mid_rat (b) : InRat (r.mid b) := by
  rw [mid]
  exact .sub (.mul (.add (.natCast _) (.div .one (.ofNat _))) r.pitch_rat)
    (.div (.sub .one r.ε_rat) (.ofNat _))

lemma center_rat (b c) : InRat (r.center b c) := by
  rw [center]
  exact .add (.sub (r.mid_rat b) (.div r.pitch_rat (.ofNat _)))
    (.mul (.add (.natCast _) (.div .one (.ofNat _))) r.spacing_rat)

lemma nominal_rat (a) : InRat (r.nominal a) := by
  rw [nominal]
  exact .add (.add (.neg (.pow (.natCast _) _)) (.ofNat _)) (.natCast _)

lemma nominal_sep {a b : r.Band} (h : a < b) : r.nominal a + 1 ≤ r.nominal b := by
  have : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a.val + 1 ≤ b.val from h)
  unfold nominal; linear_combination this

namespace Ok
variable [Fintype ι] {r} (hr : r.Ok) (s : Stage r)
include hr

lemma spacing_fine : r.spacing ≤ 1 / (s.T^2 * r.L^12) := by
  refine r.spacing_le.trans ?_
  stage_pos hr s
  apply one_div_le_one_div_of_le (by positivity)
  apply le_trans _ (hr.M_lo s)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hr.one_le_L (by decide)) (sq_nonneg _)

omit [Fintype ι] hr in
private lemma pack_aux (r : Round ι) (d : ℝ) (hf : r.spacing ≤ d) :
    ∃ S : Finset r.Cell, r.pitch / (2*d) ≤ S.card ∧
    ∀ b, ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → d ≤ |r.center b c - r.center b c'| := by
  have d0 := r.spacing_pos.trans_le hf
  have d2 : 0 < 2*d := by positivity
  let n := ⌊r.pitch / (2*d)⌋₊
  let x (i : Fin (n+1)) := r.mid 0 - r.pitch/2 + i*(2*d)
  have hx i : |x i - r.mid 0| ≤ r.pitch/2 := by
    rw [abs_le]
    have lo := mul_nonneg (show (0:ℝ) ≤ i by positivity) d2.le
    have in' : (i:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hi := (le_div_iff₀ d2).mp (in'.trans (Nat.floor_le (div_nonneg r.pitch_pos.le d2.le)))
    unfold x; constructor <;> linarith only [lo,hi]
  choose c hc using fun i ↦ r.center_cover 0 (hx i)
  have sep (i j) (h : i < j) : d ≤ r.center 0 (c j) - r.center 0 (c i) := by
    have h₁ := (abs_le.mp (hc i)).1
    have h₂ := (abs_le.mp (hc j)).2
    unfold x at h₁ h₂
    have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    linear_combination h₁ + h₂ + hf + (2*d)*h'
  have mono : StrictMono (fun i ↦ r.center 0 (c i)) :=
    fun i j h ↦ sub_pos.mp (d0.trans_le (sep i j h))
  have cinj : Function.Injective c := fun _ _ e ↦ mono.injective (congrArg _ e)
  refine ⟨univ.image c, ?_, ?_⟩
  · rw [card_image_of_injective _ cinj, card_univ, Fintype.card_fin, Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  intro b _ hc₁ _ hc₂ hne
  obtain ⟨i,-,rfl⟩ := mem_image.mp hc₁
  obtain ⟨j,-,rfl⟩ := mem_image.mp hc₂
  rw [r.center_dist, ← r.center_dist 0]
  rcases lt_or_gt_of_ne (ne_of_apply_ne c hne) with h|h
  · rw [abs_sub_comm]; exact (sep i j h).trans (le_abs_self _)
  · exact (sep j i h).trans (le_abs_self _)

lemma pack : ∃ S : Finset r.Cell, s.T^2 / (r.k * r.L^6) ≤ S.card ∧
    ∀ b, ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → r.L^4 / s.T^2 ≤ |r.center b c - r.center b c'| := by
  stage_pos hr s
  have hf : r.spacing ≤ r.L^4 / s.T^2 := by
    refine (hr.spacing_fine s).trans ?_
    have a := hr.one_le_L
    powerlog a ⊢
    linear_combination 16*a
  obtain ⟨S,size,sep⟩ := pack_aux r _ hf
  refine ⟨S, le_trans ?_ size, sep⟩
  have := r.pitch_pos
  have : (0:ℝ) < r.k := by exact_mod_cast r.k_pos
  have a := r.pitch_lo
  unfold ε at a
  have b := hr.L_ge
  have c := hr.two_le_L
  powerlog a b c ⊢
  linear_combination a+b+c

end Ok
end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

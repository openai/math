module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Chip
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post

open NC Filter

abbrev Words (d : ℕ) := Fin d → ℕ

variable {d : ℕ} {α : Type} {C : Ctx α} {m : Mode}

/-! ## Vectors of stacks -/

section
variable {u : Words d} {h n : ℕ}

def Short (n : ℕ) (u : Words d) : Prop := ∀ i, (u i).size ≤ b * n

lemma Short.mono (s : Short h u) (le : h ≤ n) : Short n u :=
  fun i => (s i).trans (Nat.mul_le_mul_left _ le)

def first (n : ℕ) (u : Words d) : Words d := fun i => cut n (u i)
def rest (n : ℕ) (u : Words d) : Words d := fun i => drop n (u i)
def value (n : ℕ) (u : Words d) : Fin d → ℝ := fun i => center n (u i)

lemma Short.first (s : Short n u) : first n u = u := funext fun i => cut_eq (s i)

lemma first_first (le : h ≤ n) (u : Words d) : first h (first n u) = first h u :=
  funext fun _ => Nat.mod_mod_of_dvd _ (pow_dvd_pow _ le)

lemma Short.value (s : Short h u) (le : h ≤ n) : value n u = value h u :=
  funext fun i => center_of_size (s i) le

lemma norm_value (n : ℕ) (u : Words d) : ‖value n u‖ ≤ 1 / 64 := by
  refine (pi_norm_le_iff_of_nonneg (by est)).mpr fun i => ?_
  rw [value, Real.norm_of_nonneg (center_nonneg ..)]
  exact center_le ..

lemma dist_value (le : h ≤ n) (u v : Words d) (eq : first h u = first h v) :
    dist (value n u) (value n v) ≤ 1 / (32 * radix ^ h) := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by est [one_le_radix_pow h])).mpr fun i => ?_
  rw [Pi.sub_apply, value, value, Real.norm_eq_abs]
  have hv : center h (u i) = center h (v i) := by
    rw [← center_cut h (u i), ← center_cut h (v i)]
    exact congrArg _ (congrFun eq i)
  est [hv, center_sub (u i) le, center_sub (v i) le, one_le_radix_pow h]

end

section
variable {u : α → Words d} {n : α → ℕ}

@[nc] lemma runs_first (hn : Runs m C n) (hu : Runs m C u) :
    Runs m C (fun a => first (n a) (u a)) := by
  unfold first
  nc

@[nc] lemma runs_rest (hn : Runs m C n) (hu : Runs m C u) :
    Runs m C (fun a => rest (n a) (u a)) := by
  unfold rest
  nc

@[nc] lemma runsR_value (hn : Runs m C n) (pn : C.Poly n) (hu : Runs m C u) :
    RunsR m C (fun a => value (n a) (u a)) := by
  unfold value
  nc

lemma runs_join (hn : Runs m C n) (pn : C.Poly n)
    (top : Runs m C (fun a => first (n a) (u a)))
    (tail : Runs m C (fun a => rest (n a) (u a))) :
    Runs m C u := by
  refine Runs.pi fun i => ?_
  exact (CD.runs_join hn pn (top.eval i) (tail.eval i)).congr
    (.of_forall fun _ => join_cut_drop ..)

lemma readback_center {word : α → ℕ} {x : α → ℝ} (hx : RunsR m C x)
    (hn : Runs m C n) (pn : C.Poly n) {depth : α → ℕ}
    (ok : ∀ᶠ a in C.l, n a ≤ depth a ∧
      dist (x a) (center (depth a) (word a)) ≤ 1 / (8 * radix ^ n a)) :
    Runs m C (fun a => cut (n a) (word a)) := by
  have hv : RunsR m C (fun a => x a * radix ^ n a) := by
    simpa only [Nat.cast_pow] using
      (show RunsR m C (fun a => x a * (radix ^ n a : ℕ)) from by nc)
  have hnum : Runs m C (fun a => numer (n a) (word a)) := by
    apply hv.nat_of_near
    refine (Guarded.const (by est : (0 : ℝ) < 1 / 4)).mono ?_
    filter_upwards [ok] with a h
    rw [← center_mul]
    have he : |x a - center (depth a) (word a)| ≤ _ := h.2
    est [he, center_sub (word a) h.1, one_le_radix_pow (n a)]
  exact (runs_denumer hn pn hnum).congr (.of_forall fun _ => denumer_numer ..)

/-- Read stacks through depth n from sufficiently close approximations of their
values. -/
lemma readback {x : α → Fin d → ℝ} (hx : RunsR m C x)
    (hn : Runs m C n) (pn : C.Poly n) {depth : α → ℕ}
    (ok : ∀ᶠ a in C.l, n a ≤ depth a ∧
      dist (x a) (value (depth a) (u a)) ≤ 1 / (8 * radix ^ n a)) :
    Runs m C (fun a => first (n a) (u a)) := by
  refine Runs.pi fun i => ?_
  apply readback_center (x := fun a => x a i) (by nc) hn pn (depth := depth)
    (word := fun a => u a i)
  filter_upwards [ok] with a h
  exact ⟨h.1, (dist_le_pi_dist (x a) (value (depth a) (u a)) i).trans h.2⟩

end

/-! ## High-bit record arithmetics -/

private def pack (n x : ℕ) : ℕ :=
  big 64 n fun i => digit radix x i / alphabet

/-- Scatter the six bits per digit back to their places. -/
def scatter (n y : ℕ) : ℕ :=
  alphabet * big radix n (digit 64 y)

private lemma pack_small (x i : ℕ) : digit radix x i / alphabet < 64 := by
  rw [Nat.div_lt_iff_lt_mul alphabet_pos, mul_comm, ← radix_eq]
  exact digit_lt radix_pos ..

private lemma size_pack (n x : ℕ) : (pack n x).size ≤ 6 * n := by
  rw [Nat.size_le, pow_mul]
  exact big_lt fun i _ => pack_small x i

private lemma big_mix (r n b : ℕ) (f g z : ℕ → ℕ)
    (mix : ∀ i < n, f i + b * g i = z i) :
    big r n f + b * big r n g = big r n z := by
  unfold big
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, ← add_mul, mix i (Finset.mem_range.mp hi)]

private lemma scatter_pack (n x : ℕ) (lt : x < radix ^ n) :
    numer n (denumer n x) + scatter n (pack n x) = x := by
  let z i := digit radix x (n - 1 - i)
  have small : ∀ i < n, z i < radix := fun _ _ => digit_lt radix_pos ..
  have val : big radix n z = x := by
    suffices big radix n z % radix ^ n = x % radix ^ n from by
      rwa [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (big_lt small)] at this
    refine eq_mod_of_digits fun i hi => ?_
    rw [digit_big small hi]
    dsimp only [z]
    rw [show n - 1 - (n - 1 - i) = i by omega]
  refine Eq.trans (big_mix _ _ _ _ _ z ?_) val
  intro i hi
  rw [digit_denumer _ _ _ hi, pack, digit_big (fun j _ => pack_small x j) hi]
  exact Nat.mod_add_div ..

abbrev Parts (d : ℕ) := Fin d → ℕ × ℕ

/-- Last radix digit and high bits contribute this value. Includes
a constant bias from rounding in a unit interval. -/
def share (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (↑(p.1 + radix * scatter n p.2) : ℝ) / radix ^ (n + 1) - 1 / 2

def shareVec (n : ℕ) (p : Parts d) : Fin d → ℝ :=
  fun i => share n (p i)

lemma dyad_share (n : ℕ) (p : ℕ × ℕ) : Two.DyadAt (k * (n + 1)) (share n p) := by
  unfold share
  refine Two.DyadAt.sub ?_ ?_
  · rw [radix_cast, ← pow_mul]
    exact dyadAt_div_nat ..
  · refine (show Two.DyadAt 1 (1 / 2) from ?_).mono (Nat.mul_pos k_pos (Nat.succ_pos n))
    simpa only [one_div, pow_one] using Two.DyadAt.inv_two_pow 1

private def partOf (n y : ℕ) := (y % radix, pack n (y / radix))
private def payOf (n y : ℕ) := denumer n (y / radix)

private lemma split_eq (n y : ℕ) (hy : y < radix ^ (n + 1)) :
    center n (payOf n y) + share n (partOf n y) =
      y / (radix : ℝ) ^ (n + 1) - 1 / 2 := by
  have lt : y / radix < radix ^ n := (Nat.div_lt_iff_lt_mul radix_pos).mpr hy
  have val : radix * numer n (payOf n y) +
      ((partOf n y).1 + radix * scatter n (partOf n y).2) = y := by
    rw [add_left_comm, ← mul_add]
    dsimp only [payOf, partOf]
    rw [scatter_pack _ _ lt, Nat.mod_add_div]
  rw [share, ← add_sub_assoc]
  congr 1
  rw [center_eq]
  have mul : ∀ x : ℝ, x / radix ^ n = radix * x / radix ^ (n + 1) := by
    intro
    rw [pow_succ', mul_div_mul_left _ _ radix_cast_pos.ne']
  rw [mul, ← add_div, ← Nat.cast_mul, ← Nat.cast_add, val]

section
variable {n y : α → ℕ} {p : α → ℕ × ℕ} {q : α → Parts d}

@[nc] lemma runsQ_share (hn : Runs m C n) (pn : C.Poly n) (hp : Runs m C p) :
    RunsQ m C (fun a => share (n a) (p a)) := by
  unfold share scatter
  nc

@[nc] lemma runsR_shareVec (hn : Runs m C n) (pn : C.Poly n) (hq : Runs m C q) :
    RunsR m C (fun a => shareVec (n a) (q a)) := by
  unfold shareVec
  apply RunsR.pi
  exact fun i => (runsQ_share hn pn (hq.eval i)).runsR

private lemma runs_partOf (hn : Runs m C n) (pn : C.Poly n) (hy : Runs m C y) :
    Runs m C (fun a => partOf (n a) (y a)) := by
  unfold partOf pack
  nc

private lemma runs_payOf (hn : Runs m C n) (pn : C.Poly n) (hy : Runs m C y) :
    Runs m C (fun a => payOf (n a) (y a)) := by
  unfold payOf
  nc

end

private lemma radix_ge : (1024 : ℝ) ≤ radix := by
  rw [radix_cast]
  have h : (2 : ℝ) ^ 10 ≤ 2 ^ k :=
    pow_le_pow_right₀ (by est) (by rw [k_val]; decide)
  norm_num at h; exact h

/-- Quality of the split and size of the pieces. -/
structure Split (n : ℕ) (x : Fin d → ℝ) (pay : Words d) (p : Parts d) : Prop where
  short : Short n pay
  size : (code p).size ≤ d * (2 * max k (6 * n))
  err : dist x (value n pay + shareVec n p) ≤ 1 / (1024 * radix ^ n)

private lemma split_ok (n : ℕ) (x : Fin d → ℝ) (z : Fin d → ℤ)
    (small : ‖x‖ ≤ 1 / 4)
    (near : ∀ i, |(z i : ℝ) - (x i + 1 / 2) * radix ^ (n + 1)| ≤ 0.51) :
    Split n x (fun i => payOf n (z i).toNat) (fun i => partOf n (z i).toNat) := by
  refine ⟨fun _ => denumer_size .., ?_, ?_⟩
  · rw [code_pi]
    apply le_trans _ (le_of_eq (congrArg (· * _) (Nat.card_fin d)))
    refine size_weavePi_le _ fun i => ?_
    refine (size_weave ..).trans (Nat.mul_le_mul_left _ (max_le_max ?_ (size_pack ..)))
    exact Nat.size_le.mpr (Nat.mod_lt _ radix_pos)
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by est [one_le_radix_pow n])).mpr fun i => ?_
  have hx : |x i| ≤ 1 / 4 := (norm_le_pi_norm x i).trans small
  have hz : 0 ≤ (z i : ℝ) ∧ (z i : ℝ) < radix ^ (n + 1) := by
    have hn := near i
    rw [pow_succ] at hn ⊢
    constructor <;> est [hx, hn, radix_ge, one_le_radix_pow n]
  have cast : ((z i).toNat : ℝ) = z i := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z i from by exact_mod_cast hz.1)
  have lt : (z i).toNat < radix ^ (n + 1) := by
    exact_mod_cast (cast.trans_lt hz.2)
  rw [Real.norm_eq_abs, Pi.sub_apply, Pi.add_apply, value, shareVec, split_eq _ _ lt, cast]
  have hn := near i
  rw [pow_succ] at hn ⊢
  have pos := mul_pos (one_pos.trans_le (one_le_radix_pow n)) radix_cast_pos
  rw [sub_sub_eq_add_sub, abs_sub_comm, div_sub' pos.ne', abs_div, abs_of_pos pos]
  rw [mul_comm (x i + 1 / 2)] at hn
  exact div_le_div₀ (by est) (hn.trans (by est)) (by est [one_le_radix_pow n])
    (by est [radix_ge, one_le_radix_pow n])

/-- Obtain high-bit records. -/
lemma divide {x : α → Fin d → ℝ} {n : α → ℕ} (hx : RunsR m C x)
    (hn : Runs m C n) (pn : C.Poly n)
    (small : ∀ᶠ a in C.l, ‖x a‖ ≤ 1 / 4) :
    ∃ pay p, Runs m C pay ∧ Runs m C p ∧
      ∀ᶠ a in C.l, Split (n a) (x a) (pay a) (p a) := by
  have hv (i : Fin d) :
      RunsR m C (fun a => (x a i + 1 / 2) * radix ^ (n a + 1)) := by
    simpa only [Nat.cast_pow] using
      (show RunsR m C (fun a => (x a i + 1 / 2) * (radix ^ (n a + 1) : ℕ)) from by nc)
  choose z hz near using fun i => (hv i).intNear
  have hy (i : Fin d) : Runs m C (fun a => (z i a).toNat) := by nc
  exact ⟨_, _, .pi (fun i => runs_payOf hn pn (hy i)), .pi (fun i => runs_partOf hn pn (hy i)),
    (small.and (eventually_all.mpr near)).mono fun a h =>
      split_ok _ _ (fun i => z i a) h.1 h.2⟩

/-- With genuinely small momentum, the share itself is small. -/
lemma Split.norm_share {n : ℕ} {x : Fin d → ℝ} {pay p} (sp : Split n x pay p)
    (hx : ‖x‖ ≤ 1 / 128) : ‖shareVec n p‖ ≤ 1 / 32 := by
  est [hx, sp.err, norm_value n pay, one_le_radix_pow n]

/-! ## Posting a record -/

def post (r : Fin d) (h : ℕ) (u : Words d) (flag : Bool) (p : Parts d) : Words d :=
  fun i => join (85 * h) (u i) (if i = r then code (flag, p) else 0)

section
variable {h : ℕ} {u : Words d} {r : Fin d} {p : Parts d}

lemma post_ne (flag) {i} (ne : i ≠ r) : post r h u flag p i = u i := by
  rw [post, ite_eq_right ne, join, zero_mul, add_zero]

lemma first_post (flag) (hu : Short (79 * h) u) :
    first (85 * h) (post r h u flag p) = u :=
  funext fun i => cut_join (hu.mono (by omega) i) _

lemma basic_post (flag) (hu : Short (79 * h) u) :
    first (79 * h) (post r h u flag p) = u := by
  rw [← first_first (show 79 * h ≤ 85 * h by omega), first_post flag hu, hu.first]

lemma dist_post (flag) (hu : Short (79 * h) u) :
    dist (value (87 * h) (post r h u flag p)) (value (87 * h) u)
      ≤ 1 / (32 * radix ^ (85 * h)) :=
  dist_value (by omega) _ _ (by rw [first_post flag hu, (hu.mono (by omega)).first])

lemma read_post (flag) (hu : Short (79 * h) u) :
    drop (85 * h) (post r h u flag p r) = code (flag, p) := by
  rw [post, ite_eq_left rfl, drop_join (hu.mono (by omega) r)]

lemma Split.short_post {x pay} (sp : Split (80 * h) x pay p)
    (hd : d ≤ 3) (hh : 10 ≤ h) (hu : Short (79 * h) u) (r) (flag) :
    Short (87 * h) (post r h u flag p) := by
  intro i
  have size := sp.size.trans (Nat.mul_le_mul_right _ hd)
  have bit : (code flag).size ≤ 1 := by cases flag <;> decide
  rw [post, show 87 * h = 85 * h + 2 * h by omega]
  apply join_size (hu.mono (by omega) i)
  split
  · refine (size_weave ..).trans ?_
    rw [k_val] at size
    rw [b_val]
    dsimp only
    omega
  · simp

end

variable {h : α → ℕ} {u : α → Words d} {t : α → Bool} {p : α → Parts d} (r : Fin d)

@[nc] lemma runs_post (hh : Runs m C h) (ph : C.Poly h) (hu : Runs m C u) (ht : Runs m C t)
    (hp : Runs m C p) :
    Runs m C (fun a => post r (h a) (u a) (t a) (p a)) := by
  unfold post
  nc

lemma recover_post (hh : Runs m C h)
    (axis : Runs m C (fun a => post r (h a) (u a) (t a) (p a) r))
    (short : ∀ᶠ a in C.l, Short (79 * h a) (u a)) :
    Runs m C t ∧ Runs m C p := by
  have recd : Runs m C (fun a => (t a, p a)) :=
    (runs_drop ((Runs.const 85).mul hh) axis).congr (short.mono fun _ h => read_post _ h)
  exact ⟨recd.fst, recd.snd⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post
open NC Filter

/-! ## Padded stripes

Split a budget of leading zero symbols across two stripes (`true` and
`false`). The effect on centers relative to the default layout is a
diagonal map; the gain is `radix ^ g` where `g` is the number allocated
to the second stripe. -/

variable {D : Dim} (K : Knobs)

/-- Number of symbols per block. -/
def span (n : ℕ) := 10 * CK.unitD K n

def leading (n g : ℕ) (side : Bool) : ℕ :=
  bif side then CK.unitD K n - g else g

def basic (n g : ℕ) (s : Setting D) (side : Bool) : Words D.d :=
  fun i => join (leading K n g side) 0 (CK.stripe K n s side i)

section
variable {K} {n g : ℕ}

lemma leading_le (hg : g ≤ CK.unitD K n) (side) : leading K n g side ≤ CK.unitD K n := by
  cases side
  · exact hg
  · exact Nat.sub_le ..

lemma rest_basic (K : Knobs) (n g) (s : Setting D) (side) :
    rest (leading K n g side) (basic K n g s side) = CK.stripe K n s side :=
  funext fun _ => drop_join (by simp) _

private lemma basic_size (K : Knobs) (n g) (s : Setting D) (side) :
    Short (leading K n g side + 782 * CK.unitD K n) (basic K n g s side) := by
  refine fun i => join_size (by simp) ?_
  rw [mul_left_comm]
  exact CK.stripe_size ..

lemma short_basic (hg : g ≤ CK.unitD K n) (s : Setting D) (side) :
    Short (79 * span K n) (basic K n g s side) :=
  (basic_size K n g s side).mono (by have := leading_le hg side; unfold span; omega)

private lemma depth_lb (hr : CK.Room K n) : 783 * CK.unitD K n ≤ CK.depth K n := by
  apply Nat.le_of_mul_le_mul_left _ b_pos
  rw [mul_left_comm]
  exact hr.fits

private lemma value_basic (hg : g ≤ CK.unitD K n) (s : Setting D) (side)
    {h : ℕ} (le : 783 * CK.unitD K n ≤ h) (i) :
    value h (basic K n g s side) i =
      center (782 * CK.unitD K n) (CK.stripe K n s side i) / radix ^ leading K n g side := by
  have le' : leading K n g side + 782 * CK.unitD K n ≤ h :=
    by have := leading_le hg side; omega
  rw [(basic_size K n g s side).value le', value, basic,
    center_join _ _ _ _ (by simp), center_empty, zero_add]

lemma q_value (hr : CK.Room K n) (hg : g ≤ CK.unitD K n) (s : Setting D) (i) :
    value (87 * span K n) (basic K n g s true) i =
      radix ^ g * center (CK.depth K n) (CK.layout K n s (.inl i)) := by
  have eq : CK.layout K n s (.inl i) = basic K n 0 s true i := by
    rw [CK.layout_q _ _ hr, basic, join, leading, Bool.cond_true, Nat.sub_zero, zero_add, alphabet_pow]
    exact mul_comm ..
  rw [eq, ← value, value_basic hg s _ (by unfold span; omega),
    value_basic (Nat.zero_le _) s _ (depth_lb hr)]
  simp only [leading, Bool.cond_true, Nat.sub_zero]
  have e := pow_add (radix : ℝ) (CK.unitD K n - g) g
  rw [Nat.sub_add_cancel hg] at e
  rw [e, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ radix_cast_pos.ne')]

lemma p_value (hr : CK.Room K n) (hg : g ≤ CK.unitD K n) (s : Setting D) (i) :
    value (87 * span K n) (basic K n g s false) i =
      center (CK.depth K n) (CK.layout K n s (.inr i)) / radix ^ g := by
  have eq : CK.layout K n s (.inr i) = basic K n 0 s false i := by
    rw [CK.layout_p _ _ hr, basic, join, leading, Bool.cond_false, pow_zero, mul_one, zero_add]
  rw [eq, ← value, value_basic hg s _ (by unfold span; omega),
    value_basic (Nat.zero_le _) s _ (depth_lb hr)]
  simp only [leading, Bool.cond_false, pow_zero, div_one]

end

/-- Unpack both stripes. -/
def unpack (n g : ℕ) (header : Header D) (u : Bool → Words D.d) : Setting D :=
  CK.unpack K n header fun q => rest (leading K n g q) (u q)

lemma unpack_basic {n} (hr : CK.Room K n) (g : ℕ) {s : Setting D} (hs : s.Fits K n) :
    unpack K n g s.head (basic K n g s) = s := by
  simpa only [unpack, rest_basic] using CK.unpack_stripe K n hr s hs

/-! ## Mass estimate -/

private lemma dist_of_bits (w t x y : ℕ) (hx : x.size ≤ w) (hy : y.size ≤ w)
    (same : ∀ i < w, w - 1 - i < t → x.testBit i = y.testBit i) :
    dist (x / (2 : ℝ) ^ w) (y / (2 : ℝ) ^ w) ≤ 1 / (2 : ℝ) ^ t := by
  have div : x / 2 ^ (w - t) = y / 2 ^ (w - t) := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i + (w - t) < w
    · exact same _ (by omega) (by omega)
    · rw [testBit_of_size_le (hx.trans (by omega)), testBit_of_size_le (hy.trans (by omega))]
  rcases le_total w t with le | le
  · rw [Nat.sub_eq_zero_of_le le, pow_zero, Nat.div_one, Nat.div_one] at div
    rw [div, dist_self]
    positivity
  have both : x ≤ y + 2 ^ (w - t) ∧ y ≤ x + 2 ^ (w - t) := by
    have dx := Nat.div_add_mod x (2 ^ (w - t))
    have dy := Nat.div_add_mod y (2 ^ (w - t))
    rw [div] at dx
    have mx := Nat.mod_lt x (Nat.two_pow_pos (w - t))
    have my := Nat.mod_lt y (Nat.two_pow_pos (w - t))
    omega
  have hxy : (x : ℝ) ≤ y + 2 ^ (w - t) := by exact_mod_cast both.1
  have hyx : (y : ℝ) ≤ x + 2 ^ (w - t) := by exact_mod_cast both.2
  have pow := pow_add (2 : ℝ) (w - t) t
  rw [Nat.sub_add_cancel le] at pow
  rw [pow, Real.dist_eq, ← sub_div, ← div_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ t)]
  exact div_le_div_of_nonneg_right
    (by est [hxy, hyx, pow_pos (show (0 : ℝ) < 2 by est) (w - t)]) (by positivity)

/-- Estimate mass ratios from one stripe and possibly partial other stripe. -/
def estimate (D : Dim) (n g : ℕ) (side : Bool) (u v : Words D.d) : ℝ × ℝ :=
  let get (a : Fin D.d) :=
    CK.getMass K n (fun q => rest (leading K n g q) (if q = side then u else v) a) side /
      (2 : ℝ) ^ K.massBits n
  (get (CK.axis0 D), get (CK.axis1 D))

lemma estimate_basic {n g h} (hr : CK.Room K n) (hg : g ≤ CK.unitD K n)
    {s : Setting D} (hs : s.Fits K n) (side : Bool) :
    dist (estimate K D n g side (basic K n g s side)
      (first h (basic K n g s (!side)))) (s.mass K n) ≤
        1 / 2 ^ (15 * CK.unitB K n + b * h) := by
  let len := b * h - CK.unitB K n
  let data (a : Fin D.d) q :=
    rest (leading K n g q)
      (if q = side then basic K n g s side else first h (basic K n g s (!side))) a

  have same (a) (q) (j) (hj : q = side ∨ j < len) :
      (data a q).testBit j = (CK.stripe K n s q a).testBit j := by
    unfold data
    split
    · subst q; rw [rest_basic]
    · rename_i ne
      have hj := hj.resolve_left ne
      have le : b * leading K n g q ≤ CK.unitB K n :=
        Nat.mul_le_mul_left _ (leading_le hg q)
      rw [← rest_basic K n g s q, show (!side) = q from by cases side <;> cases q <;> first
        | rfl
        | contradiction]
      simp only [rest, first, drop, cut, alphabet_pow, Nat.testBit_div_two_pow,
        Nat.testBit_mod_two_pow, decide_eq_true (show j + b * leading K n g q < b * h by omega),
        Bool.true_and]
  have bit (a : Fin D.d) (ha : a.val < 2) (i) (hi : i < K.massBits n)
      (hj : K.massBits n - 1 - i < 15 * CK.unitB K n + b * h) :
      (CK.getMass K n (data a) side).testBit i = (CK.massCol s a).testBit i :=
    CK.getMass_bit K n hr s a ha _ side len (same a) i hi (by omega)
  exact max_le
    (dist_of_bits _ _ _ _ (CK.getMass_size ..) hs.m0 (bit (CK.axis0 D) (by exact Nat.zero_lt_succ _)))
    (dist_of_bits _ _ _ _ (CK.getMass_size ..) hs.m1 (bit (CK.axis1 D) (by exact Nat.lt_succ_self _)))

variable {α : Type} {C : Ctx α} {m : Mode} {f : Filter α} {u n g : α → ℕ}
variable {s : α → Setting D} {r : α → Bool} {head : α → Header D}
variable {w : α → Bool → Words D.d} {x y : α → Words D.d}

@[nc] lemma runs_span (hn : Runs m C n) :
    Runs m C (fun a => span K (n a)) := by
  unfold span
  nc

@[nc] lemma poly_span (pn : IsPoly f u n) :
    IsPoly f u (fun a => span K (n a)) := by
  unfold span
  nc

@[nc] lemma runs_leading (hn : Runs m C n) (hg : Runs m C g) (hr : Runs m C r) :
    Runs m C (fun a => leading K (n a) (g a) (r a)) := by
  unfold leading
  nc

@[nc] lemma poly_leading (pn : IsPoly f u n) (pg : IsPoly f u g) :
    IsPoly f u (fun a => leading K (n a) (g a) (r a)) := by
  unfold leading
  refine ((CK.poly_unitD K pn).max pg).mono (.of_forall fun a => ?_)
  cases r a
  · exact le_max_right ..
  · exact (Nat.sub_le ..).trans (le_max_left ..)

@[nc] lemma runs_basic (hn : Runs m C n) (pn : C.Poly n) (hg : Runs m C g) (pg : C.Poly g)
    (hs : Runs m C s) :
    Runs m C (fun a => basic K (n a) (g a) (s a)) := by
  unfold basic
  nc

@[nc] lemma runs_unpack (hn : Runs m C n) (pn : C.Poly n) (hg : Runs m C g)
    (hhead : Runs m C head) (hw : Runs m C w) :
    Runs m C (fun a => unpack K (n a) (g a) (head a) (w a)) := by
  unfold unpack
  nc

@[nc] lemma runsR_estimate (hn : Runs m C n) (pn : C.Poly n) (hg : Runs m C g) (hr : Runs m C r)
    (hx : Runs m C x) (hy : Runs m C y) :
    RunsR m C (fun a => estimate K D (n a) (g a) (r a) (x a) (y a)) := by
  unfold estimate
  dsimp only
  apply RunsR.pair <;> apply RunsQ.runsR <;> nc

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Post

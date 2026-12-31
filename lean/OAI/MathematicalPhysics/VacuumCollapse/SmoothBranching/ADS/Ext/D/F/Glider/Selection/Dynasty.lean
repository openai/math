module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderStation

/-!
# Hierarchical separation of target pitches

F.F2. Here is a deterministic approach to avoiding the finite lists
of bad choices in splitting block charges into primary charges.
We ask that charges at a station decrease rapidly (with respect to
ordinary real constants depending on word length), including in
passing between blocks. We use the pitch-sign trick: on each primary

    q (Y² - C) = L,

with C the chosen sign and L large positive. We deduce
* word charges do not cancel;
* word slopes distinguish nonproportional words;
* if dispersion cancels and the signed total count is ±1,
  the word is a single primary up to sign.

All of this over the reals, intended to be applied to shadows
after picking the primaries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Selection

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

open scoped DPrice XPay ZoomCalc.ZMove

open J
open Finset

/-- Also allowing for elimination between two words. -/
def wider (N : ℕ) := 2 * N ^ 2 + 2 * N + 1

def factor (N : ℕ) := (10 * (100 * wider N)) ^ 2

lemma wider_pos (N) : 0 < wider N := by unfold wider; omega

lemma le_wider (N) : N ≤ wider N := by unfold wider; omega

lemma factor_pos (N) : 0 < factor N := by
  have := wider_pos N
  unfold factor
  positivity

variable {A : Type}

structure Hierarchy (A : Type) (N : ℕ) where
  q : A → ℝ
  Y : A → ℝ
  C : ℝ
  L : ℝ
  pos (i) : 0 < q i
  large (i) : 100 * q i ≤ L
  tilt (i) : 0 ≤ Y i
  one : |C| ≤ 1
  rule (i) : q i * (Y i ^ 2 - C) = L
  gap {i j} : i ≠ j → factor N * q i ≤ q j ∨ factor N * q j ≤ q i

def spin (w : Word A) : ℤ := w.dot (fun _ => 1)

lemma coeff_le (w : Word A) (i) : (w i).natAbs ≤ w.len := by
  by_cases h : w i = 0
  · simp [h]
  rw [Word.len_eq]
  exact single_le_sum (f := fun j => (w j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h)

lemma len_smul (a : ℤ) (w : Word A) : Word.len (a • w) = a.natAbs * w.len := by
  by_cases h : a = 0
  · simp [h]
  simp [Word.len_eq, Finsupp.support_smul_eq h, Int.natAbs_mul, mul_sum]

lemma smul_dot {M : Type} [AddCommGroup M] (a : ℤ) (w : Word A) (f : A → M) :
    Word.dot (a • w) f = a • w.dot f :=
  map_zsmul (Word.eval f) _ _

namespace Hierarchy

variable {N : ℕ} (h : Hierarchy A N) {i j : A} {w : Word A}

def B (i : A) : ℝ := h.q i * h.Y i

def T (w : Word A) : ℝ := w.dot h.B / w.dot h.q

def E (w : Word A) : ℝ := h.C + h.L * spin w / w.dot h.q

lemma high (i) : 9 < h.Y i := by
  have lo : 100 ≤ h.Y i ^ 2 - h.C :=
    le_of_mul_le_mul_left (by rw [h.rule]; rw [mul_comm]; exact h.large i) (h.pos i)
  nlinarith only [lo, (abs_le.mp h.one).1, h.tilt i]

lemma yp (i) : 0 < h.Y i := (by norm_num : (0 : ℝ) < 9).trans (h.high i)

lemma bp (i) : 0 < h.B i := mul_pos (h.pos i) (h.yp i)

lemma near (i) : |h.q i * h.Y i ^ 2 - h.L| ≤ h.L / 100 := by
  rw [show h.q i * h.Y i ^ 2 - h.L = h.q i * h.C by rw [← h.rule i]; ring,
    abs_mul, abs_of_pos (h.pos i)]
  refine (mul_le_of_le_one_right (h.pos i).le h.one).trans ?_
  linarith only [h.large i]

lemma compare (hne : i ≠ j) (hle : h.q j ≤ h.q i) :
    (100 * wider N) * h.q j ≤ h.q i ∧
    5 * h.Y i ≤ h.Y j ∧
    (100 * wider N) * h.B j ≤ h.B i := by
  let d : ℝ := 100 * wider N
  have hd : 1 ≤ d := by
    have : (1 : ℝ) ≤ wider N := by exact_mod_cast wider_pos N
    dsimp [d]; linarith only [this]
  have f : (factor N : ℝ) = 100 * d ^ 2 := by unfold factor; push_cast; dsimp [d]; ring
  have ff : 100 ≤ (factor N : ℝ) := by rw [f]; nlinarith only [hd]
  have r : factor N * h.q j ≤ h.q i := by
    refine (h.gap hne).resolve_left (not_le.mpr (hle.trans_lt ?_))
    exact lt_mul_of_one_lt_left (h.pos _) (by linarith only [ff])
  obtain ⟨il, ih⟩ := abs_le.mp (h.near i)
  obtain ⟨jl, jh⟩ := abs_le.mp (h.near j)
  refine ⟨(mul_le_mul_of_nonneg_right ?_ (h.pos _).le).trans r, ?_, ?_⟩
  · change d ≤ _
    rw [f]; nlinarith only [hd]
  · apply le_of_sq_le_sq _ (h.tilt j)
    apply le_of_mul_le_mul_left _ (h.pos j)
    have p := (mul_le_mul_of_nonneg_right ff (h.pos j).le).trans r
    linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg (h.Y i)), ih, il, jl]
  · apply le_of_sq_le_sq _ (h.bp i).le
    calc
      _ = (factor N * h.q j) * ((h.q j * h.Y j ^ 2) / 100) := by
        rw [f]; dsimp only [d, B]; ring
      _ ≤ h.q i * (h.q i * h.Y i ^ 2) := by
        have := h.pos j
        exact mul_le_mul r (by linarith only [ih, il, jh]) (by positivity) (h.pos i).le
      _ = _ := by unfold B; ring

structure Lead (w : Word A) (i : A) : Prop where
  bound : w.len ≤ wider N
  coeff : w i ≠ 0
  top (j : A) : w j ≠ 0 → h.q j ≤ h.q i

lemma lead_aux (hb : w.len ≤ wider N) (hw : w ≠ 0) : ∃ i, h.Lead w i := by
  obtain ⟨i, hi, hx⟩ := exists_max_image _ h.q (Finsupp.support_nonempty_iff.mpr hw)
  exact ⟨i, hb, Finsupp.mem_support_iff.mp hi, fun j hj => hx _ (Finsupp.mem_support_iff.mpr hj)⟩

lemma lead (hb : w.len ≤ N) (hw : w ≠ 0) : ∃ i, h.Lead w i :=
  h.lead_aux (hb.trans (le_wider N)) hw

namespace Lead
variable {h} (g : h.Lead w i)
include g

lemma tail (f : A → ℝ) (fp : ∀ j, 0 < f j)
    (fd : ∀ j, i ≠ j → h.q j ≤ h.q i → (100 * wider N) * f j ≤ f i) :
    |w.dot f - w i * f i| ≤ f i / 100 := by
  classical
  have W : (0 : ℝ) < wider N := by exact_mod_cast wider_pos N
  have hc : (w.len : ℝ) ≤ wider N := by exact_mod_cast g.bound
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 100) W)
  rw [Word.dot_def, ← sum_erase_add _ _ (Finsupp.mem_support_iff.mpr g.coeff), zsmul_eq_mul, add_sub_cancel_right]
  let d : ℝ := 100 * wider N
  change d * _ ≤ d * _
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by unfold d; positivity)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ w.support.erase i, |(w j : ℝ)| * f i := sum_le_sum fun j hj => by
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      rw [zsmul_eq_mul, abs_mul, abs_of_pos (fp j), mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (fd _ hne.symm (g.top _ (Finsupp.mem_support_iff.mp hj))) (abs_nonneg _)
    _ ≤ (w.len : ℝ) * f i := by
      rw [← sum_mul, Word.len_eq]; push_cast [Nat.cast_natAbs]
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => abs_nonneg _)) (fp i).le
    _ ≤ _ := by
      unfold d
      linarith only [mul_le_mul_of_nonneg_right hc (fp i).le]

lemma q : |w.dot h.q - w i * h.q i| ≤ h.q i / 100 :=
  g.tail _ h.pos fun _ e l => (h.compare e l).1

lemma b : |w.dot h.B - w i * h.B i| ≤ h.B i / 100 :=
  g.tail _ h.bp fun _ e l => (h.compare e l).2.2

lemma lo : h.q i / 2 < |w.dot h.q| := by
  have : (1 : ℝ) ≤ |(w i : ℝ)| := by exact_mod_cast Int.one_le_abs g.coeff
  have big : h.q i ≤ |w i * h.q i| := by
    rw [abs_mul, abs_of_pos (h.pos i)]
    exact le_mul_of_one_le_left (h.pos i).le this
  linarith only [(abs_le.mp (abs_abs_sub_abs_le_abs_sub (w.dot h.q) (w i * h.q i))).1,
    big, g.q, h.pos i]

lemma ne : w.dot h.q ≠ 0 :=
  abs_pos.mp ((half_pos (h.pos i)).trans g.lo)

lemma slope : w.dot h.B = h.T w * w.dot h.q :=
  (div_mul_cancel₀ _ g.ne).symm

lemma slope_eq {x : ℝ} (e : w.dot h.B = x * w.dot h.q) : h.T w = x :=
  (div_eq_iff g.ne).mpr e

lemma pitch : h.Y i < 2 * h.T w ∧ h.T w < 2 * h.Y i := by
  have : |h.T w - h.Y i| < h.Y i / 2 := by
    apply lt_of_mul_lt_mul_right _ (abs_nonneg (w.dot h.q))
    rw [← abs_mul, sub_mul, ← g.slope, abs_lt]
    obtain ⟨b1, b2⟩ := abs_le.mp g.b
    dsimp only [B] at b1 b2
    obtain ⟨q1, q2⟩ := abs_le.mp g.q
    have y := h.tilt i
    constructor <;>
      linarith only [b1, b2, mul_le_mul_of_nonneg_right q1 y, mul_le_mul_of_nonneg_right q2 y,
        mul_lt_mul_of_pos_right g.lo (h.yp i)]
  rw [abs_lt] at this
  constructor <;> linarith only [this.1, this.2]

lemma steep : 4 < h.T w := by
  linarith only [h.high i, g.pitch.1]

lemma uniq {v : Word A} (f : h.Lead v j) (e : h.T w = h.T v) : i = j := by
  by_contra ne
  rcases le_total (h.q i) (h.q j) with l | l
  · linarith only [(h.compare (Ne.symm ne) l).2.1, e, g.pitch.1, f.pitch.2, h.tilt j]
  · linarith only [(h.compare ne l).2.1, e, g.pitch.2, f.pitch.1, h.tilt i]

/-- If moments agree with the square of the slope, the tail satisfies
a special identity: the same bilinear test with the leading primary. -/
lemma bilinear (e : h.E w = h.T w ^ 2) :
    h.L * (spin w - (w i : ℝ)) =
      (h.T w + h.Y i) * (w.dot h.B - w i * h.B i)
        - (h.T w * h.Y i + h.C) * (w.dot h.q - w i * h.q i) := by
  have t : (h.T w ^ 2 - h.C) * w.dot h.q = h.L * spin w := by
    rw [← e, E, add_sub_cancel_left]
    exact div_mul_cancel₀ _ g.ne
  rw [g.slope, mul_sub, ← t, ← h.rule i]; unfold B; ring

lemma scalar : 0 < h.T w * h.Y i + h.C ∧
    h.T w * h.Y i + h.C < (h.T w + h.Y i) * h.Y i := by
  obtain ⟨c1, c2⟩ := abs_le.mp h.one
  constructor <;> nlinarith only [c1, c2, g.steep, h.high i]

lemma spin_eq (e : h.E w = h.T w ^ 2) : spin w = w i := by
  have p : 0 < h.T w + h.Y i := by linarith only [g.steep, h.high i]
  have lp : 0 < h.L := by linarith only [h.large i, h.pos i]
  suffices |spin w - (w i : ℝ)| < 1 by
    have : |spin w - w i| < 1 := by exact_mod_cast this
    rw [abs_lt] at this; omega
  apply lt_of_mul_lt_mul_left _ lp.le
  rw [← abs_of_pos lp, ← abs_mul, g.bilinear e, abs_of_pos lp]
  refine (abs_sub ..).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_pos p, abs_of_pos g.scalar.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left g.b p.le)
    (mul_le_mul g.scalar.2.le g.q (abs_nonneg _) (mul_nonneg p.le (h.tilt _)))).trans_lt ?_
  unfold B
  linarith only [mul_le_mul_of_nonneg_right g.pitch.2.le (show 0 ≤ h.q i * h.Y i from
    (h.bp i).le), (abs_le.mp (h.near i)).2, lp]

end Lead

lemma clear (hb : w.len ≤ N) (hw : w ≠ 0) : w.dot h.q ≠ 0 :=
  (h.lead hb hw).choose_spec.ne

lemma steep (hb : w.len ≤ N) (hw : w ≠ 0) : h.T w ^ 2 ≠ h.C := by
  apply ne_of_gt
  nlinarith only [(h.lead hb hw).choose_spec.steep, (abs_le.mp h.one).2]

lemma structural (hb : w.len ≤ N) (hw : w ≠ 0) (e : h.E w = h.T w ^ 2) :
    ∃ i, w = .single i (spin w) := by
  classical
  obtain ⟨i, g⟩ := h.lead hb hw
  have c := g.spin_eq e
  refine ⟨i, ?_⟩
  rw [c, ← sub_eq_zero]
  let v : Word A := w - .single i (w i)
  by_contra nz
  have sz : v.len ≤ wider N := (w.len_sub_le _).trans (by
    rw [Word.len_single]
    have := coeff_le w i
    unfold wider; omega)
  obtain ⟨j, f⟩ := h.lead_aux sz nz
  have ne : i ≠ j := by rintro rfl; simpa [v] using f.coeff
  have nzj : w j ≠ 0 := by simpa [v, Finsupp.single_apply, ne] using f.coeff
  have st : h.Y i ≤ h.T v := by
    linarith only [(h.compare ne (g.top j nzj)).2.1, f.pitch.1, h.tilt i]
  have eq : (h.T w + h.Y i) * h.T v = h.T w * h.Y i + h.C := by
    apply mul_right_cancel₀ f.ne
    rw [mul_assoc, ← f.slope]
    have := g.bilinear e
    rw [c, sub_self, mul_zero, eq_comm, sub_eq_zero] at this
    simpa only [v, Word.sub_dot, Word.single_dot, zsmul_eq_mul]
  exact (g.scalar.2.trans_le (mul_le_mul_of_nonneg_left st (by
    linarith only [g.steep, h.tilt i]))).ne' eq

lemma pair {v : Word A} (hb : w.len ≤ N) (hw : w ≠ 0)
    (hc : v.len ≤ N) (hv : v ≠ 0) (e : h.T w = h.T v) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a • w = b • v := by
  obtain ⟨i, g⟩ := h.lead hb hw
  obtain ⟨j, f⟩ := h.lead hc hv
  obtain rfl := g.uniq f e
  refine ⟨v i, w i, f.coeff, g.coeff, sub_eq_zero.mp ?_⟩
  by_contra nz
  let t : Word A := v i • w - w i • v
  have sz : t.len ≤ wider N := (Word.len_sub_le _ _).trans (by
    rw [len_smul, len_smul]
    have := Nat.mul_le_mul ((coeff_le w i).trans hb) hc
    have := Nat.mul_le_mul ((coeff_le v i).trans hc) hb
    rw [wider, sq]; omega)
  obtain ⟨j, d⟩ := h.lead_aux sz nz
  have eq : h.T w = h.T t := by
    refine (d.slope_eq ?_).symm
    simp only [t, Word.sub_dot, smul_dot, zsmul_eq_mul, g.slope, f.slope, e]
    ring
  obtain rfl := g.uniq d eq
  apply d.coeff
  simp [t, mul_comm]

end Hierarchy

/-! ## Uniform and shadow choices -/

lemma pick {B R S : Type} [Reps A R] [DiscreteZ A] [Reps B S] [Nonempty S]
    {t : Set B} {P : A × B → Prop}
    (ht : CompactZ t)
    (h : DetectOn (Set.univ ×ˢ t) (fun p => ¬ P p))
    (ok : ∀ a, ∃ b ∈ t, P (a, b)) :
    ∃ f, Lifts f ∧ ∀ a, f a ∈ t ∧ P (a, f a) := by
  obtain ⟨g, g_ok⟩ := ht.pick_closed h
  choose f b p l using fun a => g_ok (Set.mem_univ _) (ok a) (Reads.rep a)
  refine ⟨f, ⟨g, fun a _ x hx => (l a).congr ?_⟩, fun a => ⟨b a, p a⟩⟩
  exact ((Reads.rep a).ev_eq hx).mono (fun e => congrArg g e)

variable [Zoom]

lemma bright_of {x : K} {r} (h : Shadows x r) (nz : r ≠ 0) : Bright x :=
  ⟨h.limited, fun g => nz (h.uniq g)⟩

lemma of_bright {x : K} (h : Bright x) : ∃ r, Shadows x r ∧ r ≠ 0 := by
  obtain ⟨r, e⟩ := h.1
  exact ⟨_, e, fun hr => h.2 (hr ▸ e)⟩

lemma bright_exact {x : K} (h : Bright x) : ExactPrice 0 x := by
  obtain ⟨_, e, n⟩ := of_bright h
  exact e.exactPrice n

def Lum (x : K) : Prop := ∃ r, Shadows x r ∧ 0 < r

lemma shadow_near {x y : K} {r} (h : Shadows x r) (g : High 0 (y - x)) : Shadows y r := by
  simpa using g.shadows.add h

namespace Lum
variable {x y : K}

lemma pos : Lum x → 0 < x
  | ⟨_, e, h⟩ => e.pos h

lemma ne (h : Lum x) : x ≠ 0 := h.pos.ne'

lemma bright : Lum x → Bright x
  | ⟨_, e, h⟩ => bright_of e h.ne'

lemma exact (h : Lum x) : ExactPrice 0 x := bright_exact h.bright

lemma of_pos (p : 0 < x) (h : Bright x) : Lum x := by
  obtain ⟨_, e, n⟩ := of_bright h
  exact ⟨_, e, (e.nonneg p.le).lt_of_ne n.symm⟩

lemma cast {n : ℕ} (h : 0 < n) : Lum n := ⟨_, .natCast n, by exact_mod_cast h⟩

lemma add : Lum x → Lum y → Lum (x + y)
  | ⟨_, e, h⟩, ⟨_, f, g⟩ => ⟨_, e.add f, add_pos h g⟩

lemma mul : Lum x → Lum y → Lum (x * y)
  | ⟨_, e, h⟩, ⟨_, f, g⟩ => ⟨_, e.mul f, mul_pos h g⟩

lemma div : Lum x → Lum y → Lum (x / y)
  | ⟨_, e, h⟩, ⟨_, f, g⟩ => ⟨_, e.div f g.ne', div_pos h g⟩

lemma near : Lum x → High 0 (y - x) → Lum y
  | ⟨_, e, h⟩, g => ⟨_, shadow_near e g, h⟩

end Lum

/-! ## Targets in the kiosk -/

variable [Request] [Design] [Forecast]

section
variable (c : Chance)

abbrev cap := c.m.v 242.1

def denPart (i : Fin c.singers) : ℕ := factor (cap c) ^ i.val

def den : ℕ := ∑ i, denPart c i

lemma part_pos (i) : 0 < denPart c i := pow_pos (factor_pos _) _

lemma den_pos : 0 < den c :=
  sum_pos (fun _ _ => part_pos c _) univ_nonempty

def threshold : ℝ := den c * factor (cap c)

lemma threshold_ge : 1 ≤ threshold c :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast den_pos c)
    (by exact_mod_cast factor_pos (cap c))
end

variable (k : Kiosk)

abbrev Seat := Fin 2 × Fin k.c.singers

def notch (s : k.Stop) : K := k.c.penScale ^ 2 * (k.slope s).cu * k.c.mz

def block (s : k.Stop) (b : Fin 2) : K := notch k s * k.circuit.qty (s, b)

def target (i : k.Glider) : K :=
  block k i.1 i.2.1 * denPart k.c i.2.2 / den k.c

def height (s : k.Stop) : K := 100 * (block k s 0 + block k s 1)

def skew (C : k.Stop → K) (i : k.Glider) : K :=
  target k i * K.sqrt (C i.1 + height k i.1 / target k i)

structure Plan (C : k.Stop → K) : Prop extends Court k, k.Good (threshold k.c) where
  sign (s) : C s = 1 ∨ C s = -1
  sign_lift : Lifts C

variable {k}

/-- Choose signs with uniform lifting. The sign inequality, unlike a
specified tie breaker, is a closed condition. -/
lemma plan [GenericAPI.CompactTheory] (h : Court k) (g : k.Good (threshold k.c))
    {a} (p : k.emission.Priced a) :
    ∃ C, Plan k C ∧ ∀ i, k.emission.signTest i (a i) (C i) := by
  let v (i) := ((a i).2 - (a i).1 ^ 2 / (k.base i).c) / (k.base i).c
  have nz (i) : (k.base i).c ≠ 0 := (bright_exact (h.seat i).c).ne_zero
  have lift : Lifts v := by
    unfold v
    zmove [p.lifts, h.c]; exact fun i _ => nz i
  obtain ⟨f, lf, ok⟩ := pick (t := {1, -1}) (P := fun y => 0 ≤ y.2 * v y.1)
    (CompactZ.of_finite (by simp)) (by
      simp only [not_le]
      exact DetectOn.lt (by zmove [lift]; exact Set.mapsTo_univ ..) (by zmove [])) (by
        intro i
        rcases le_total 0 (v i) with z | z
        · exact ⟨1, by simp, by simpa⟩
        · exact ⟨-1, by simp, by simpa⟩)
  exact ⟨f, ⟨h, g, fun i => (ok i).1, lf⟩, fun i =>
    (neg_nonpos.mpr (mon_pos _).le).trans (ok i).2⟩

lemma block_sum (s : k.Stop) b : ∑ i, target k (s, b, i) = block k s b := by
  dsimp only [target]
  rw [← sum_div, ← mul_sum, ← Nat.cast_sum]
  exact mul_div_cancel_right₀ _ (Lum.cast (den_pos k.c)).ne

namespace Plan
open scoped ZoomCalc.ZMove.Side

variable {C : k.Stop → K} (h : Plan k C)
include h

lemma notch_pos (s) : 0 < notch k s :=
  mul_pos (mul_pos (pow_pos (mon_pos _) _) (h.seat s).cu) h.mz

lemma block_lum (s b) : Lum (block k s b) := by
  obtain ⟨m, p, bds⟩ := h.ok.near
  obtain ⟨lo, hi⟩ := bds (s, b)
  have p' := (Shadows.real m).pos p
  have pos := pos_of_mul_pos_right (h.G.trans_le lo) p'.le
  have ref : Lum (notch k s * k.c.G) := by
    refine Lum.of_pos (mul_pos (h.notch_pos _) h.G) ?_
    unfold notch
    rw [mul_assoc, mul_comm k.c.mz]
    exact h.bright s
  obtain ⟨r, e, rp⟩ := ref
  have lt : block k s b ≤ K.real m * (notch k s * k.c.G) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hi (h.notch_pos _).le
  obtain ⟨t, f⟩ := ((Shadows.real m).mul e).limited.of_le
    (mul_nonneg (h.notch_pos s).le pos.le) lt
  refine ⟨_, f, pos_of_mul_pos_right (rp.trans_le (e.le ((Shadows.real m).mul f) ?_)) p.le⟩
  rw [mul_left_comm (K.real m)]
  exact mul_le_mul_of_nonneg_left lo (h.notch_pos _).le

lemma target_lum (i) : Lum (target k i) :=
  ((h.block_lum ..).mul (Lum.cast (part_pos ..))).div (Lum.cast (den_pos _))

lemma target_le (s b i) : target k (s, b, i) ≤ block k s b := by
  rw [← block_sum]
  exact single_le_sum (f := fun j => target k (s, b, j)) (fun _ _ => (h.target_lum _).pos.le)
    (mem_univ _)

lemma notch_lift : Lifts (notch k) := by unfold notch; zmove [h.cu]

lemma block_lift : Lifts (Function.uncurry (block k)) := by
  change Lifts (fun x => notch k x.1 * k.circuit.qty x)
  zmove [h.notch_lift, h.ok.lift_qty]; zside

lemma target_lift : Lifts (target k) := by
  have f : Lifts fun i => (denPart k.c i : K) := lifts_standard _
  unfold target
  zmove [h.block_lift] <;> try zside
  exact f.comp (by zmove) (by zside)

lemma skew_lift : Lifts (skew k C) := by
  unfold skew height
  zmove [h.target_lift, h.sign_lift, h.block_lift] <;> try zside
  exact fun _ _ => (h.target_lum _).ne

lemma within (s b i j) (ij : i < j) :
    factor (cap k.c) * target k (s, b, i) ≤ target k (s, b, j) := by
  dsimp only [target]
  rw [← mul_div_assoc, mul_left_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (h.block_lum ..).pos.le
  exact_mod_cast (show factor (cap k.c) * denPart k.c i ≤ denPart k.c j by
    rw [denPart, denPart, ← pow_succ']
    exact pow_le_pow_right₀ (factor_pos _) ij)

lemma between (s i j) :
    factor (cap k.c) * target k (s, 1, i) ≤ target k (s, 0, j) := by
  refine (mul_le_mul_of_nonneg_left (h.target_le ..) (by positivity)).trans ?_
  rw [target]
  apply (le_div_iff₀ (Lum.cast (den_pos k.c)).pos).mpr
  have t := mul_le_mul_of_nonneg_left (h.ok.ratios s) (h.notch_pos s).le
  rw [threshold, map_mul, map_natCast, map_natCast, mul_left_comm] at t
  change (den k.c * factor (cap k.c) : K) * block k s 1 ≤ block k s 0 at t
  rw [mul_comm, ← mul_assoc]
  exact t.trans (le_mul_of_one_le_right (h.block_lum ..).pos.le
    (by exact_mod_cast part_pos k.c j))

lemma apart (s) {i j : Seat k} (n : i ≠ j) :
    factor (cap k.c) * target k (s, i) ≤ target k (s, j) ∨
    factor (cap k.c) * target k (s, j) ≤ target k (s, i) := by
  obtain ⟨b, i⟩ := i; obtain ⟨c, j⟩ := j
  by_cases e : b = c
  · subst c
    have : i ≠ j := by rintro rfl; exact n rfl
    rcases this.lt_or_gt with l | l
    · exact .inl (h.within _ _ _ _ l)
    · exact .inr (h.within _ _ _ _ l)
  fin_cases b <;> fin_cases c
  · exact (e rfl).elim
  · exact .inr (h.between ..)
  · exact .inl (h.between ..)
  · exact (e rfl).elim

lemma large (s) (i : Seat k) : 100 * target k (s, i) ≤ height k s := by
  obtain ⟨b, i⟩ := i
  rw [height]
  refine mul_le_mul_of_nonneg_left ((h.target_le ..).trans ?_) (by norm_num)
  fin_cases b
  · exact le_add_of_nonneg_right (h.block_lum ..).pos.le
  · exact le_add_of_nonneg_left (h.block_lum ..).pos.le

lemma height_lum (s) : Lum (height k s) :=
  Lum.mul ⟨_, .ofNat _, by norm_num⟩ ((h.block_lum ..).add (h.block_lum ..))

lemma one (s) : ∃ r, Shadows (C s) r ∧ |r| ≤ 1 := by
  rcases h.sign s with e | e <;> rw [e]
  · exact ⟨_, .one, by norm_num⟩
  · exact ⟨_, .neg .one, by norm_num⟩

lemma hierarchy (s) : ∃ d : Hierarchy (Seat k) (cap k.c),
    Shadows (C s) d.C ∧
    (∀ i, Shadows (target k (s, i)) (d.q i)) ∧
    (∀ i, Shadows (skew k C (s, i)) (d.B i)) := by
  obtain ⟨c, cs, cb⟩ := h.one s
  obtain ⟨L, ls, _⟩ := h.height_lum s
  choose q qs qp using fun i => h.target_lum (s, i)
  have hi (i) : 100 * q i ≤ L :=
    ((Shadows.ofNat _).mul (qs i)).le ls (h.large ..)
  refine ⟨⟨q, fun i => √(c + L / q i), c, L, qp, hi,
    fun _ => Real.sqrt_nonneg _, cb, ?_, ?_⟩, cs, qs, fun i => ?_⟩
  · intro i
    rw [Real.sq_sqrt, add_sub_cancel_left, mul_div_cancel₀ _ (qp i).ne']
    linarith only [(le_div_iff₀ (qp i)).mpr (hi i), (abs_le.mp cb).1]
  · intro i j n
    rcases h.apart s n with b | b
    · exact .inl (((Shadows.natCast _).mul (qs _)).le (qs _) b)
    · exact .inr (((Shadows.natCast _).mul (qs _)).le (qs _) b)
  · exact (qs i).mul (cs.add (ls.div (qs i) (qp i).ne')).sqrt

lemma skew_price (i) : Price 0 (skew k C i) :=
  ((h.hierarchy i.1).choose_spec.2.2 i.2).price

local notation "ω" => k.c.ω

lemma notch_price (s) : Price (ω * 0.99999) (notch k s) := by
  rw [notch, Planted.α_sq]
  dprice k.c.y.pos [(h.seat s).drift.cu_price, h.small]

/-- Small common denominator for approximate commensurability. -/
lemma approx (s) : ∃ D, Low 0 D ∧ Price (-k.c.circuitFee) D ∧
    ∀ i, ∃ m, IntK m ∧ Price (ω * 0.99) (D * target k (s, i) - m) := by
  obtain ⟨a, b, ai, bi, n, ap, _, err⟩ := h.ok.approx s
  have alo : Low 0 a := by
    refine (show Low 0 (1 : K) by dprice []).of_abs_le ?_
    rcases n.lt_or_gt with l | l
    · rw [abs_of_neg l, abs_one]
      linarith only [ai.add_one_le .zero l]
    · simpa [abs_of_pos l] using IntK.zero.add_one_le ai l
  have one := h.block_lum s 1
  have dn := Lum.cast (den_pos k.c)
  refine ⟨(a / block k s 1) * den k.c, ?_, ?_, ?_⟩
  · dprice k.c.y.pos [alo, one.exact, dn.exact]
  · dprice k.c.y.pos [ap, one.exact, dn.exact]
  · rintro ⟨u, i⟩
    dsimp only [target]
    rw [mul_assoc (a / _), mul_div_cancel₀ _ dn.ne, ← mul_assoc (a / _)]
    fin_cases u
    · refine ⟨b * denPart k.c i, bi.mul (.natCast _), ?_⟩
      rw [← sub_mul]
      have eq : a / block k s 1 * block k s 0 - b =
          notch k s * (a * k.circuit.qty (s, 0) - b * k.circuit.qty (s, 1)) / block k s 1 := by
        field_simp [one.ne]; unfold block; ring
      change Price _ ((a / block k s 1 * block k s 0 - b) * _)
      rw [eq]
      dprice k.c.y.pos [one.exact, h.notch_price s, err]
    · refine ⟨_, ai.mul (.natCast (denPart k.c i)), ?_⟩
      change Price _ (a / block k s 1 * block k s 1 * _ - _)
      rw [div_mul_cancel₀ _ one.ne, sub_self]; exact .zero

end Plan

/-! ## Word operations -/

section
omit [Request] [Design] [Forecast]
variable (w : Word A)

section
omit [Zoom]
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

lemma dot_fst (f : A → X × Y) : (w.dot f).1 = w.dot (fun i => (f i).1) :=
  w.map_dot (.fst X Y) f

lemma dot_snd (f : A → X × Y) : (w.dot f).2 = w.dot (fun i => (f i).2) :=
  w.map_dot (.snd X Y) f

lemma dot_add (f g : A → X) : w.dot f + w.dot g = w.dot (fun i => f i + g i) :=
  (w.dot_add _ _).symm

lemma dot_sub (f g : A → X) : w.dot f - w.dot g = w.dot (fun i => f i - g i) :=
  (w.dot_sub _ _).symm

variable {R : Type} [Ring R]

lemma mul_dot (c : R) (f : A → R) : c * w.dot f = w.dot (fun i => c * f i) :=
  w.map_dot (.mulLeft c) _

lemma spin_mul (c : R) : (spin w : R) * c = w.dot (fun _ => c) := by
  simp [spin, Word.dot_def, zsmul_eq_mul, sum_mul]

end

lemma isum {I : Type} {s : Finset I} {f : I → K} (h : ∀ i ∈ s, IntK (f i)) :
    IntK (∑ i ∈ s, f i) :=
  sum_induction _ _ (fun _ _ => IntK.add) .zero h

lemma dot_int {f : A → K} (h : ∀ i, IntK (f i)) : IntK (w.dot f) :=
  isum fun i _ => by simp only [zsmul_eq_mul]; exact (.mul (.intCast _) (h i))

lemma dot_price {p} {f : A → K} (h : ∀ i, Price p (f i)) : Price p (w.dot f) := by
  rw [Word.dot_def]
  refine Price.sum fun i _ => ?_
  simpa [zsmul_eq_mul] using (Price.intCast (w i)).mul (h i)

lemma dot_shadow {f : A → K} {g} (h : ∀ i, Shadows (f i) (g i)) :
    Shadows (w.dot f) (w.dot g) := by
  simp only [Word.dot_def, zsmul_eq_mul]
  exact Shadows.sum fun i _ => .mul (.intCast _) (h i)

lemma lab_dot (f : A → Freq) (b : J.Frame) :
    b.lab (w.dot f) = w.dot (fun i => b.lab (f i)) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp only [J.Frame.lab, dot_fst, dot_snd, mul_dot, dot_add]

end

lemma localize {s} {w} (hw : LocalWord k s w) :
    ∃ v : Word (Seat k), w = v.push (s, ·) ∧ w.len = v.len := by
  let v := w.push Prod.snd
  have e : w = v.push (s, ·) := by
    unfold v
    rw [← Word.push_comp, ← Word.dot_one_map]
    refine w.dot_one.symm.trans (w.dot_congr ?_)
    rintro ⟨t, i⟩ h
    have : t = s := hw _ (Finsupp.mem_support_iff.mp h)
    subst t
    rfl
  exact ⟨v, e, by rw [e, Word.len_push]; exact fun _ _ h => (Prod.mk.inj h).2⟩

/-! ## Actual pitches at their targets to high accuracy -/

variable (k) in
def chime (s : k.Stop) : K := (k.base s).Ω + (k.base s).Φ / 2

local notation "ω" => k.c.ω
local notation "bill" => k.c.y.pos

variable (k) in
def returnFee (s : k.Stop) (l : Label) :=
  l.ell + chime k s + (k.base s).c * l.b ^ 2 / l.q

structure Aligned (C : k.Stop → K) (f : Folio k) : Prop extends Plan k C where
  q_tip (i) : Price (ω * 0.488) ((f.lab i).q - target k i)
  b_tip (i) : Price (ω * 0.488) ((f.lab i).b - mon (ω * 0.38) * skew k C i)
  tuned (i) : Price (ω * 0.85) (returnFee k i.1 (f.lab i))
  linked (i) :
    let l := (k.slope i.1).lab (f.tone i, f.freq i)
    (f.lab i).1 = l.1 ∧ IntK ((f.lab i).ell - l.ell)

abbrev Code (k : Kiosk) := Hierarchy (Seat k) (cap k.c)

structure Casts (f : Folio k) (s : k.Stop) (d : Code k) : Prop where
  q (i) : Shadows (f.lab (s, i)).q (d.q i)
  b (i) : Shadows (mon (ω * (-0.38)) * (f.lab (s, i)).b) (d.B i)

lemma mon_disperse : mon (ω * (-0.38)) ^ 2 = mon (ω * (-0.76)) := by
  rw [sq, ← mon_add]; congr 1; ring

section
variable (f : Folio k) (s : k.Stop) (w : Word (Seat k))

def chord : Label := w.dot (fun i => f.lab (s, i))

def modal : K := (chord f s w).ell + spin w * chime k s

/-- in the dispersion scale -/
def bass : K := mon (ω * (-0.38)) * (chord f s w).b

def shake : K := (mon (ω * (-0.76)) / -(k.base s).c) * modal f s w

/-- delegate this word to the ray station -/
def project : Ray.Emission.Word :=
  w.dot fun i =>
    let l := f.lab (s, i)
    let ν := (f.tone (s, i), f.freq (s, i))
    (ν, 1, l.ell - ((k.slope s).lab ν).ell)

lemma proj_freq : (project f s w).freq =
    (w.dot (fun i => f.tone (s, i)), w.dot (fun i => f.freq (s, i))) := by
  apply Prod.ext <;> simp [project, Ray.Emission.Word.freq, dot_fst, dot_snd]

lemma proj_spin : (project f s w).spin = spin w := by
  simp only [project, Ray.Emission.Word.spin, dot_fst, dot_snd]
  simpa using (spin_mul w (1 : K)).symm

lemma chord_q : (chord f s w).q = w.dot (fun i => (f.lab (s, i)).q) := by
  simp only [Label.q, chord, dot_fst, dot_snd]

lemma chord_b : (chord f s w).b = w.dot (fun i => (f.lab (s, i)).b) := by
  simp only [Label.b, chord, dot_fst]

lemma chord_ell : (chord f s w).ell = w.dot (fun i => (f.lab (s, i)).ell) :=
  dot_snd w _

lemma proj_detune :
    k.emission.detune s 1 (project f s w) = modal f s w := by
  rw [Ray.Emission.detune, proj_spin, one_mul, modal]
  apply congrArg (· + _)
  rw [chord_ell]
  change ((k.slope s).lab _).2 + _ = _
  simp only [project, Ray.Emission.Word.freq, Ray.Emission.Word.j, dot_fst, lab_dot,
    dot_snd, dot_add, Label.ell, add_sub_cancel]

end

variable {C : k.Stop → K} {f : Folio k}

namespace Aligned
variable (h : Aligned C f)
include h

lemma casts (s) : ∃ d : Code k, Casts f s d ∧ Shadows (C s) d.C := by
  obtain ⟨d, cs, qs, bs⟩ := h.toPlan.hierarchy s
  refine ⟨d, ⟨fun i => shadow_near (qs i) ((h.q_tip _).high (by xpay bill [])), ?_⟩, cs⟩
  intro i
  apply shadow_near (bs i)
  have z := (ExactPrice.mon (ω * (-0.38))).price.mul (h.b_tip (s, i))
  rw [mul_sub, ← mul_assoc, ← mon_add,
    show ω * (-0.38) + ω * 0.38 = 0 by ring, mon_zero, one_mul] at z
  exact z.high (by xpay bill [])

lemma above (i) : Lum (f.lab i).q :=
  (h.toPlan.target_lum _).near ((h.q_tip i).high (by xpay bill []))

lemma pitch (i) : Price (ω * 0.38) (f.lab i).b := by
  dprice bill [h.toPlan.skew_price i, h.b_tip i]

lemma c_exact (s) : ExactPrice 0 (k.base s).c :=
  bright_exact (h.seat s).c

lemma key_low (i) : Price (ω * 0.76) ((f.lab i).ell + chime k i.1) := by
  have t := h.tuned i
  unfold returnFee at t
  dprice bill [(h.above i).exact, h.c_exact i.1, h.pitch i, t]

lemma key (i) : Price 0 (f.lab i).ell := by
  have t := h.key_low i
  unfold chime at t
  dprice bill [t, (h.seat i.1).Ω.price, (h.seat i.1).Φ.price]

lemma proj_base (s w) :
    (k.emission.lab s (project f s w)).1 = (chord f s w).1 := by
  change ((k.slope s).lab (project f s w).1).1 = _
  simp only [project, dot_fst, lab_dot, chord]
  exact w.dot_congr fun i _ => (h.linked (s, i)).1.symm

lemma proj_q (s w) :
    (k.emission.lab s (project f s w)).q = (chord f s w).q :=
  congrArg Prod.snd (h.proj_base ..)

lemma proj_j (s w) : IntK (project f s w).j := by
  simp only [project, Ray.Emission.Word.j, dot_snd]
  exact dot_int w fun i => (h.linked (s, i)).2

lemma chord_pitch (s w) : Price (ω * 0.38) (chord f s w).b := by
  rw [chord_b]; exact dot_price w fun _ => h.pitch _

lemma chord_key (s w) : Price 0 (chord f s w).ell := by
  rw [chord_ell]; exact dot_price w fun _ => h.key _

lemma clean (s w) : Price (ω * 0.76) (modal f s w) := by
  rw [modal, chord_ell, spin_mul, dot_add]
  exact dot_price w fun i => h.key_low (s, i)

lemma shadow_key {s d} (g : Casts f s d) (i) :
    Shadows ((mon (ω * (-0.76)) / -(k.base s).c) * ((f.lab (s, i)).ell + chime k s))
      (d.C * d.q i + d.L) := by
  have y := ((g.b i).pow 2).div (g.q i) (d.pos i).ne'
  have r : d.B i ^ 2 / d.q i = d.C * d.q i + d.L := by
    rw [div_eq_iff (d.pos i).ne', ← d.rule i, Hierarchy.B]; ring
  rw [r, mul_pow, mon_disperse] at y
  apply shadow_near y
  have hi : High 0 ((mon (ω * (-0.76)) / -(k.base s).c)
      * returnFee k s (f.lab (s, i))) := by
    have t : Price _ (returnFee k s (f.lab (s, i))) := h.tuned (s, i)
    dprice bill [t, h.c_exact s]
  convert hi using 1
  unfold returnFee
  field_simp [(h.c_exact s).ne_zero]; ring

lemma shadow_shake {s d} (g : Casts f s d) (w) :
    Shadows (shake f s w) (d.C * w.dot d.q + spin w * d.L) := by
  rw [shake, modal, chord_ell, spin_mul, dot_add, mul_dot, mul_dot, spin_mul, dot_add]
  exact dot_shadow w (h.shadow_key g)

end Aligned

variable {s : k.Stop} {w : Word (Seat k)} {d : Code k}

structure Spoken (w : Word (Seat k)) : Prop where
  len : w.len ≤ cap k.c
  nz : w ≠ 0

lemma Spoken.clear (h : Spoken w) (d : Code k) : w.dot d.q ≠ 0 :=
  d.clear h.len h.nz

lemma Casts.shadow_q (g : Casts f s d) (w) :
    Shadows (chord f s w).q (w.dot d.q) := by
  rw [chord_q]
  exact dot_shadow w g.q

lemma Casts.shadow_T (g : Casts f s d) (b : Spoken w) :
    Shadows (bass f s w / (chord f s w).q) (d.T w) := by
  rw [bass, chord_b, mul_dot]
  exact (dot_shadow w g.b).div (g.shadow_q _) (b.clear d)

lemma gy (p : ℝ) : k.emission.gy p = ω * p := rfl

namespace Aligned
variable (h : Aligned C f)
include h

lemma shadow_E (g : Casts f s d) (b : Spoken w) :
    Shadows (shake f s w / (chord f s w).q) (d.E w) := by
  have t := (h.shadow_shake g w).div (g.shadow_q _) (b.clear d)
  convert t using 1
  unfold Hierarchy.E
  field_simp [b.clear d]

lemma chord_bright (s) (b : Spoken w) : Bright (chord f s w).q := by
  obtain ⟨d, g, _⟩ := h.casts s
  exact bright_of (g.shadow_q _) (b.clear d)

lemma proj_U (g : Casts f s d) (b : Spoken w) :
    Shadows (k.emission.U s 1 (project f s w)) (d.E w) := by
  rw [Ray.Emission.U, h.proj_q, proj_detune]
  convert h.shadow_E g b using 1
  change -modal f s w / (k.base s).c / _ * mon (ω * (-0.76)) = _
  rw [shake, div_neg]
  ring

lemma proj_T (g : Casts f s d) (b : Spoken w) :
    Shadows (k.emission.T s (project f s w)) (d.T w) := by
  rw [Ray.Emission.T, Label.pitch, Label.q, Label.b, h.proj_base]
  convert g.shadow_T b using 1
  change (chord f s w).b / (chord f s w).q * mon (ω * (-0.38)) = _
  unfold bass
  ring

lemma solo (s) (b : Spoken w) :
    k.emission.Solo s 1 (C s) (project f s w) := by
  obtain ⟨d, g, cs⟩ := h.casts s
  have q := bright_exact (h.chord_bright s b)
  have u := h.proj_U g b
  have t := h.proj_T g b
  refine ⟨?_, ?_, ?_, ?_, h.proj_j .., u.limited, t.limited, ?_⟩
  · rw [h.proj_q]
    exact q.price.mono (by rw [gy]; xpay bill [])
  · rw [h.proj_q]
    exact q.low.mono (by rw [gy]; xpay bill [])
  · rw [proj_spin]; exact .intCast _
  · rw [proj_spin]
    exact (Price.intCast _).mono (by rw [gy]; xpay bill [])
  · rw [proj_spin]; intro z
    have : spin w = 0 := by exact_mod_cast z
    rw [show d.E w = d.C by simp [Hierarchy.E, this]] at u
    exact ⟨by simpa using u.sub cs,
      fun e => d.steep b.len b.nz (sub_eq_zero.mp (((t.pow 2).sub cs).uniq e))⟩

local notation "ε" => Ray.Emission.eta

lemma rational (s) :
    ∃ D, ∀ w, Spoken w → ∃ m, IntK m ∧ Price (ω * (-ε)) m ∧ m ≠ 0 ∧
      Price (ω * 0.487) (D * (chord f s w).q - m) := by
  obtain ⟨D, lo, p, g⟩ := h.toPlan.approx s
  choose m mi err using g
  refine ⟨D, fun w b => ?_⟩
  have e : Price (ω * 0.487) (D * (chord f s w).q - w.dot m) := by
    rw [chord_q, mul_dot, dot_sub]
    refine dot_price w (fun i => ?_)
    rw [← sub_add_sub_cancel (D * _) (D * target k (s, i)) (m i), ← mul_sub]
    dprice bill [h.q_tip (s, i), p, err i]
  have q := bright_exact (h.chord_bright s b)
  refine ⟨_, dot_int w mi, ?_, ?_, e⟩
  · dprice (menu := k.c.m) bill [e, q, p]
  · dprice bill [e, q, lo]

lemma pair (s) {v} (t : Spoken w) (u : Spoken v) :
    k.emission.Pair s (project f s w) (project f s v) := by
  rw [Ray.Emission.Pair, gy, gy, h.proj_q, h.proj_q]
  obtain ⟨d, g, _⟩ := h.casts s
  by_cases e : d.T w = d.T v
  · obtain ⟨a, b, na, nb, p⟩ := d.pair t.len t.nz u.len u.nz e
    have small (z : ℤ) : Price (ω * (-ε)) (z : K) :=
      (Price.intCast _).mono (by xpay bill [])
    refine ⟨_, _, .intCast a, .intCast b, by exact_mod_cast na, by exact_mod_cast nb,
      small _, small _, ?_, .inl ?_⟩
    · rw [chord_q, chord_q, ← zsmul_eq_mul, ← zsmul_eq_mul, ← smul_dot,
        ← smul_dot, p, sub_self]
      exact .zero
    · rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      unfold project
      rw [← smul_dot, ← smul_dot, p]
  obtain ⟨D, ap⟩ := h.rational s
  obtain ⟨b, bi, bp, bn, be⟩ := ap w t
  obtain ⟨a, ai, ap, an, ae⟩ := ap v u
  refine ⟨_, _, ai, bi, an, bn, ap, bp, ?_, .inr (fun z => e (sub_eq_zero.mp
    (((h.proj_T g t).sub (h.proj_T g u)).uniq z)))⟩
  let q := fun j => (chord f s j).q
  rw [show a * q w - b * q v = (D * q w - b) * q v - (D * q v - a) * q w by ring]
  simpa using Price.sub (be.mul (h.chord_bright s u).1.price)
    (ae.mul (h.chord_bright s t).1.price)

lemma captures (s) {a} (test : k.emission.signTest s a (C s)) :
    Captures k f.freq f.tone s a := by
  obtain ⟨_, clock⟩ := h.time
  let W (m : ℕ) := {n | ∃ w : Word (Seat k), w.len ≤ m ∧ project f s w = n}
  have z : project f s 0 = 0 := by simp [project]
  have pull {n} (i : n ∈ W (cap k.c)) (o : n ≠ 0) : ∃ w, Spoken w ∧ project f s w = n := by
    obtain ⟨w, l, rfl⟩ := i
    exact ⟨w, ⟨l, by rintro rfl; exact o z⟩, rfl⟩
  refine ⟨W, C s, ⟨.inl rfl, h.sign _, test, clock.inherited_int, inv_pos.mpr clock.inherited_pos,
    ?_, ?_, ⟨0, by simp, z⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [gy]
    dprice (menu := k.c.m) bill [clock.inherited_low]
  · rintro _ _ l _ ⟨w, b, rfl⟩
    exact ⟨_, b.trans l, rfl⟩
  · rintro _ _ _ _ ⟨w, b, rfl⟩ ⟨v, l, rfl⟩
    exact ⟨w + v, (w.len_add_le v).trans (add_le_add b l), Word.add_dot ..⟩
  · intro _ i o
    obtain ⟨_, b, rfl⟩ := pull i o
    exact h.solo s b
  · intro _ _ i o j p
    obtain ⟨_, b, rfl⟩ := pull i o
    obtain ⟨_, t, rfl⟩ := pull j p
    exact h.pair s b t
  · intro w l
    obtain ⟨v, rfl, e⟩ := localize l
    exact ⟨project f s v, ⟨v, e.ge, rfl⟩, by rw [proj_freq, Word.push_dot, Word.push_dot]⟩

/-- Cancellation test, used in wave solving (in the structural
case of spin, oscillator index and deck in agreement). -/
lemma line (b : Spoken w)
    (tiny : Price (ω * 0.77)
      (modal f s w + (k.base s).c * (chord f s w).b ^ 2 / (chord f s w).q)) :
    ∃ i, w = .single i (spin w) := by
  obtain ⟨d, g, _⟩ := h.casts s
  apply d.structural b.len b.nz
  apply sub_eq_zero.mp
  apply ((h.shadow_E g b).sub ((g.shadow_T b).pow 2)).uniq
  apply High.shadows
  have q := bright_exact (h.chord_bright s b)
  have c := h.c_exact s
  have eq : shake f s w / (chord f s w).q - (bass f s w / (chord f s w).q) ^ 2 =
      (mon (ω * (-0.76)) / -(k.base s).c) *
        (modal f s w + (k.base s).c * (chord f s w).b ^ 2 / (chord f s w).q) / (chord f s w).q := by
    rw [shake, bass, div_pow, mul_pow, mon_disperse]
    field_simp [q.ne_zero, c.ne_zero]
    ring
  rw [eq]
  dprice bill [q, c, tiny]

end Aligned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Selection

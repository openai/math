module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.World
import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Restore.Pulse
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD
open CB NC Filter World Macro

variable {d : ℕ}

/-- Crossed data for one side. Both displacements in working units. -/
structure Cross (d : ℕ) where
  pos : Fin d → ℕ
  pay : Fin d → ℕ
  far : Fin d → ℕ
  flag : Bool
  coarse : Pairs d ℝ
  fine : Pairs d ℝ

namespace Cross

def heights (r : Fin d) (h : ℕ) : Lens d :=
  Sum.elim (fun i => if i = r then 87 * h else 79 * h) (fun _ => 80 * h)

variable (K : Knobs) (n h : ℕ) (x : Cross d)

def near (h : ℕ) (x : Cross d) : Fin d → ℕ := fun i => cut (79 * h) (x.pos i)

def stage : Stacks d := Sum.elim x.pos x.pay

def goal (side : Bool) : Stacks d :=
  bif side then Sum.elim (x.near h) x.far else Sum.elim x.far (x.near h)

def launch : Pairs d ℝ :=
  anchors K n (fun _ => 87 * h) x.stage + x.fine + x.coarse

def src : State d :=
  ⟨Rev.toggle 0 1 x.flag, Lift.center (fun a => x.launch K n h a)⟩

def dst (side : Bool) : State d :=
  ⟨0, place K n (fun _ => 87 * h) (x.goal h side)⟩

def domain : Set (Pairs d ℂ) := {z | ‖z‖ ≤ room K n (87 * h) / 4}

structure Good (r : Fin d) (B : ℕ) : Prop where
  fits : Fits (heights r h) x.stage
  far (i) : (x.far i).size ≤ b * (79 * h)
  record : x.coarse (.inl r) = 0 ∧ x.fine (.inl r) = 0
  coarse (a) : |x.coarse a| ≤ K.tablet n / 32
  fine (a) : |x.fine a| ≤ room K n (heights r h a) / 4
  dyad (a) : Two.DyadAt (B * n) (x.coarse a) ∧ Two.DyadAt (B * n) (x.fine a)

variable {α β : Type}

/-- Contract hypotheses on a family. `h` is a block length in digits,
public. `r` is the fixed record axis. -/
structure Family (K : Knobs) (W : World α β) (r : Fin d) (h : α → ℕ)
    (B : ℕ) (x : β → Cross d) : Prop where
  blocks : Runs .nc W.C h
  size : ∀ᶠ a in W.C.l, 0 < h a ∧ 87 * h a ≤ W.C.n a
  good : ∀ᶠ i in W.D.l, (x i).Good K (W.n i) (h (W.p i)) r B
  pos : Runs (slow K) W.D (fun i => (x i).pos)
  pay : Runs (slow K) W.D (fun i => (x i).pay)
  far : Runs (slow K) W.D (fun i => (x i).far)
  flag : Runs (slow K) W.D (fun i => (x i).flag)
  coarse : RunsR (slow K) W.D (fun i => (x i).coarse)
  fine : RunsR (slow K) W.D (fun i => (x i).fine)
  read {γ : Type} {C : Ctx γ} {f} (v : W.View C f)
      (recAxis : Runs .nc C (fun a => (x (f a)).pos r)) :
    Runs (slow K) C (fun a => (x (f a)).flag) ∧
    RunsR (slow K) C (fun a => (x (f a)).coarse)
  both {γ : Type} {C : Ctx γ} {f} (v : W.View C f)
      (near : Runs .nc C (fun a => (x (f a)).near (h (W.p (f a)))))
      (far : Runs .nc C (fun a => (x (f a)).far)) :
    Ext W.D C f
  split {γ : Type} {C : Ctx γ} {f} (v : W.View C f) (j : ℕ) (hj : j ≤ 79)
      (pos : Runs .nc C (fun a => (x (f a)).pos))
      (far : Runs .nc C (fun a i => cut (j * h (W.p (f a))) ((x (f a)).far i)))
      (pay : Runs .nc C (fun a i => drop (j * h (W.p (f a))) ((x (f a)).pay i))) :
    Ext W.D C f

end Cross

/-- Restore on either side. -/
def Restore {G : Alphabet d} (E : Engine G) (K : Knobs) : Prop :=
  ∀ {α β : Type} {W : World α β} {r : Fin d} {h : α → ℕ} {B} {x : β → Cross d},
    Cross.Family K W r h B x →
    ∀ side, W.Can E K (fun i => Cross.domain K (W.n i) (h (W.p i)))
      (fun i => (x i).src K (W.n i) (h (W.p i)))
      (fun i => (x i).dst K (W.n i) (h (W.p i)) side)

def RestoreSpec : Prop :=
  ∀ {d : ℕ}, 2 ≤ d →
    ∀ {G : Alphabet d} (E : Engine G), G.bands = alphabet → E.Spec →
      ∀ᶠ K in hierarchy, Restore E K

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD

end
end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Restore

open CB NC Macro World Filter

variable {d : ℕ} {G : Alphabet d} {E : Engine G} {K : Knobs}
variable {α β γ : Type} {W : World α β}

variable {H : Height W}

/-- z agrees with the endpoints at every bit where they agree. -/
def Between (x y z : ℕ) : Prop :=
  ∀ i, x.testBit i = y.testBit i → z.testBit i = x.testBit i

section
variable {x y z n : ℕ}

lemma Between.flip (h : Between x y z) : Between y x z :=
  fun i e => (h i e.symm).trans e.symm

lemma Between.size (h : Between x y z) (hx : x.size ≤ n) (hy : y.size ≤ n) :
    z.size ≤ n := by
  rw [Nat.size_le]
  refine Nat.lt_pow_two_of_testBit z fun i hi => ?_
  have a := testBit_of_size_le (hx.trans hi)
  exact (h i (a.trans (testBit_of_size_le (hy.trans hi)).symm)).trans a

/-! ### Partial sums on a stack -/

private def missing (x y : ℕ) := y ^^^ (x &&& y)

private lemma missing_or (x y : ℕ) : x ||| missing x y = x ||| y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [missing, Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

private lemma missing_disjoint (x y : ℕ) : missing x y &&& x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [missing, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
  cases x.testBit i <;> cases y.testBit i <;> rfl

private lemma disjoint (hz : z &&& missing x y = z) : x &&& z = 0 := by
  rw [Nat.and_comm, ← hz, Nat.and_assoc, missing_disjoint, Nat.and_zero]

private lemma between (hz : z &&& missing x y = z) : Between x y (x ||| z) := by
  intro i e
  rw [← hz, missing, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, e]
  cases y.testBit i <;> cases z.testBit i <;> rfl

private lemma between_or (x y : ℕ) : Between x y (x ||| y) := by
  rw [← missing_or x y]
  exact between (Nat.and_self _)

private lemma le_of_and (h : x &&& y = x) : x ≤ y :=
  h.symm.le.trans Nat.and_le_right

private lemma mod_and (x i : ℕ) : x % 2 ^ i &&& x = x % 2 ^ i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
  cases decide (j < i) <;> cases x.testBit j <;> rfl

private lemma digit_and {m b : ℕ} (hm : m = 2 ^ b) (x y i : ℕ) :
    digit m (x &&& y) i = digit m x i &&& digit m y i := by
  subst m
  unfold digit
  rw [← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

private lemma eq_small {m : ℕ} (hx : x < m ^ n) (hy : y < m ^ n)
    (h : ∀ i < n, digit m x i = digit m y i) : x = y :=
  (Nat.mod_eq_of_lt hx).symm.trans ((eq_mod_of_digits h).trans (Nat.mod_eq_of_lt hy))

/-- Any submask of the numerator is realized by a submask of the word. -/
private lemma realize (h : z &&& numer n x = z) :
    ∃ y, y &&& x = y ∧ numer n y = z := by
  have digits i (hi : i < n) :
      digit radix z i &&& digit alphabet x (n - 1 - i) = digit radix z i := by
    rw [← digit_numer _ x _ hi, ← digit_and (show radix = 2 ^ k from rfl), h]
  have small i (hi : i < n) : digit radix z i < alphabet :=
    (le_of_and (digits i hi)).trans_lt (digit_lt alphabet_pos ..)
  refine ⟨denumer n z, ?_, ?_⟩
  · have ht := lt_alphabet_pow.mpr (denumer_size n z)
    refine eq_small (lt_of_le_of_lt Nat.and_le_left ht) ht (fun i hi => ?_)
    rw [digit_and (show alphabet = 2 ^ b from rfl),
      digit_denumer _ _ _ hi, Nat.mod_eq_of_lt (small (n - 1 - i) (by omega))]
    simpa only [show n - 1 - (n - 1 - i) = i from by omega] using digits (n - 1 - i) (by omega)
  · refine eq_small (numer_lt ..) ((le_of_and h).trans_lt (numer_lt ..)) (fun i hi => ?_)
    rw [digit_numer _ _ _ hi, digit_denumer _ _ _ (by omega),
      show n - 1 - (n - 1 - i) = i from by omega, Nat.mod_eq_of_lt (small i hi)]

private lemma shift_mod (x s i : ℕ) :
    x * 2 ^ s % 2 ^ i = (x % 2 ^ (i - s)) * 2 ^ s := by
  rcases le_total i s with h | h
  · rw [Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 h).mul_left x),
      Nat.sub_eq_zero_of_le h, pow_zero, Nat.mod_one, zero_mul]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm s d, pow_add, Nat.mul_mod_mul_right, Nat.add_sub_cancel]

/-- Since nonnegative, the chip partial sum just truncates numerator bits,
even with extra shift to the chosen dyadic precision. -/
private lemma part_eq {m : ℕ} (h : m ≤ n) (x j : ℕ) :
    ∃ i : ℕ, Chip.part n (x / 2 ^ m) j = (x % 2 ^ i : ℕ) / 2 ^ m := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  have d : dint (m + s) (x / 2 ^ m) = (x * 2 ^ s : ℕ) := by
    rw [dint, pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.floor_natCast (R := ℝ) (x * 2 ^ s))
  refine ⟨Chip.count false j - s, ?_⟩
  rw [Chip.part, Chip.slice, Chip.neg, Chip.mag, d, Int.natAbs_natCast,
    decide_eq_false (Int.natCast_nonneg _).not_gt, Chip.sign]
  rw [ite_eq_right (by decide), one_mul, shift_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_add, mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero)]

/-- Center of one word. -/
def point (K : Knobs) (n h x : ℕ) : ℝ := K.tablet n * center h x

lemma point_eq (K : Knobs) (n h x : ℕ) :
    point K n h x = numer h x / 2 ^ (K.tabBits n + k * h) := by
  rw [point, Knobs.tablet, center_eq, radix_cast, ← pow_mul, pow_add,
    mul_comm ((2 : ℝ) ^ (K.tabBits n)), ← div_div, div_eq_mul_inv _ ((2 : ℝ) ^ (K.tabBits n)),
    mul_comm ((2 : ℝ) ^ (K.tabBits n))⁻¹]

private lemma bits_le (K : Knobs) {h} (hh : h ≤ n) :
    K.tabBits n + k * h ≤ (1 + k) * n := by
  rw [add_mul, one_mul]
  exact Nat.add_le_add (tabBits_le ..) (Nat.mul_le_mul_left _ hh)

lemma dyad_point (K : Knobs) {h} (hh : h ≤ n) (x) :
    Two.DyadAt ((1 + k) * n) (point K n h x) := by
  rw [point_eq]
  exact (dyadAt_div_nat ..).mono (bits_le K hh)

private lemma point_or {h} (hz : z &&& missing x y = z) :
    point K n h (x ||| z) = point K n h x + point K n h z := by
  rw [point, point, point, center_or _ (disjoint hz), mul_add]

/-- Geometry behind editing: the difference from x to the word x OR y
corresponds to missing bits. Any partial sum of the pulse expansion
just adds some of those bits. -/
private lemma part_point (K : Knobs) {h} (hh : h ≤ n) (x y j : ℕ) :
    ∃ z, Between x y z ∧
      point K n h x +
        Chip.part ((1 + k) * n) (point K n h (x ||| y) - point K n h x) j = point K n h z := by
  obtain ⟨i, e⟩ := part_eq (bits_le K hh) (numer h (missing x y)) j
  obtain ⟨z, hz, f⟩ := realize (mod_and (numer h (missing x y)) i)
  refine ⟨x ||| z, between hz, ?_⟩
  rw [← missing_or x y, point_or (Nat.and_self _), add_sub_cancel_left, point_or hz,
    point_eq _ _ _ (missing x y), point_eq _ _ _ z, e, f]

end

/-! ### The edit criterion -/

/-- Private data stored on all the axes, through height H. -/
structure Stored (K : Knobs) (H : Height W) (x : β → Stacks d) : Prop where
  runs : Runs (slow K) W.D x
  fits : ∀ᶠ i in W.D.l, ∀ a, (x i a).size ≤ b * H.height i

def Height.points (H : Height W) (K : Knobs) (x : β → Stacks d) : β → Pairs d ℝ :=
  fun i a => point K (W.n i) (H.height i) (x i a)

/-- A maneuver between exact centered storage states. -/
abbrev Edits (E : Engine G) (K : Knobs) (H : Height W) (x y : β → Stacks d) : Prop :=
  W.Can E K (H.dom K) (fun i => base (H.points K x i)) (fun i => base (H.points K y i))

lemma Height.runs_points (H : Height W) {x : β → Stacks d} (hx : Runs (slow K) W.D x) :
    RunsR (slow K) W.D (H.points K x) :=
  runsR_anchors K W.large.runs W.large.poly
    (.pi fun _ => (H.runs.lift W.ext).up)
    (fun _ => W.large.poly.mono H.leD) hx

private def editPage (K : Knobs) (H : Height W) (x y : β → Stacks d) : Page K H d where
  lens i _ := H.val i
  runs := .pi fun _ => H.runs
  le := .of_forall fun _ _ => le_rfl
  accepts i a := Between (x i a) (y i a)

section
variable {x y : β → Stacks d}

private lemma at_point {i a z}
    (hx : (x i a).size ≤ b * H.height i) (hy : (y i a).size ≤ b * H.height i)
    (hz : Between (x i a) (y i a) z) :
    (editPage K H x y).At i a (point K (W.n i) (H.height i) z) := by
  refine ⟨z, hz, hz.size hx hy, ?_⟩
  change |point .. - point K (W.n i) (H.height i) z| ≤ _
  rw [sub_self, abs_zero]
  exact mul_nonneg (by norm_num) (room_pos ..).le

lemma idle (T : Tools E K) (hx : Stored K H x) : Edits E K H x x :=
  stay T (P := editPage K H x x) (H.runs_points hx.runs)
    (hx.fits.mono fun _ h a => at_point (h a) (h a) (fun _ _ => rfl))

private lemma add_missing (T : Tools E K)
    (hx : Stored K H x) (hy : Stored K H y)
    (full : (editPage K H x y).Full) :
    Edits E K H x (fun i a => x i a ||| y i a) := by
  have target : Runs (slow K) W.D (fun i a => x i a ||| y i a) := by nc [hx.runs, hy.runs]
  refine travel_full T (B := 1 + k) (H.runs_points hx.runs) (H.runs_points target) full ?_
  filter_upwards [hx.fits, hy.fits, H.leD] with i sx sy hh
  intro a
  refine ⟨dyad_point K hh _, dyad_point K hh _,
    at_point (sx a) (sy a) (fun _ _ => rfl),
    at_point (sx a) (sy a) (between_or _ _), fun j => ?_⟩
  obtain ⟨z, hz, e⟩ := part_point K hh (x i a) (y i a) j
  unfold Height.points
  rw [e]
  exact at_point (sx a) (sy a) hz

/-- Sufficient condition for editing stored words. -/
lemma edit (T : Tools E K) (hx : Stored K H x) (hy : Stored K H y)
    (recover : ∀ {γ : Type} {C : Ctx γ} {i}, W.View C i →
      ∀ {s : γ → Stacks d}, Runs .nc C s →
        (∀ᶠ j in C.l, ∀ a, Between (x (i j) a) (y (i j) a) (s j a)) →
        Ext W.D C i) :
    Edits E K H x y := by
  have e : (fun i a => y i a ||| x i a) = (fun i a => x i a ||| y i a) :=
    funext fun _ => funext fun _ => Nat.or_comm ..
  have go := add_missing T hx hy (fun ⟨v, _, rs, h⟩ => recover v rs h)
  have back := add_missing T hy hx fun ⟨v, _, rs, h⟩ =>
    recover v rs (h.mono fun _ g a => Between.flip (g a))
  rw [e] at back
  exact go.trans back.rev

end

/-! ### Rounds with temporary storage -/

section Words

variable {x y z : ℕ}

lemma Between.eq (h : Between x y z) (e : x = y) : z = x := by
  subst y
  exact Nat.eq_of_testBit_eq fun i => h i rfl

lemma Between.cut (h : Between x y z) (t) :
    Between (cut t x) (cut t y) (cut t z) := by
  intro i
  simp only [CD.cut, alphabet_pow, Nat.testBit_mod_two_pow]
  cases decide (i < b * t)
  · exact fun _ => rfl
  · exact h i

lemma Between.drop (h : Between x y z) (t) :
    Between (drop t x) (drop t y) (drop t z) := by
  intro i
  simp only [CD.drop, alphabet_pow, Nat.testBit_div_two_pow]
  exact h _

/-- Through depth t use x, then continue from y. -/
def mix (t x y : ℕ) : ℕ := join t (cut t x) (drop t y)

lemma cut_mix (t x y) : cut t (mix t x y) = cut t x :=
  cut_join (cut_size ..) _

lemma drop_mix (t x y) : drop t (mix t x y) = drop t y :=
  drop_join (cut_size ..) _

lemma mix_same (t x) : mix t x x = x := join_cut_drop ..

lemma mix_zero (x y) : mix 0 x y = y := by
  rw [mix, cut, drop_zero, join, pow_zero, Nat.mod_one, mul_one, zero_add]

lemma mix_unmix (t x y) : mix t (mix t x y) (mix t y x) = x := by
  rw [mix, cut_mix, drop_mix, join_cut_drop]

lemma mix_end {n} (hx : x.size ≤ b * n) (hy : y.size ≤ b * n) :
    mix n x y = x := by
  rw [mix, cut_eq hx, drop, Nat.div_eq_of_lt (lt_alphabet_pow.mpr hy), join, zero_mul, add_zero]

lemma mix_size {n} (t) (hx : x.size ≤ b * n) (hy : y.size ≤ b * n) :
    (mix t x y).size ≤ b * n := by
  rcases le_total t n with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← drop_size_iff, drop_mix, drop_size_iff]
    exact hy
  · have e := Nat.mul_le_mul_left b h
    rw [mix_end (hx.trans e) (hy.trans e)]
    exact hx

lemma runs_mix {C : Ctx α} {m : Mode} {t x y : α → ℕ} (ht : Runs m C t) (pt : C.Poly t)
    (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun i => mix (t i) (x i) (y i)) :=
  runs_join ht pt (runs_cut ht hx) (runs_drop ht hy)

/-- Only marked axes will change. On those axes storage is
available past depth s. -/
def Space (mark : Bool) (s x y : ℕ) : Prop :=
  bif mark then x.size ≤ b * s ∧ y.size ≤ b * s else x = y

/-- Replace just one block. -/
private structure Block (mark : Bool) (s t h x y : ℕ) : Prop where
  space : Space mark s x y
  cut : cut t x = cut t y
  drop : drop h (drop t x) = drop h (drop t y)

variable {mark : Bool} {s t h : ℕ}

private lemma Space.next (hspace : Space mark s x y) (t h) :
    Block mark s t h (mix t y x) (mix (t + h) y x) where
  space := by
    cases mark
    · change x = y at hspace
      subst y
      change mix .. = _
      rw [mix_same, mix_same]
    · obtain ⟨hx, hy⟩ := hspace
      exact ⟨mix_size _ hy hx, mix_size _ hy hx⟩
  cut := by
    have twice z : cut t (cut (t + h) z) = cut t z :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_add_right _ _))
    rw [cut_mix, ← twice (mix ..), cut_mix, twice]
  drop := by
    have twice z : drop h (drop t z) = drop (t + h) z := by
      rw [drop, drop, drop, pow_add, Nat.div_div_eq_div_mul]
    rw [drop_mix, twice, twice, drop_mix]

private def save (mark : Bool) (s t h x y : ℕ) :=
  if mark then join s x (cut h (drop t y)) else x

private def trim (mark : Bool) (s z : ℕ) :=
  if mark then cut s z else z

private lemma save_size (t y) {d : ℕ} (hx : x.size ≤ b * d) (hd : s + h ≤ d)
    (hs : mark = true → x.size ≤ b * s) :
    (save mark s t h x y).size ≤ b * d := by
  unfold save
  split
  · rename_i p
    exact (join_size (hs p) (cut_size ..)).trans (Nat.mul_le_mul_left _ hd)
  · exact hx

private lemma trim_eq (hs : mark = true → x.size ≤ b * s)
    (hz : Between x (save mark s t h x y) z) : trim mark s z = x := by
  cases mark
  · exact hz.eq rfl
  · have g := hz.cut s
    rw [cut_eq (hs rfl), save, ite_eq_left rfl, cut_join (hs rfl)] at g
    exact g.eq rfl

/-- Restore from the copy in temporary space. -/
private def restore (mark : Bool) (s t h z : ℕ) :=
  if mark then
    join t (cut t (cut s z))
      (join h (drop s z) (drop h (drop t (cut s z))))
  else z

private lemma restore_eq (p : Block mark s t h x y)
    (hz : Between (save mark s t h x y) (save mark s t h y y) z) :
    restore mark s t h z = y := by
  cases mark
  · exact hz.flip.eq (Eq.symm p.space)
  · obtain ⟨hx, hy⟩ := p.space
    simp only [save, ite_true] at hz
    have g := hz.cut s
    rw [cut_join hx, cut_join hy] at g
    have g' := hz.drop s
    rw [drop_join hx, drop_join hy] at g'
    rw [restore, ite_eq_left rfl,
      (g.flip.cut t).eq p.cut.symm, g'.eq rfl,
      ((g.flip.drop t).drop h).eq p.drop.symm, join_cut_drop, join_cut_drop]

end Words

/-- Access to x (and public data) gives access to all private data. -/
def Recovers (W : World α β) (x : β → Stacks d) : Prop :=
  ∀ {γ : Type} {C : Ctx γ} {f}, W.View C f → Runs .nc C (fun i => x (f i)) → Ext W.D C f

variable (T : Tools E K) (L : Height W)

lemma Height.runs_view {C : Ctx γ} {f} (v : W.View C f) :
    Runs .nc C (fun i => L.height (f i)) :=
  L.runs.lift v.ext

lemma Height.poly_view {C : Ctx γ} {f} (v : W.View C f) :
    C.Poly (fun i => L.height (f i)) :=
  v.large.poly.mono (v.tendsto.eventually L.leD)

/-- After replacing j blocks. L is the height of one block. -/
def patch (x y : β → Stacks d) (j : ℕ) : β → Stacks d :=
  fun i a => mix (j * L.height i) (y i a) (x i a)

variable {x y : β → Stacks d}

lemma stored_patch (hx : Stored K H x) (hy : Stored K H y) (j) :
    Stored K H (patch L x y j) where
  runs := .pi fun a => runs_mix
    ((Runs.const _).mul (L.runs_view W.view).up)
    ((IsPoly.const _).mul (L.poly_view W.view)) (hy.runs.eval a) (hx.runs.eval a)
  fits := (hx.fits.and hy.fits).mono fun _ h a => mix_size _ (h.2 a) (h.1 a)

variable (s : ℕ) (mark : Axis d → Bool)

private def temp (j : ℕ) (x y : β → Stacks d) : β → Stacks d :=
  fun i a => save (mark a) (s * L.height i) (j * L.height i) (L.height i) (x i a) (y i a)

include T

/-- Copy y's block to the temporary position, starting at a recoverable x. -/
private lemma write_temp (j : ℕ) (hx : Stored K H x) (hy : Stored K H y) (rx : Recovers W x)
    (fit : ∀ᶠ i in W.D.l, s * L.height i + L.height i ≤ H.height i)
    (small : ∀ᶠ i in W.D.l, ∀ a, mark a = true → (x i a).size ≤ b * (s * L.height i)) :
    Stored K H (temp L s mark j x y) ∧
    Edits E K H x (temp L s mark j x y) := by
  have st : Stored K H (temp L s mark j x y) :=
    ⟨by unfold temp save; nc [hx.runs, hy.runs, L.runs_view W.view, L.poly_view W.view],
     ((hx.fits.and fit).and small).mono fun _ ⟨⟨h, f⟩, sm⟩ a => save_size _ _ (h a) f (sm a)⟩
  refine ⟨st, edit T hx st ?_⟩
  intro γ C f v z hz between
  apply rx v
  have r : Runs .nc C (fun i a => trim (mark a) (s * L.height (f i)) (z i a)) := by
    unfold trim
    nc [L.runs_view v]
  exact r.congr (((v.tendsto.eventually small).and between).mono fun _ h =>
    funext fun a => trim_eq (h.1 a) (h.2 a))

private lemma step (j : ℕ) (hx : Stored K H x) (hy : Stored K H y)
    (rx : Recovers W x) (ry : Recovers W y)
    (fit : ∀ᶠ i in W.D.l, s * L.height i + L.height i ≤ H.height i)
    (blocks : ∀ᶠ i in W.D.l, ∀ a,
      Block (mark a) (s * L.height i) (j * L.height i) (L.height i) (x i a) (y i a)) :
    Edits E K H x y := by
  have small : ∀ᶠ i in W.D.l, ∀ a, mark a = true →
      (x i a).size ≤ b * (s * L.height i) ∧ (y i a).size ≤ b * (s * L.height i) :=
    blocks.mono fun _ h a e => by
      have g := (h a).space
      rw [e] at g
      exact g
  obtain ⟨sx, tx⟩ := write_temp T L s mark j hx hy rx fit
    (small.mono fun _ h a e => (h a e).1)
  obtain ⟨sy, ty⟩ := write_temp T L s mark j hy hy ry fit
    (small.mono fun _ h a e => (h a e).2)
  refine tx.trans ((edit T sx sy ?_).trans ty.rev)
  intro γ C f v z hz between
  apply ry v
  have r : Runs .nc C (fun i a =>
      restore (mark a) (s * L.height (f i)) (j * L.height (f i)) (L.height (f i)) (z i a)) := by
    unfold restore
    nc [L.runs_view v, L.poly_view v]
  exact r.congr (((v.tendsto.eventually blocks).and between).mono fun _ h =>
    funext fun a => restore_eq (h.1 a) (h.2 a))

/-- The exchange, applicable also to swapping whole words.
A block at a time, with all changing axes working together, convert x
to the data with first N blocks replaced by those of y.
Assume recoverability after each number of rounds. During a round
this justifies editing by way of three phases:

1. copy the wanted block into a known temporary location (after s
   blocks), using recoverability of the start data,
2. replace the old block, using recoverability of the end data
   (available since the copy is in place),
3. erase the copy (again using the end data). -/
lemma rounds (hx : Stored K H x) (hy : Stored K H y)
    (fit : ∀ᶠ i in W.D.l, s * L.height i + L.height i ≤ H.height i)
    (space : ∀ᶠ i in W.D.l, ∀ a, Space (mark a) (s * L.height i) (x i a) (y i a))
    (N : ℕ) (recover : ∀ j ≤ N, Recovers W (patch L x y j)) :
    Edits E K H x (patch L x y N) := by
  induction N with
  | zero =>
    unfold patch
    simpa only [zero_mul, mix_zero] using idle T hx
  | succ j ih =>
    refine (ih (fun i hi => recover i (Nat.le_succ_of_le hi))).trans
      (step T L s mark j (stored_patch L hx hy j) (stored_patch L hx hy (j + 1))
        (recover _ j.le_succ) (recover _ le_rfl) fit ?_)
    refine space.mono fun _ h a => ?_
    rw [patch, patch, Nat.succ_mul]
    exact (h a).next _ _

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Restore

/-! ### Application to the crossed encoding -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD

open CB NC Filter World Restore

namespace Restore

variable {d : ℕ} {G : Alphabet d} {E : Engine G} {K : Knobs}
variable {α β γ : Type} {W : World α β}

structure Data (K : Knobs) (W : World α β) (d : ℕ) where
  r : Fin d
  h : α → ℕ
  B : ℕ
  x : β → Cross d
  family : Cross.Family K W r h B x

namespace Data

variable (D : Data K W d) (T : Tools E K)

def H : Height W :=
  ⟨_, (Runs.const 87).mul D.family.blocks, D.family.size.mono fun _ h => h.2⟩

def L : Height W :=
  ⟨_, D.family.blocks, D.family.size.mono fun _ h =>
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 87)).trans h.2⟩

lemma fit : ∀ᶠ i in W.D.l, 80 * D.L.height i + D.L.height i ≤ D.H.height i :=
  .of_forall fun _ => by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by decide)

def stage (i : β) := (D.x i).stage

def near (i : β) := (D.x i).near (D.L.height i)

def goal (side : Bool) (i : β) := (D.x i).goal (D.L.height i) side

/-- Target for patching-in the far stripe. -/
def target (i : β) : Stacks d := Sum.elim (D.x i).pos (D.x i).far

lemma heights_le (r : Fin d) (h) (a) : Cross.heights r h a ≤ 87 * h := by
  cases a with
  | inl j =>
    simp only [Cross.heights, Sum.elim_inl]
    split
    · exact le_rfl
    · exact Nat.mul_le_mul_right _ (by decide)
  | inr => exact Nat.mul_le_mul_right _ (by decide)

lemma runs_stripes {u v : β → Fin d → ℕ} {m}
    (hu : Runs m W.D u) (hv : Runs m W.D v) :
    Runs m W.D (fun i => Sum.elim (u i) (v i)) :=
  .pi fun
    | .inl j => hu.eval j
    | .inr j => hv.eval j

lemma stored_stage : Stored K D.H D.stage where
  runs := runs_stripes D.family.pos D.family.pay
  fits := D.family.good.mono fun _ h a =>
    (h.fits a).trans (Nat.mul_le_mul_left _ (heights_le ..))

lemma enlarge {i j n x : ℕ} (h : x ≤ b * (i * n)) (le : i ≤ j) :
    x ≤ b * (j * n) :=
  h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le))

lemma stored_target : Stored K D.H D.target where
  runs := runs_stripes D.family.pos D.family.far
  fits := (D.stored_stage.fits.and D.family.good).mono fun _ h =>
    fun
    | .inl j => h.1 (.inl j)
    | .inr j => enlarge (h.2.far j) (by decide)

lemma goal_fits (side) :
    ∀ᶠ i in W.D.l, ∀ a, (D.goal side i a).size ≤ b * (79 * D.L.height i) := by
  refine D.family.good.mono fun _ h a => ?_
  cases side <;> cases a
  · exact h.far _
  · exact cut_size ..
  · exact cut_size ..
  · exact h.far _

lemma stored_goal (side) : Stored K D.H (D.goal side) where
  fits := (D.goal_fits side).mono fun _ h a => enlarge (h a) (by decide)
  runs := by
    have hn : Runs (slow K) W.D D.near :=
      .pi fun j => runs_cut ((Runs.const 79).mul (D.L.runs_view W.view).up) (D.family.pos.eval j)
    cases side
    · exact runs_stripes D.family.far hn
    · exact runs_stripes hn D.family.far

/-! ### Centered storage phase -/

def exchange := patch D.L D.stage D.target

/-- Recoverability after exchanging j blocks: the unchanged positions
and the momentum data on each side of the cut give exactly the inputs to
the split recovery hypothesis. -/
lemma recover_exchange (j : ℕ) (hj : j ≤ 79) : Recovers W (D.exchange j) := by
  intro γ C f v data
  have ht := (Runs.const j).mul (D.L.runs_view v)
  refine D.family.split v j hj (.pi fun a => ?_) (.pi fun a => ?_) (.pi fun a => ?_)
  · exact (data.eval (.inl a)).congr (.of_forall fun _ => mix_same ..)
  · exact (runs_cut ht (data.eval (.inr a))).congr (.of_forall fun _ => cut_mix ..)
  · exact (runs_drop ht (data.eval (.inr a))).congr (.of_forall fun _ => drop_mix ..)

lemma recover_stage : Recovers W D.stage := by
  have e : D.exchange 0 = D.stage := by
    funext i a
    rw [exchange, patch, zero_mul, mix_zero]
  rw [← e]
  exact fun {_ _ _} v => D.recover_exchange 0 (Nat.zero_le _) v

lemma exchange_cut :
    ∀ᶠ i in W.D.l, ∀ a, cut (79 * D.L.height i) (D.exchange 79 i a) = D.goal true i a := by
  refine D.family.good.mono fun i h a => ?_
  rw [exchange, patch, cut_mix]
  cases a
  · rfl
  · exact cut_eq (h.far _)

include T in
lemma rollout : Edits E K D.H D.stage (D.goal true) := by
  -- First exchange the momentum data (mark p-axes; there's
  -- temporary room there after 80 blocks).
  have ex : Edits E K D.H D.stage (D.exchange 79) :=
    rounds T D.L 80 Sum.isRight D.stored_stage D.stored_target D.fit
      (D.family.good.mono fun _ h => fun
        | .inl _ => rfl
        | .inr j => ⟨h.fits (.inr j), enlarge (h.far j) (by decide)⟩)
      79 D.recover_exchange
  -- Now clear all later blocks. With both basic stripes intact
  -- through 79 blocks, still enough for recovery.
  refine ex.trans (edit T (stored_patch D.L D.stored_stage D.stored_target 79)
    (D.stored_goal true) ?_)
  intro γ C f v z hz between
  have r : Runs .nc C (fun i => D.goal true (f i)) := by
    refine Runs.pi fun a =>
      (runs_cut ((Runs.const 79).mul (D.L.runs_view v)) (hz.eval a)).congr ?_
    filter_upwards [between, v.tendsto.eventually D.exchange_cut,
      v.tendsto.eventually (D.goal_fits true)] with i h h₁ h₂
    exact (((h a).cut _).eq ((h₁ a).trans (cut_eq (h₂ a)).symm)).trans (h₁ a)
  exact D.family.both v (.pi fun a => r.eval (.inl a)) (.pi fun a => r.eval (.inr a))

lemma recover_swap (j) : Recovers W (patch D.L (D.goal true) (D.goal false) j) := by
  intro γ C f v data
  have ht := (Runs.const j).mul (D.L.runs_view v)
  have pt := (IsPoly.const j).mul (D.L.poly_view v)
  -- On each pair, taking p then q gives near, q then p gives far.
  refine D.family.both v (.pi fun a => ?_) (.pi fun a => ?_)
  · exact (runs_mix ht pt (data.eval (.inr a)) (data.eval (.inl a))).congr
      (.of_forall fun _ => mix_unmix ..)
  · exact (runs_mix ht pt (data.eval (.inl a)) (data.eval (.inr a))).congr
      (.of_forall fun _ => mix_unmix ..)

include T in
lemma swap : Edits E K D.H (D.goal true) (D.goal false) := by
  have fits := (D.goal_fits true).and (D.goal_fits false)
  refine (rounds T D.L 80 (fun _ => true) (D.stored_goal true) (D.stored_goal false)
    D.fit (fits.mono fun _ h a =>
      ⟨enlarge (h.1 a) (by decide), enlarge (h.2 a) (by decide)⟩)
    79 (fun j _ {_ _ _} v => D.recover_swap j v)).dst ?_
  refine fits.mono fun i h => congrArg base (funext fun a => ?_)
  rw [Height.points, Height.points, patch, mix_end (h.2 a) (h.1 a)]

/-! ### Obtaining readable words -/

/-- The page available during fine correction: position and payload stacks. -/
def complete : Page K D.H d where
  lens j := Cross.heights D.r (D.h j)
  runs := by
    apply Runs.pi
    intro a
    have b := D.family.blocks
    cases a with
    | inl j =>
      simp only [Cross.heights, Sum.elim_inl]
      by_cases h : j = D.r
      · simpa only [ite_eq_left h] using (Runs.const 87).mul b
      · simpa only [ite_eq_right h] using (Runs.const 79).mul b
    | inr => exact (Runs.const 80).mul b
  le := .of_forall fun _ _ => heights_le ..
  accepts i a w := w = D.stage i a

lemma full : D.complete.Full := by
  intro γ C f r
  obtain ⟨_, hs, h⟩ := r.words
  exact D.recover_stage r.view (hs.congr (h.mono fun _ g => funext g))

/-- The page available during coarse correction: the record axis. -/
def partialPage : Page K D.H d where
  lens j a := if a = .inl D.r then D.H.val j else 0
  runs := by
    apply Runs.pi
    intro a
    by_cases h : a = .inl D.r
    · simpa only [ite_eq_left h] using D.H.runs
    · simp only [ite_eq_right h]
      exact .const _
  le := .of_forall fun _ _ => by
    split
    · exact le_rfl
    · exact Nat.zero_le _
  accepts i a w := a = .inl D.r → w = (D.x i).pos D.r

lemma info {C : Ctx γ} {f} (r : D.partialPage.Read C f) :
    Runs (slow K) C (fun i => (D.x (f i)).flag) ∧
    RunsR (slow K) C (fun i => (D.x (f i)).coarse) := by
  obtain ⟨_, hs, h⟩ := r.words
  exact D.family.read r.view
    ((hs.eval (.inl D.r)).congr (h.mono fun _ g => g _ rfl))

/-- Three points along recovery:
the start `launch`, after coarse correction `mid`, and after fine correction
`centerPts` (storage of the words on page `complete`). -/
def centerPts : β → Pairs d ℝ := D.H.points K D.stage
def mid (i : β) := D.centerPts i + (D.x i).fine
def launch (i : β) := D.mid i + (D.x i).coarse

lemma knows (a) : D.partialPage.Knows (fun i => D.mid i a - D.launch i a) := by
  intro γ C f r
  refine ((D.info r).2.apply a).neg.congr (.of_forall fun _ => ?_)
  simp only [launch, Pi.add_apply, sub_add_cancel_left]

/-! #### Geometry

Between `launch` and `mid` (at cuts for reading) we stay near the encoding on the
partial page; between `mid` and `centerPts` likewise for the complete page.
-/

abbrev Good (i : β) : Prop := (D.x i).Good K (W.n i) (D.L.height i) D.r D.B

lemma full_entry {i} (g : D.Good i) (a) :
    D.complete.Entry i a (D.mid i a) (D.stage i a) ∧
    D.complete.Entry i a (D.centerPts i a) (D.stage i a) := by
  let l := D.complete.depth i a
  have fits : (D.stage i a).size ≤ b * l := g.fits a
  have eqpt : K.tablet (W.n i) * center l (D.stage i a) = D.centerPts i a :=
    congrArg _ (center_of_size fits
      (show l ≤ D.H.height i from heights_le ..)).symm
  have rp := room_pos K (W.n i) l
  refine ⟨⟨rfl, fits, ?_⟩, ⟨rfl, fits, ?_⟩⟩
  · rw [eqpt, mid, Pi.add_apply, add_sub_cancel_left]
    exact (g.fine a).trans (show room K (W.n i) l / 4 ≤ 3 / 4 * room K (W.n i) l from by est [rp])
  · rw [eqpt, sub_self, abs_zero]
    exact mul_nonneg (by est) rp.le

lemma room_bounds {i} (g : D.Good i) (a) :
    |D.launch i a| ≤ 3 / 4 * room K (W.n i) 0 ∧
    |D.mid i a| ≤ 3 / 4 * room K (W.n i) 0 := by
  have center_le : |D.centerPts i a| ≤ K.tablet (W.n i) / 64 :=
    anchors_le K (W.n i) (fun _ => D.H.height i) (D.stage i) a
  rw [room, pow_zero, mul_one, launch, mid, Pi.add_apply, Pi.add_apply]
  constructor <;> est [center_le, g.coarse a, g.fine a, room_le K (W.n i)
    (Cross.heights D.r (D.L.height i) a)]

lemma partial_entry {i} (g : D.Good i) (a) :
    ∃ w, D.partialPage.Entry i a (D.launch i a) w ∧
      D.partialPage.Entry i a (D.mid i a) w := by
  by_cases ha : a = .inl D.r
  · subst a
    rw [launch, Pi.add_apply, g.record.1, add_zero]
    have depth : D.partialPage.depth i (.inl D.r) = D.complete.depth i (.inl D.r) := by
      simp only [Page.depth, partialPage, complete, Cross.heights, Sum.elim_inl, ↓reduceIte]; rfl
    have e := (D.full_entry g (.inl D.r)).1
    have p : D.partialPage.Entry i (.inl D.r) (D.mid i (.inl D.r)) (D.stage i (.inl D.r)) :=
      ⟨fun _ => rfl, depth.symm ▸ e.size, depth.symm ▸ e.near⟩
    exact ⟨_, p, p⟩
  · have enter t (h : |t| ≤ 3 / 4 * room K (W.n i) 0) : D.partialPage.Entry i a t 0 := by
      refine ⟨fun e => (ha e).elim, Nat.zero_le _, ?_⟩
      rwa [show D.partialPage.depth i a = 0 from ite_eq_right ha, center_empty, mul_zero, sub_zero]
    exact ⟨0, enter _ (D.room_bounds g a).1, enter _ (D.room_bounds g a).2⟩

lemma routes :
    ∀ᶠ i in W.D.l, ∀ a,
      D.partialPage.Route (max (1 + k) D.B) i a (D.launch i a) (D.mid i a) ∧
      D.complete.Route (max (1 + k) D.B) i a (D.mid i a) (D.centerPts i a) := by
  filter_upwards [D.family.good, D.H.leD] with i g hi
  intro a
  let t := max (1 + k) D.B * W.n i
  have pt : Two.DyadAt t (D.centerPts i a) :=
    (dyad_point K hi (D.stage i a)).mono (Nat.mul_le_mul_right _ (le_max_left ..))
  have le : D.B * W.n i ≤ t := Nat.mul_le_mul_right _ (le_max_right ..)
  have m : Two.DyadAt t (D.mid i a) := pt.add ((g.dyad a).2.mono le)
  have l : Two.DyadAt t (D.launch i a) := m.add ((g.dyad a).1.mono le)
  obtain ⟨_, e₁, e₂⟩ := D.partial_entry g a
  have e := D.full_entry g a
  exact ⟨.constant l m e₁ e₂, .constant m pt e.1 e.2⟩

/-! #### Restoration -/

include T

lemma exact_storage :
    W.Can E K (D.H.dom K)
      (fun i => (D.x i).src K (W.n i) (D.L.height i))
      (fun i => base (D.centerPts i)) := by
  have pt : RunsR (slow K) W.D D.centerPts := D.H.runs_points D.stored_stage.runs
  have m : RunsR (slow K) W.D D.mid := pt.add D.family.fine
  have l : RunsR (slow K) W.D D.launch := m.add D.family.coarse
  have clear := (query_base T (P := D.partialPage) (bit := fun i => (D.x i).flag) l
    (D.routes.mono fun _ h a => (h a).1.start)
    (fun {_ _ _} r => (D.info r).1)).rev
  have coarse := travel T l m D.knows (D.routes.mono fun _ h a => (h a).1) D.full
    (D.routes.mono fun _ h a => (h a).2.start)
  have fine := travel_full T m pt D.full (D.routes.mono fun _ h a => (h a).2)
  exact (clear.trans coarse).trans fine

lemma maneuver (side : Bool) :
    W.Can E K (D.H.dom K)
      (fun i => (D.x i).src K (W.n i) (D.L.height i))
      (fun i => (D.x i).dst K (W.n i) (D.L.height i) side) := by
  have go := (D.exact_storage T).trans (D.rollout T)
  cases side
  · exact go.trans (D.swap T)
  · exact go

end Data

end Restore

public lemma restoreSpec (mint : CC.Minting) (static : StaticSpec) : RestoreSpec := by
  intro d hd G E bands spec
  filter_upwards [eventually_budget, eventually_ready spec,
    static hd bands E spec] with K b h s
  have T : Tools E K := ⟨b, h, s.1, mint d hd⟩
  intro α β W r block B x family side
  exact Data.maneuver (W := W) ⟨r, block, B, x, family⟩ T side

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD

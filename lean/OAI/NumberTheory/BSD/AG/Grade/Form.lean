module

public import OAI.NumberTheory.BSD.AG.Grade.Pattern
public import OAI.NumberTheory.BSD.AG.Widths.Add
public import OAI.NumberTheory.BSD.AG.Widths.PullOK
import OAI.NumberTheory.BSD.AG.Grade.PatternBasic

/-!
# The matrix pattern on a quadratic family

Internal tools for `GradeAPI`.

Suppose Q on rows, used in our pattern, is quadratic when restricted
to valid rows at each color. The pattern then respects addition of raw
widths. This follows by simplifying the pixel recipe. Off the diagonal,
a real coefficient `a` (rational on a divided first axis, integral
otherwise) contributes just `B(a eᵢ, eⱼ)`, with `B` the polarization;
likewise for imaginary. On the diagonal and on a divided axis, it
contributes `B((a/2)eᵢ, eᵢ)` even for the integral part.

Then we prove the abstract identity: the pattern at the outer product
of a valid row agrees with Q at that row, assuming Q is quadratic as
in `Form`. Q should depend only on components in the stage's scope.

For rows that use Gaussian coefficients we require Q invariant by
Gaussian rotation of auxiliary rows. There is a parity subtlety:
`B(e,i e)` is killed by 2, but may not be zero on ordinary axes.
So we get either:

* the rank-one identity if coefficients on ordinary axes are pure;
* the rank-one identity after doubling, in general.
-/

noncomputable section

/-!
## Axis coefficients and bilinear transfer

For a single axis, the allowed real
coefficients in a row form a subring of the reals: integers for an
ordinary axis, rationals for a divided one.

We set this up so we can use `move`: a scalar allowed on a second
axis can be moved, inside a bilinear form, onto the first axis if it
is at least as divisible. Crucially, this works even if the target
group has torsion. To move a denominator, further divide the first
argument; then one only needs to move an integer, the other way.
-/

namespace OAI.NumberTheory.BSD.AG.Grade

open Finsupp (single)

/-- Allowed real coefficient ring of an axis. -/
def S (t : Bool) (i : Axis) : Subring ℝ :=
  (if i.isDiv t then QI.toSubring else ZI).comap Complex.ofRealHom

variable {t : Bool} {i j : Axis}

lemma mem_S {a : ℝ} :
    a ∈ S t i ↔ (a : ℂ) ∈ QI ∧ (i.isDiv t = false → (a : ℂ) ∈ ZI) := by
  unfold S
  cases i.isDiv t
  · exact ⟨fun h => ⟨zi_le_qi h, fun _ => h⟩, fun h => h.2 rfl⟩
  · exact ⟨fun h => ⟨h, fun e => Bool.noConfusion e⟩, And.left⟩

lemma re_im_mem_S {z : ℂ} (hr : z ∈ QI) (hi : i.isDiv t = false → z ∈ ZI) :
    z.re ∈ S t i ∧ z.im ∈ S t i :=
  ⟨mem_S.mpr ⟨⟨hr.1, 0, by simp⟩, fun h => ⟨(hi h).1, 0, by simp⟩⟩,
    mem_S.mpr ⟨⟨hr.2, 0, by simp⟩, fun h => ⟨(hi h).2, 0, by simp⟩⟩⟩

def rat (hi : i.isDiv t = true) (q : ℚ) : S t i :=
  ⟨q, mem_S.mpr ⟨by simp, fun e => Bool.noConfusion (hi.symm.trans e)⟩⟩

lemma coe_rat (hi : i.isDiv t = true) (q : ℚ) :
    (rat hi q : ℝ) = q := rfl

lemma exists_rat (a : S t i) : ∃ q : ℚ, (a : ℝ) = q :=
  (mem_S.mp a.property).1.1

lemma exists_int (hi : i.isDiv t = false) (a : S t i) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := ((mem_S.mp a.property).2 hi).1
  exact ⟨n, Subtype.ext (by simpa using hn)⟩

lemma Active.ord (h : Active i j) (hi : i.isDiv t = false) : j.isDiv t = false := by
  cases hj : j.isDiv t
  · rfl
  · exact Bool.noConfusion ((h.div hj).symm.trans hi)

lemma Active.width {W : Width} (h : Active i j) (hw : RawWidth t W) :
    (W i j).re ∈ S t i ∧ (W i j).im ∈ S t i :=
  re_im_mem_S (hw.rat i j) fun hi => hw.int hi (h.ord hi)

lemma Active.le_S (h : Active i j) : S t j ≤ S t i := by
  intro a ha
  obtain ⟨hr,hi⟩ := mem_S.mp ha
  exact mem_S.mpr ⟨hr, fun e => hi (h.ord e)⟩

def incl (h : Active i j) : S t j →+* S t i := Subring.inclusion h.le_S

lemma coe_incl (h : Active i j) (b : S t j) :
    (incl h b : ℝ) = (b : ℝ) := rfl

lemma incl_self (h : Active i i) (a : S t i) : incl h a = a := rfl

private lemma split_move (h : Active i j) (a : S t i) (b : S t j) :
    ∃ d n : ℤ, d • b = n ∧ ∃ z, a = d • z := by
  cases hj : j.isDiv t
  · obtain ⟨n, rfl⟩ := exists_int hj b
    exact ⟨1, n, one_smul _ _, a, (one_smul _ _).symm⟩
  · obtain ⟨p, hp⟩ := exists_rat a
    obtain ⟨q, hq⟩ := exists_rat b
    refine ⟨q.den, q.num, Subtype.ext ?_, rat (h.div hj) (p / q.den), Subtype.ext ?_⟩
    · simp [zsmul_eq_mul, hq]
      exact_mod_cast q.den_mul_eq_num
    · have hne : (q.den : ℝ) ≠ 0 := by positivity
      simp [zsmul_eq_mul, hp, coe_rat]
      exact (mul_div_cancel₀ _ hne).symm

lemma move {H : Type*} {G : Type*} [AddCommGroup H] [AddCommGroup G]
    (B : H →+ H →+ G) (h : Active i j) (f : S t i →+ H) (g : S t j →+ H)
    (a : S t i) (b : S t j) :
    B (f a) (g b) = B (f (a * incl h b)) (g 1) := by
  obtain ⟨d, n, hb, z, rfl⟩ := split_move h a b
  have ha : (d • z) * incl h b = n • z := by
    rw [smul_mul_assoc, ← mul_smul_comm, ← map_zsmul, hb, map_intCast]
    exact (mul_comm ..).trans (zsmul_eq_mul ..).symm
  rw [ha, map_zsmul, map_zsmul B, AddMonoidHom.smul_apply,
    ← map_zsmul (B (f z)), ← map_zsmul g, hb, ← zsmul_one,
    map_zsmul, map_zsmul, map_zsmul, map_zsmul, AddMonoidHom.smul_apply]

def half (hi : i.isDiv t = true) : S t i := rat hi (1/2)

lemma half_add (hi : i.isDiv t = true) :
    half hi + half hi = 1 := by
  apply Subtype.ext
  norm_num [half, coe_rat]

lemma halves (hi : i.isDiv t = true) (a : S t i) :
    half hi * a + half hi * a = a := by rw [← add_mul, half_add, one_mul]

lemma floor_add_frac (hi : i.isDiv t = true) (a : S t i) :
    (⌊(a : ℝ)⌋ : S t i) + rat hi (frac (a : ℝ)) = a := by
  obtain ⟨q,hq⟩ := exists_rat a
  apply Subtype.ext
  simp only [Subring.coe_add, Subring.coe_intCast, coe_rat, hq, frac_ratCast]
  push_cast
  ring

/-! ## Atoms in the row group -/

public abbrev Row (t : Bool) (c : Color) : Type := AGRow.addSubgroup t c

variable {c : Color}

public lemma valid (x : Row t c) : AGRow t c x.val := x.property

/-- The component on an axis. -/
def piece (i : Axis) (x : Row t c) : Row t c :=
  ⟨single i (x.val i), show AGRow t c _ from {
    cross := by
      intro k hk
      by_cases e : k = i
      · subst k; rw [Finsupp.single_eq_same]; exact (valid x).cross hk
      · exact Finsupp.single_eq_of_ne e
    real := by
      intro hc k
      by_cases e : k = i
      · subst k; rw [Finsupp.single_eq_same]; exact (valid x).real hc i
      · rw [Finsupp.single_eq_of_ne e]; rfl
    rat k := by
      by_cases e : k = i
      · subst k; rw [Finsupp.single_eq_same]; exact (valid x).rat i
      · rw [Finsupp.single_eq_of_ne e]; exact QI.zero_mem
    int := by
      intro k hk
      by_cases e : k = i
      · subst k; rw [Finsupp.single_eq_same]; exact (valid x).int hk
      · rw [Finsupp.single_eq_of_ne e]; exact ZI.zero_mem
  }⟩

lemma coe_piece (i : Axis) (x : Row t c) :
    (piece i x).val = single i (x.val i) := rfl

lemma sum_piece (J : Scope) (x : Row t c) (hi : i ∈ J) :
    (∑ k ∈ J, piece k x).val i = x.val i := by
  have e := map_sum (AGRow.addSubgroup t c).subtype (fun k => piece k x) J
  change (∑ k ∈ J, piece k x).val = ∑ k ∈ J, (piece k x).val at e
  rw [e, Finsupp.finsetSum_apply]
  simp [coe_piece, Finsupp.single_apply, hi]

lemma piece_zero (hi : i.color ≠ c) (x : Row t c) : piece i x = 0 := by
  apply Subtype.ext
  rw [coe_piece, (valid x).cross hi, Finsupp.single_zero]
  rfl

lemma coeff_mem (i : Axis) (x : Row t c) :
    (x.val i).re ∈ S t i ∧ (x.val i).im ∈ S t i :=
  re_im_mem_S ((valid x).rat _) (fun h => (valid x).int h)

def re (i : Axis) (x : Row t c) : S t i := ⟨_, (coeff_mem i x).1⟩
def im (i : Axis) (x : Row t c) : S t i := ⟨_, (coeff_mem i x).2⟩

lemma coe_re (i : Axis) (x : Row t c) : (re i x : ℝ) = (x.val i).re := rfl
lemma coe_im (i : Axis) (x : Row t c) : (im i x : ℝ) = (x.val i).im := rfl

/-- Place a real coefficient on an axis. -/
def atom (hi : i.color = c) : S t i →+ Row t c where
  toFun a := ⟨single i ((a : ℝ) : ℂ), show AGRow t c _ from {
    cross := by
      intro k hk
      have e : k ≠ i := by rintro rfl; contradiction
      exact Finsupp.single_eq_of_ne e
    real := by
      intro _ k
      by_cases e : k = i
      · subst k; rw [Finsupp.single_eq_same]; rfl
      · rw [Finsupp.single_eq_of_ne e]; rfl
    rat k := by
      by_cases e : k = i
      · subst k; rw [Finsupp.single_eq_same]; exact (mem_S.mp a.property).1
      · rw [Finsupp.single_eq_of_ne e]; exact QI.zero_mem
    int := by
      intro k hk
      by_cases e : k = i
      · subst k; rw [Finsupp.single_eq_same]; exact (mem_S.mp a.property).2 hk
      · rw [Finsupp.single_eq_of_ne e]; exact ZI.zero_mem
  }⟩
  map_zero' := Subtype.ext (Finsupp.single_zero _)
  map_add' a b := by
    apply Subtype.ext
    change single i ((↑(a + b) : ℝ) : ℂ) = single i _ + single i _
    rw [Subring.coe_add, Complex.ofReal_add, Finsupp.single_add]

lemma coe_atom (hi : i.color = c) (a : S t i) :
    (atom hi a).val = single i ((a : ℝ) : ℂ) := rfl

lemma coe_atom_one (hi : i.color = c) :
    (atom hi (1 : S t i)).val = single i 1 := rfl

lemma piece_real (hi : i.color = c) (x : Row t c) (hr : (x.val i).im = 0) :
    piece i x = atom hi (re i x) := by
  apply Subtype.ext
  rw [coe_piece, coe_atom, coe_re]
  have e : ((x.val i).re : ℂ) = x.val i := Complex.ext rfl hr.symm
  rw [e]

/-- Gaussian rotation on auxiliary rows. -/
def rot (hc : c = .M) : Row t c →+ Row t c where
  toFun x := ⟨Complex.I • x.val, show AGRow t c _ from {
    cross := by
      intro i hi
      rw [Finsupp.smul_apply, (valid x).cross hi, smul_zero]
    real := by intro e; rw [hc] at e; contradiction
    rat i := QI.mul_mem I_mem_QI ((valid x).rat i)
    int := fun _ hi => ZI.mul_mem I_mem_ZI ((valid x).int hi)
  }⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _ := Subtype.ext (smul_add _ _ _)

lemma coe_rot (hc : c = .M) (x : Row t c) :
    (rot hc x).val = Complex.I • x.val := rfl

lemma rot_rot (hc : c = .M) (x : Row t c) : rot hc (rot hc x) = -x := by
  apply Subtype.ext
  rw [coe_rot, coe_rot, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  rfl

lemma coe_rot_atom_one (hc : c = .M) (hi : i.color = c) :
    (rot hc (atom hi (1 : S t i))).val = single i Complex.I := by
  rw [coe_rot, coe_atom_one, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma piece_gaussian (hc : c = .M) (hi : i.color = c) (x : Row t c) :
    piece i x = atom hi (re i x) + rot hc (atom hi (im i x)) := by
  apply Subtype.ext
  change _ = (atom hi (re i x)).val + (rot hc (atom hi (im i x))).val
  rw [coe_piece, coe_rot, coe_atom, coe_atom, coe_re, coe_im,
    Finsupp.smul_single, ← Finsupp.single_add, smul_eq_mul, mul_comm Complex.I,
    Complex.re_add_im]

end OAI.NumberTheory.BSD.AG.Grade

/-! ## Quadratic family; additivity -/

namespace OAI.NumberTheory.BSD.AG.Grade

open Finsupp (single)

public structure Form (t : Bool) (G : Type*) [AddCommGroup G] where
  Q : Color → MarkRow → G
  B {c : Color} : Row t c →+ Row t c →+ G
  b_eq {c : Color} (x y : Row t c) : B x y = polar (Q c) x.val y.val
  q_zero' (c : Color) : Q c 0 = 0
  q_zsmul' {c : Color} (n : ℤ) (x : Row t c) :
    Q c (n • x).val = (n^2) • Q c x.val

namespace Form

variable {G : Type*} [AddCommGroup G] {t : Bool} (F : Form t G)
variable {c : Color} {i j : Axis}

/-- Restriction to valid rows. -/
def q (x : Row t c) : G := F.Q c x.val

lemma q_zero : F.q (0 : Row t c) = 0 := F.q_zero' _

lemma q_zsmul (n : ℤ) (x : Row t c) : F.q (n • x) = (n^2) • F.q x :=
  F.q_zsmul' ..

lemma b_def (x y : Row t c) : F.B x y = F.q (x+y) - F.q x - F.q y :=
  F.b_eq x y

lemma q_add (x y : Row t c) : F.q (x+y) = F.q x + F.q y + F.B x y := by
  rw [F.b_def]
  abel

lemma b_symm (x y : Row t c) : F.B x y = F.B y x := by
  rw [F.b_def, F.b_def, add_comm x y]
  abel

lemma b_add (x y z : Row t c) : F.B (x+y) z = F.B x z + F.B y z := by
  rw [map_add, AddMonoidHom.add_apply]

/-- No dividing in the target. -/
lemma b_half (x y : Row t c) (h : y+y=x) : F.B y x = F.q x := by
  subst x
  have e := F.q_zsmul 2 y
  rw [two_zsmul] at e
  norm_num at e
  rw [map_add, F.b_def, e]
  abel

/-- Identify a pixel with an additive formula, given agreement for the
integral and fractional recipes. -/
private lemma pixel_as {w : ℂ} (a : S t i)
    (f : S t i →+ G)
    (ht : tile F.Q i j w = f 1)
    (hf : ∀ (hd : i.isDiv t = true) (q : ℚ),
      tail F.Q i j w q = f (rat hd q)) :
    pixel F.Q t i j w a = f a := by
  cases hd : i.isDiv t
  · obtain ⟨n,rfl⟩ := exists_int hd a
    rw [Subring.coe_intCast, pixel_intCast, ht, ← map_zsmul, zsmul_one]
  · rw [pixel, ht, ← map_zsmul, zsmul_one]
    have ht' :
        (if i.isDiv t = true ∧ frac (a : ℝ) ≠ 0
          then tail F.Q i j w (frac (a : ℝ)) else 0) =
            f (rat hd (frac (a : ℝ))) := by
      by_cases hz : frac (a : ℝ) = 0
      · have e : rat hd 0 = 0 := Subtype.ext (by simp [coe_rat])
        simp [hz, e]
      · rw [ite_eq_left ⟨hd,hz⟩, hf hd]
    rw [ht', ← map_add, floor_add_frac]

private lemma pixel_off (hi : i.color = c) (h : i ≠ j)
    (y : Row t c) (w : ℂ) (hy : y.val = single j w) (a : S t i) :
    pixel F.Q t i j w a = F.B (atom hi a) y := by
  subst c
  refine F.pixel_as a ((F.B.flip y).comp (atom rfl)) ?_ ?_
  · rw [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, F.b_eq,
      coe_atom_one, hy, tile, ite_eq_right h]
  · intro hd q
    rw [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, F.b_eq,
      coe_atom, coe_rat, hy, tail, ite_eq_right h, Complex.ofReal_ratCast]

lemma pixel_real (hi : i.color = c) (hj : j.color = c) (h : i ≠ j)
    (a : S t i) :
    pixel F.Q t i j 1 a = F.B (atom hi a) (atom hj 1) :=
  F.pixel_off hi h _ 1 (coe_atom_one hj) a

lemma pixel_imag (hi : i.color = c) (hj : j.color = c) (h : i ≠ j)
    (hc : c = .M) (a : S t i) :
    pixel F.Q t i j Complex.I a = F.B (atom hi a) (rot hc (atom hj 1)) :=
  F.pixel_off hi h _ Complex.I (coe_rot_atom_one hc hj) a

lemma pixel_diag (hi : i.color = c) (hd : i.isDiv t = true)
    (a : S t i) :
    pixel F.Q t i i 1 a = F.B (atom hi (half hd * a)) (atom hi 1) := by
  subst c
  let f : S t i →+ G := {
    toFun b := F.B (atom rfl (half hd * b)) (atom rfl (1 : S t i))
    map_zero' := by rw [mul_zero, map_zero, map_zero, AddMonoidHom.zero_apply]
    map_add' _ _ := by rw [mul_add, map_add, F.b_add]
  }
  refine F.pixel_as a f ?_ ?_
  · rw [tile, ite_eq_left rfl]
    exact (F.b_half (atom rfl (1 : S t i)) (atom rfl (half hd * 1))
      (by rw [← map_add, halves])).symm
  · intro _ q
    have h : ((half hd * rat hd q : S t i) : ℝ) = ((q/2 : ℚ) : ℝ) := by
      simp [half, coe_rat]
      ring
    change _ = F.B (atom rfl (half hd * rat hd q)) (atom rfl (1 : S t i))
    rw [F.b_eq, coe_atom, h, Complex.ofReal_ratCast, coe_atom_one, tail, ite_eq_left rfl]

lemma pixel_square (hi : i.color = c) (a : S t i) :
    pixel F.Q t i i 1 ↑(a*a) = F.q (atom hi a) := by
  cases hd : i.isDiv t
  · subst c
    obtain ⟨n,rfl⟩ := exists_int hd a
    rw [← pow_two, ← Int.cast_pow, Subring.coe_intCast, pixel_intCast, tile, ite_eq_left rfl]
    have he : atom (i := i) (t := t) rfl n = n • atom rfl 1 := by
      rw [← map_zsmul, zsmul_one]
    rw [he, q_zsmul]
    rfl
  · rw [F.pixel_diag hi hd, ← mul_assoc]
    have hm := move F.B (Active.refl i) (atom hi) (atom hi) (half hd * a) a
    rw [incl_self] at hm
    rw [← hm]
    exact F.b_half _ _ (by rw [← map_add, halves])

lemma pixel_diag_add (a b : S t i) :
    pixel F.Q t i i 1 ↑(a+b) =
      pixel F.Q t i i 1 a + pixel F.Q t i i 1 b := by
  cases hd : i.isDiv t
  · obtain ⟨n,rfl⟩ := exists_int hd b
    rw [Subring.coe_add, Subring.coe_intCast, pixel_add_intCast]
  · rw [F.pixel_diag rfl hd, F.pixel_diag rfl hd, F.pixel_diag rfl hd,
      mul_add, map_add, F.b_add]

private lemma pixel_real_add (hc : j.color = i.color) (a b : S t i) :
    pixel F.Q t i j 1 ↑(a+b) =
      pixel F.Q t i j 1 a + pixel F.Q t i j 1 b := by
  by_cases h : i = j
  · subst j; exact F.pixel_diag_add a b
  rw [F.pixel_real rfl hc h, F.pixel_real rfl hc h, F.pixel_real rfl hc h,
    map_add, F.b_add]

private lemma pixel_imag_add (hc : j.color = i.color) (h : i ≠ j)
    (hi : i.color = .M) (a b : S t i) :
    pixel F.Q t i j Complex.I ↑(a+b) =
      pixel F.Q t i j Complex.I a + pixel F.Q t i j Complex.I b := by
  rw [F.pixel_imag rfl hc h hi, F.pixel_imag rfl hc h hi,
    F.pixel_imag rfl hc h hi, map_add, F.b_add]

private lemma cell_add {W V : Width} (hw : RawWidth t W) (hv : RawWidth t V)
    (i j : Axis) :
    cell F.Q t i j ((W + V) i j) =
      cell F.Q t i j (W i j) + cell F.Q t i j (V i j) := by
  by_cases h : Active i j
  · simp only [cell, ite_eq_left h, FMat.add_apply, Complex.add_re, Complex.add_im]
    refine Eq.trans ?_ (add_add_add_comm ..)
    refine congrArg₂ (· + ·)
      (F.pixel_real_add h.color.symm ⟨_, (h.width hw).1⟩ ⟨_, (h.width hv).1⟩) ?_
    split
    · rename_i hi
      exact F.pixel_imag_add h.color.symm hi.1 hi.2 ⟨_, (h.width hw).2⟩ ⟨_, (h.width hv).2⟩
    · exact (add_zero _).symm
  · simp [cell, h]

public lemma pattern_add (J : Scope) {W V : Width}
    (hw : RawWidth t W) (hv : RawWidth t V) :
    pattern F.Q t J (W + V) = pattern F.Q t J W + pattern F.Q t J V := by
  simp only [pattern, F.cell_add hw hv, Finset.sum_add_distrib]

end Form

end OAI.NumberTheory.BSD.AG.Grade

namespace OAI.NumberTheory.BSD.AG.Grade.Form

variable {G : Type*} [AddCommGroup G] {t : Bool} (F : Form t G)
variable {c : Color} {i j : Axis}

/-! ## Rotation and the parity defect -/

def Invariant (hc : c = .M) : Prop :=
  ∀ x, F.q (rot hc x) = F.q x

section
variable {hc : c = .M}

lemma b_rot (h : F.Invariant hc) (x y : Row t c) :
    F.B (rot hc x) (rot hc y) = F.B x y := by
  rw [F.b_def, ← map_add, h, h, h, F.b_def]

lemma b_skew (h : F.Invariant hc) (x y : Row t c) :
    F.B (rot hc x) y = - F.B x (rot hc y) := by
  rw [← F.b_rot h x, rot_rot, map_neg, neg_neg]

lemma move_rot (hj : j.color = c) (ha : Active i j) (hi : i.color = c)
    (a : S t i) (b : S t j) (hc : c = .M) :
    F.B (atom hi a) (rot hc (atom hj b)) =
      F.B (atom hi (a * incl ha b)) (rot hc (atom hj 1)) :=
  move F.B ha (atom hi) ((rot hc).comp (atom hj)) a b

lemma defect (h : F.Invariant hc) (hi : i.color = c) (a b : S t i) :
    F.B (atom hi a) (rot hc (atom hi b)) +
      F.B (atom hi a) (rot hc (atom hi b)) = 0 := by
  have e : F.B (atom hi a) (rot hc (atom hi b)) =
      F.B (atom hi b) (rot hc (atom hi a)) := by
    rw [F.move_rot hi (Active.refl i) hi a b hc,
      F.move_rot hi (Active.refl i) hi b a hc, incl_self, incl_self, mul_comm a b]
  rw [← eq_neg_iff_add_eq_zero]
  calc
    _ = _ := e
    _ = _ := by rw [F.b_symm, F.b_skew h]

lemma defect_div (h : F.Invariant hc) (hi : i.color = c)
    (hd : i.isDiv t = true) (a b : S t i) :
    F.B (atom hi a) (rot hc (atom hi b)) = 0 := by
  rw [← halves hd a, map_add, F.b_add]
  exact F.defect h hi _ _

lemma defect_zero (h : F.Invariant hc) (hi : i.color = c)
    (x : Row t c) (m : ℕ) (hp : PureRow t x.val ∨ m = 2) :
    m • F.B (atom hi (re i x)) (rot hc (atom hi (im i x))) = 0 := by
  rcases hp with hp | rfl
  · cases hd : i.isDiv t
    · rcases hp hd (hi.trans hc) with hr | hr
      · have e : re i x = 0 := Subtype.ext hr
        rw [e, map_zero, map_zero, AddMonoidHom.zero_apply, smul_zero]
      · have e : im i x = 0 := Subtype.ext hr
        rw [e, map_zero, map_zero, map_zero, smul_zero]
    · rw [F.defect_div h hi hd, smul_zero]
  · rw [two_nsmul]
    exact F.defect h hi _ _

end

/-! ## Diagonal -/

def Compatible (x : Row t c) : Prop :=
  (∀ i, (x.val i).im = 0) ∨ ∃ hc : c = .M, F.Invariant hc

lemma diag_re (x : Row t c) (i : Axis) :
    (FMat.outer x.val i i).re =
      ((re i x * re i x + im i x * im i x : S t i) : ℝ) := by
  rw [FMat.outer_apply]
  simp [coe_re, coe_im]

lemma diag_eq (x : Row t c) (i : Axis) (m : ℕ) (hp : PureRow t x.val ∨ m = 2)
    (h : F.Compatible x) :
    m • cell F.Q t i i (FMat.outer x.val i i) = m • F.q (piece i x) := by
  by_cases hi : i.color = c
  · rw [cell, ite_eq_left (Active.refl i), ite_eq_right (fun e => e.1 rfl), add_zero,
      diag_re, F.pixel_diag_add, F.pixel_square hi, F.pixel_square hi]
    rcases h with hr | ⟨hc,h⟩
    · have e : im i x = 0 := Subtype.ext (hr i)
      rw [piece_real hi x (hr i), e, map_zero, F.q_zero, add_zero]
    · rw [piece_gaussian hc hi x, F.q_add, h]
      symm
      rw [smul_add, F.defect_zero h hi x m hp, add_zero]
  · rw [piece_zero hi, F.q_zero, FMat.outer_apply,
      (valid x).cross hi, mul_zero, cell_zero]

/-! ## Off-diagonal -/

lemma off_re (x : Row t c) (ha : Active i j) :
    (FMat.outer x.val i j).re =
      ((re i x * incl ha (re j x) + im i x * incl ha (im j x) : S t i) : ℝ) := by
  rw [FMat.outer_apply]
  simp [coe_re, coe_im, coe_incl]

lemma off_im (x : Row t c) (ha : Active i j) :
    (FMat.outer x.val i j).im =
      ((re i x * incl ha (im j x) - im i x * incl ha (re j x) : S t i) : ℝ) := by
  rw [FMat.outer_apply]
  simp [coe_re, coe_im, coe_incl, sub_eq_add_neg]

lemma expand {hc : c = .M} (h : F.Invariant hc) (ha : Active i j)
    (hi : i.color = c) (hj : j.color = c) (a b : S t i) (d e : S t j) :
    F.B (atom hi a + rot hc (atom hi b)) (atom hj d + rot hc (atom hj e)) =
      F.B (atom hi (a * incl ha d + b * incl ha e)) (atom hj 1) +
        F.B (atom hi (a * incl ha e - b * incl ha d)) (rot hc (atom hj 1)) := by
  rw [F.b_add, map_add, map_add (F.B (rot hc _)), F.b_rot h, F.b_skew h]
  rw [move F.B ha (atom hi) (atom hj) a d,
    move F.B ha (atom hi) (atom hj) b e,
    F.move_rot hj ha hi a e hc, F.move_rot hj ha hi b d hc]
  rw [map_add (atom hi), F.b_add, map_sub (atom hi),
    map_sub F.B, AddMonoidHom.sub_apply]
  abel

lemma off_active (x : Row t c) (ha : Active i j) (hne : i ≠ j)
    (hi : i.color = c) (hj : j.color = c) (h : F.Compatible x) :
    cell F.Q t i j (FMat.outer x.val i j) = F.B (piece i x) (piece j x) := by
  rw [cell, ite_eq_left ha, off_re x ha, F.pixel_real hi hj hne]
  rcases h with hr | ⟨hc,h⟩
  · have e : im i x = 0 := Subtype.ext (hr i)
    have hz : (FMat.outer x.val i j).im = 0 := by
      rw [FMat.outer_apply]
      simp [hr]
    rw [e, zero_mul, add_zero, hz, pixel_zero, ite_self, add_zero,
      piece_real hi x (hr i), piece_real hj x (hr j)]
    exact (move F.B ha (atom hi) (atom hj) _ _).symm
  · rw [ite_eq_left ⟨hne,hi.trans hc⟩, off_im x ha, F.pixel_imag hi hj hne hc,
      piece_gaussian hc hi x, piece_gaussian hc hj x]
    exact (F.expand h ha hi hj ..).symm

lemma off_pair (x : Row t c) (hne : i ≠ j) (h : F.Compatible x) :
    cell F.Q t i j (FMat.outer x.val i j) +
      cell F.Q t j i (FMat.outer x.val j i) =
      F.B (piece i x) (piece j x) := by
  by_cases hi : i.color = c
  · by_cases hj : j.color = c
    · rcases Active.total (hi.trans hj.symm) with ha | ha
      · have hna : ¬ Active j i := fun h' => hne (ha.antisymm h')
        rw [F.off_active x ha hne hi hj h, cell, ite_eq_right hna, add_zero]
      · have hna : ¬ Active i j := fun h' => hne (h'.antisymm ha)
        rw [F.off_active x ha hne.symm hj hi h, cell, ite_eq_right hna, zero_add, F.b_symm]
    · rw [piece_zero hj, map_zero, FMat.outer_apply, FMat.outer_apply,
        (valid x).cross hj, mul_zero, star_zero, zero_mul, cell_zero, cell_zero, add_zero]
  · rw [piece_zero hi, map_zero, AddMonoidHom.zero_apply,
      FMat.outer_apply, FMat.outer_apply, (valid x).cross hi,
      star_zero, zero_mul, mul_zero, cell_zero, cell_zero, add_zero]

/-! ## Sum -/

lemma sum_decomposition (m : ℕ) (v : Axis → Row t c) (z : Axis → Axis → G)
    (hd : ∀ i, m • z i i = m • F.q (v i))
    (ho : ∀ i j, i ≠ j → z i j + z j i = F.B (v i) (v j))
    (J : Scope) :
    m • (∑ i ∈ J, ∑ j ∈ J, z i j) = m • F.q (∑ i ∈ J, v i) := by
  induction J using Finset.induction_on with
  | empty => simp [F.q_zero]
  | @insert i J hi ih =>
    have hoff :
        (∑ j ∈ J, z i j) + (∑ j ∈ J, z j i) =
          F.B (v i) (∑ j ∈ J, v j) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => ho i j (fun e => hi (e.symm ▸ hj))
    simp only [Finset.sum_insert hi, Finset.sum_add_distrib]
    rw [← add_assoc, add_assoc (z i i), hoff, smul_add, ih, smul_add, hd,
      F.q_add, smul_add, smul_add]
    exact add_right_comm ..

/-- Abstract rank-one identity. `hQ`: Q depends only on the scoped entries.
`hr`: real row or rotation invariance available in the row color.
`hp`: pure ordinary coefficients, or use the doubled formula. -/
public theorem pattern_outer (J : Scope) (m : ℕ) {x : MarkRow} (hx : AGRow t c x)
    (hQ : ∀ y, (∀ i ∈ J, y i = x i) → F.Q c y = F.Q c x)
    (hr : (∀ i, (x i).im = 0) ∨
      (c = .M ∧ ∀ y, AGRow t c y → F.Q c (Complex.I • y) = F.Q c y))
    (hp : PureRow t x ∨ m = 2) :
    m • pattern F.Q t J (FMat.outer x) = m • F.Q c x := by
  let y : Row t c := ⟨x,hx⟩
  have h : F.Compatible y := by
    rcases hr with hr | ⟨hc,hr⟩
    · exact .inl hr
    · exact .inr ⟨hc, fun z => hr z.val (valid z)⟩
  refine (F.sum_decomposition m (fun i => piece i y)
    (fun i j => cell F.Q t i j (FMat.outer x i j))
    (fun i => F.diag_eq y i m hp h)
    (fun _ _ hn => F.off_pair y hn h) J).trans ?_
  exact congrArg (m • ·) (hQ _ fun _ hi => sum_piece J y hi)

end OAI.NumberTheory.BSD.AG.Grade.Form

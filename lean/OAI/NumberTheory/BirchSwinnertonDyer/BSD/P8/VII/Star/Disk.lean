module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

/-- Complex disk: center `(x,y)`, radius `r`, all in units 10⁻⁴⁵. If `ok` is false,
the whole complex plane instead. -/
structure Disk where
  x : ℤ
  y : ℤ
  r : ℕ := 0
  ok : Bool := true
deriving Repr

namespace Disk

def u : ℕ := 10^45
def point (x y : ℤ) : Disk := { x, y }
def unit : Disk := point u 0

def re (a : Disk) : Disk := { a with y := 0 }

def bar (a : Disk) : Disk := { a with y := -a.y }

def size (a : Disk) : ℕ := a.x.natAbs + a.y.natAbs
def upper (a : Disk) : ℕ := a.size + a.r

instance : Neg Disk := ⟨fun a => { a with x := -a.x, y := -a.y }⟩
instance : Add Disk := ⟨fun a b =>
  ⟨a.x+b.x, a.y+b.y, a.r+b.r, a.ok && b.ok⟩⟩
instance : Sub Disk := ⟨fun a b => a + -b⟩
instance : Mul Disk := ⟨fun a b => ⟨
  (a.x*b.x - a.y*b.y)/u,
  (a.x*b.y + a.y*b.x)/u,
  3 + (a.r*b.upper + a.size*b.r)/u,
  a.ok && b.ok⟩⟩

def rss (a : Disk) : ℤ := a.x*a.x + a.y*a.y

def wouldInvert (a : Disk) : Disk :=
  point (a.x*u*u/a.rss) (-a.y*u*u/a.rss)

def checkInv (a : Disk) (x y : ℤ) : Disk :=
  let p := point x y
  let δ := (unit - a*p).upper
  ⟨x, y, 40*δ, a.ok && p.size ≤ 20*u && 2*δ ≤ u⟩

def recip (a : Disk) : Disk :=
  let p := wouldInvert a
  checkInv a p.x p.y

-- Approximate square root by Newton. As with `wouldRoot`, no guarantees
-- needed: residual check determines the actual error bound later.
def rootNat (n : ℕ) : ℕ :=
  Nat.rec (4*u) (fun _ b => (b+n/b)/2) 14

def wouldRoot (a : Disk) : Disk :=
  let n := rootNat a.rss.toNat
  let x := rootNat (u*(a.x+n).toNat/2)
  point x (a.y*u/(2*x:ℤ))

def checkRoot (a : Disk) (x y : ℤ) : Disk :=
  let p := point x y
  ⟨x, y, 100*(a - p*p).upper, a.ok && (u:ℤ) ≤ 100*x⟩

def rad (a : Disk) : Disk :=
  let p := wouldRoot a
  checkRoot a p.x p.y

theorem up : 0 < (u : ℝ) := by norm_num [u]

def val (a : Disk) : ℂ := ⟨a.x, a.y⟩

def encl (a : Disk) (z : ℂ) : Prop := a.ok → ‖z*u-a.val‖ ≤ a.r

variable {a b : Disk} {z w : ℂ}

theorem atPoint (x y : ℤ) : (point x y).encl ((point x y).val/u) := by
  intro _
  rw [div_mul_cancel₀ _ (by exact_mod_cast up.ne'), sub_self, norm_zero]; positivity

theorem one : unit.encl 1 := by
  intro _
  simp [val, unit, point]
  apply Complex.ext <;> simp

theorem size_bound (a : Disk) : ‖a.val‖ ≤ a.size := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp [val, size]

namespace encl

theorem upper_bound (h : a.encl z) (ok : a.ok) : ‖z‖ * u ≤ a.upper := by
  have := norm_le_norm_sub_add (z*u) a.val
  rw [norm_mul, Complex.norm_natCast] at this
  simp only [upper, Nat.cast_add]
  linarith [h ok, a.size_bound]

theorem re (h : a.encl z) : a.re.encl z.re := by
  intro ok
  rw [show (z.re:ℂ)*u-a.re.val = (z*u-a.val).re by apply Complex.ext <;> simp [Disk.re, val],
    Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (h ok)

open scoped ComplexConjugate in
theorem bar (h : a.encl z) : a.bar.encl (conj z) := by
  intro ok
  rw [show a.bar.val = conj a.val by apply Complex.ext <;> simp [Disk.bar, val]]
  simpa using (show ‖conj (z*u-a.val)‖ ≤ _ by rw [RCLike.norm_conj]; exact h ok)

theorem neg (h : a.encl z) : (-a).encl (-z) := by
  intro ok
  rw [show (-a).val = -a.val by
    apply Complex.ext
    · change ((-a.x:ℤ):ℝ) = _; simp [val]
    · change ((-a.y:ℤ):ℝ) = _; simp [val],
    neg_mul, neg_sub_neg, norm_sub_rev]
  exact h ok

theorem add (h : a.encl z) (g : b.encl w) : (a+b).encl (z+w) := by
  intro ok
  rw [show (a+b).val = a.val+b.val by
    apply Complex.ext <;> exact Int.cast_add ..,
    add_mul, add_sub_add_comm, show (a+b).r = a.r+b.r from rfl, Nat.cast_add]
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
  exact (norm_add_le ..).trans (add_le_add (h p) (g q))

theorem sub (h : a.encl z) (g : b.encl w) : (a-b).encl (z-w) := h.add g.neg

theorem round (n : ℤ) : |(n:ℝ) - ((n/u:ℤ):ℝ)*u| ≤ u := by
  exact_mod_cast show |n - n/u*u| ≤ (u:ℤ) by
    have t : 0 < (u:ℤ) := by exact_mod_cast up
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.ediv_mul_le _ t.ne'))]
    linarith [Int.lt_ediv_add_one_mul_self n t]

theorem product (a b : Disk) : ‖a.val*b.val-(a*b).val*u‖ ≤ (u:ℝ)+u := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · simpa [val] using! round (a.x*b.x-a.y*b.y)
  simpa [val] using! round (a.x*b.y+a.y*b.x)

theorem mul (h : a.encl z) (g : b.encl w) : (a*b).encl (z*w) := by
  intro ok
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
  let n := a.r*b.upper + a.size*b.r
  apply le_of_mul_le_mul_right _ up
  rw [← Complex.norm_natCast, ← norm_mul, Complex.norm_natCast,
    show _ * (u:ℂ) = (z*u-a.val)*(w*u) + a.val*(w*u-b.val) +
      (a.val*b.val-(a*b).val*u) by ring]
  apply (norm_add_le ..).trans
  apply le_trans (add_le_add (norm_add_le ..) (product a b))
  rw [norm_mul, norm_mul w, norm_mul, Complex.norm_natCast]
  apply le_trans (add_le_add_left (add_le_add
    (mul_le_mul (h p) (g.upper_bound q) (by positivity) (by positivity))
    (mul_le_mul a.size_bound (g q) (norm_nonneg _) (by positivity))) _)
  exact_mod_cast show n + (u+u) ≤ (3+n/u)*u by
    rw [add_mul]
    have := Nat.lt_div_mul_add (a := n) (by exact_mod_cast up : 0 < u)
    omega

theorem inv (h : a.encl z) (x y : ℤ) : (checkInv a x y).encl z⁻¹ := by
  let p := point x y
  let w := p.val/u
  intro ok
  let d := unit-a*p
  have hguard : a.ok ∧ p.size ≤ 20*u ∧ 2*d.upper ≤ u := by
    simpa [checkInv, and_assoc] using ok
  obtain ⟨ha,hp,hd⟩ := hguard
  have od : d.ok := by
    change (true && (a.ok && true)) = true
    simp [ha]
  have e : ‖1-z*w‖ * u ≤ d.upper := (one.sub (h.mul (atPoint x y))).upper_bound od
  have r : ‖1-z*w‖ ≤ 1/2 := by
    apply le_of_mul_le_mul_right (e.trans ?_) up
    linarith [show 2*(d.upper:ℝ) ≤ u by exact_mod_cast hd]
  have s : 1/2 ≤ ‖z‖ * ‖w‖ := by
    have := norm_le_norm_sub_add (1:ℂ) (z*w)
    rw [norm_one, norm_mul] at this; linarith
  have sw : ‖w‖ ≤ 20 := by
    rw [show w = p.val/u from rfl, norm_div, Complex.norm_natCast, div_le_iff₀ up]
    exact p.size_bound.trans (by exact_mod_cast hp)
  have sz : 1/40 ≤ ‖z‖ := by
    linarith [mul_le_mul_of_nonneg_left sw (norm_nonneg z)]
  have hz : z ≠ 0 := norm_pos_iff.mp (by linarith)
  change _ ≤ ((40*d.upper:ℕ):ℝ)
  have un : (u:ℂ) ≠ 0 := by exact_mod_cast up.ne'
  rw [show _ - (checkInv a x y).val = ((1-z*w)*u)/z by
    change _ - p.val = _
    unfold w
    field_simp,
    norm_div, norm_mul, Complex.norm_natCast, div_le_iff₀ (norm_pos_iff.mpr hz)]
  push_cast
  apply e.trans
  linarith [mul_le_mul_of_nonneg_left sz (show 0 ≤ (d.upper:ℝ) by positivity)]

theorem recip (h : a.encl z) : a.recip.encl z⁻¹ := h.inv _ _

theorem root (h : a.encl z) {v : ℂ} (vsq : v*v = z) (vr : 0 ≤ v.re) (x y : ℤ) :
    (checkRoot a x y).encl v := by
  let p := point x y
  let w := p.val/u
  let d := a - p*p
  intro ok
  have c : a.ok ∧ (u:ℤ) ≤ 100*x := by simpa [checkRoot] using ok
  have od : d.ok := by
    change (a.ok && (true && true)) = true
    simp [c.1]
  have e : ‖z-w*w‖ * u ≤ d.upper :=
    (h.sub ((atPoint x y).mul (atPoint x y))).upper_bound od
  have un : (u:ℂ) ≠ 0 := by exact_mod_cast up.ne'
  have we : w*u = p.val := div_mul_cancel₀ _ un
  have wr : w.re * u = x := by simpa [val,p,point] using congrArg Complex.re we
  have b : 1/100 ≤ ‖v+w‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re]
    have : 1/100 ≤ w.re := by
      apply le_of_mul_le_mul_right _ up
      linarith [show (u:ℝ) ≤ 100*x by exact_mod_cast c.2]
    linarith
  rw [← vsq, show v*v-w*w = (v-w)*(v+w) by ring, norm_mul, mul_right_comm] at e
  change ‖_-p.val‖ ≤ ((100*d.upper:ℕ):ℝ)
  rw [← we, ← sub_mul, norm_mul, Complex.norm_natCast]
  push_cast
  linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ ‖v-w‖ * u by positivity)]

theorem rad_of (h : a.encl z) {v : ℂ} (vsq : v*v = z) (vr : 0 ≤ v.re) :
    a.rad.encl v := h.root vsq vr _ _

theorem rad (h : a.encl z) : a.rad.encl z.sqrt := by
  refine h.rad_of ?_ ?_
  · rw [← sq, Complex.sqrt, ← Complex.cpow_mul_nat]
    norm_num
  · rw [Complex.sqrt_eq_real_add_ite]
    split <;> simp <;> positivity

theorem real (h : a.encl z) (ok : a.ok) : |z.re*u-a.x| ≤ a.r := by
  simpa [val] using (Complex.abs_re_le_norm _).trans (h ok)

theorem imag (h : a.encl z) (ok : a.ok) : |z.im*u-a.y| ≤ a.r := by
  simpa [val] using (Complex.abs_im_le_norm _).trans (h ok)

end encl
end Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

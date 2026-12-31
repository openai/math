module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Curb

/-!
# Slope rounding

Phases must descend modulo turns through the time and axial identifications,
and even through the finer axial period requested by one of the inputs.
We make coefficientwise slope corrections. We need:

* corrections depending only on the sector (here given by its center y)
  and the item being corrected;
* coherence across optical stencils (whose node variable is integral);
* corrections that sum to zero so as not to disturb the exact payment;
* global rendering at arbitrary inputs, despite exact integer rounding.

In a calibration sector the two deck directions are triangular in
label space (`Spindle.delta`). Compute the two slope increments for
periodicity, change back to label covectors, then use:
* interpolation on the sector lattice to enforce rendering;
* interpolation from two consecutive nodes in a stencil;
* the negative-sum prescription on the last vertex.

Cf. ADS `dann`, F.C2. Here we prove the period statements at calibrated keys;
the application to illuminated sectors and duplicates uses additional geometry.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Mark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open Classical

open scoped ZoomCalc.KGrow ZoomCalc.ZRead

open Ultra ZoomCalc DSL D.Geo DSL.Geo T.Glide Roll

section
variable [Zoom]

/-! ## Rounded increments -/

def err (x : ℝ) := (round x : ℝ) - x

variable {x : K} {a : Hy ℝ}

private theorem rounded (r : Reads x a) :
    ∃ e : K, Reads e (err a) ∧ Price 0 e ∧ IntK (e + x) := by
  have b : Ev (|err a| ≤ 1/2) :=
    by filter_upwards with _; rw [err, abs_sub_comm]; exact abs_sub_round _
  obtain ⟨e,h⟩ := Moderate.exists_value (x := err a) (by unfold Moderate; kgrow [b])
  refine ⟨e,h,by kgrow [h,b],round a,(h.add r).congr ?_⟩
  simp [err,ev_const]

def hat {R : Type} [Field R] [LinearOrder R] (x : R) := max 0 (1 - 3 * |x|)

/-- Tent interpolation of a sequence of vectors. -/
def tent (f : ℤ → Two ℝ) (x : ℝ) : Two ℝ :=
  hat (err x) • f (round x)

omit [Zoom] in
theorem tent_near (f : ℤ → Two ℝ) (x : ℝ) (k : ℤ) (h : |k - x| < 2/3) :
    tent f x = hat (k - x) • f k := by
  by_cases e : round x = k
  · rw [tent,err,e]
  have n : 1 ≤ |(round x : ℝ) - k| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr e)
  have r : |(round x : ℝ) - x| ≤ 1/2 := by rw [abs_sub_comm]; exact abs_sub_round _
  have b : 1 ≤ |(round x : ℝ) - x| + |k - x| := by
    rw [abs_sub_comm (k : ℝ)]
    exact n.trans (abs_sub_le _ _ _)
  rw [tent,err,hat,hat,max_eq_left (by linarith only [b,h]),
    max_eq_left (by linarith only [b,r]), zero_smul,zero_smul]

variable {F : Hy (ℤ → Two ℝ)} {p : ℝ}

private theorem at_index {z : K} {k : Hy ℤ} {s : Two K}
    (d : |z - x| ≤ 1/2) (u : Reads z (↑k)) (v : Reads s (F k)) (r : Reads x a) :
    Reads (hat (z - x) • s) (tent F a) := by
  have h : Reads (hat (z - x)) (hat (k - a)) := by unfold hat; zread [u,r]
  refine (h.smul v).congr ?_
  have b : Reads ((2 : K)/3) ((2 : ℝ)/3) := Reads.div (.ofNat _) (.ofNat _) (by norm_num)
  exact ((u.sub r).abs.ev_lt b (d.trans_lt (by norm_num))).mono
    fun h => (tent_near _ _ _ h).symm

private theorem interp (bd : ∀ k : Hy ℤ, ∃ s : Two K, Price p s ∧ Reads s (F k)) :
    ∃ f : K → Two K, Models f (tent F) ∧ (∀ x, Price p (f x)) ∧
      ∀ x : K, ∀ k : Hy ℤ, Reads x (↑k) → Reads (f x) (F k) := by
  have ex (x : K) : ∃ v : Two K, Price p v ∧ ∀ a : Hy ℝ, Reads x a → Reads v (tent F a) := by
    let z := (x + 1/2).floor
    obtain ⟨k,u⟩ := IntK.floor (x + 1/2)
    have d : |z - x| ≤ 1/2 := by
      rw [abs_le]; constructor
      · linarith only [show x + 1/2 < z + 1 from K.lt_floor_add_one _]
      · linarith only [show z ≤ x + 1/2 from K.floor_le _]
    obtain ⟨s,p,v⟩ := bd k
    have h : Price 0 (hat (z-x)) := by unfold hat; kgrow [d]
    exact ⟨hat (z-x) • s,by simpa using h.smul p, fun _ => at_index d u v⟩
  choose f pr t using ex
  refine ⟨f,fun x _ a => t x a,pr,fun x k r => (t x _ r).congr ?_⟩
  simp [tent,err,hat,ev_const]

end

/-! ## Lattice rails in normalized periods -/

structure Rails (R : Type) where
  T : R
  Z : R
  cap : R

namespace Rails

def x {R : Type} [Field R] (s : Rails R) (P : R) (a : Two R) := a 0 / (s.T * P)
def y {R : Type} [Field R] (s : Rails R) (P : R) (a : Two R) (m n : R) :=
  (a 0 * m + a 1 * n) / (s.Z * P)

def solveFor {R : Type} [Field R] (s : Rails R) (P u v m n : R) : Two R :=
  let e := u * (s.T * P)
  ![e, (v * (s.Z * P) - e * m) / n]

def clip {R : Type} [Neg R] [LinearOrder R] (s : Rails R) (v : Two R) : Two R :=
  fun i => min s.cap (max (-s.cap) (v i))

/-- Correction vector, in phase units, to make both slopes integral.
At bad keys clip to ensure global bounds on the lattice. -/
def alter (s : Rails ℝ) (P : ℝ) (a : Two ℝ) (m n : ℝ) : Two ℝ :=
  s.clip (s.solveFor P (err (s.x P a)) (err (s.y P a m n)) m n)

variable [Zoom]

def Paid (s : Rails K) (P : K) (a : Two K) (m n : K) : Prop :=
  IntK (s.x P a) ∧ IntK (s.y P a m n)

/-- Bounds for rail prices in terms of the rounding allowance. -/
structure Ready (c : ℝ) (s : Rails K) (r : Hy (Rails ℝ)) : Prop where
  pos : 0 < c
  T : Price (-c / 2) s.T
  Z : Price (-c / 2) s.Z
  t0 : s.T ≠ 0
  z0 : s.Z ≠ 0
  cap : s.cap = mon (-c)
  rt : Reads s.T r.T
  rz : Reads s.Z r.Z
  rc : Reads s.cap r.cap

variable {c : ℝ} {s : Rails K} {r : Hy (Rails ℝ)} {P : K} {a : Two K}
variable {m n : K} {M N p : Hy ℝ} {A : Hy (Two ℝ)}

namespace Ready
variable (h : Ready c s r)
include h

theorem cap_pos : 0 < s.cap := h.cap ▸ mon_pos _

private theorem clip_some (v : Hy (Two ℝ)) : ∃ e : Two K, Price (-c) e ∧ Reads e (r.clip v) := by
  have b (i) : Ev (|r.clip v i| ≤ r.cap) := by
    filter_upwards [Reads.zero.ev_lt h.rc h.cap_pos] with _ g
    rw [clip,abs_le]
    exact ⟨le_min (neg_le_self g.le) (le_max_left _ _),min_le_left _ _⟩
  have d := h.rc.moderate
  have e (i) : Moderate (r.clip v i) := by unfold Moderate at *; kgrow [d,b i]
  choose f g using fun i => (e i).exists_value
  refine ⟨f,fun i => ?_,g⟩
  kgrow [g i,h.rc,h.cap,b i]

theorem pays (rp : Reads P p) (np : ExactPrice 0 P)
    (rm : Reads m M) (rn : Reads n N) (nm : Price 0 m) (nn : ExactPrice 0 n)
    (ra : Reads a A) {e : Two K} (re : Reads e (r.alter p A M N)) :
    s.Paid P (a + e) m n := by
  have tn := mul_ne_zero h.t0 np.low.ne_zero
  have zn := mul_ne_zero h.z0 np.low.ne_zero
  have rx : Reads (s.x P a) (r.x p A) := (ra 0).div (h.rt.mul rp) tn
  have ry : Reads (s.y P a m n) (r.y p A M N) :=
    (((ra 0).mul rm).add ((ra 1).mul rn)).div (h.rz.mul rp) zn
  obtain ⟨u,ru,pu,iu⟩ := rounded rx
  obtain ⟨v,rv,pv,iv⟩ := rounded ry
  have same : e = s.clip (s.solveFor P u v m n) := by
    apply re.uniq
    unfold alter solveFor clip
    zread [rp,ru,rv,h.rt,h.rz,h.rc,rm,rn]
    exact fun _ => nn.low.ne_zero
  have pe : Price (-c / 2) (s.solveFor P u v m n) := by
    dsimp only [solveFor]
    ezprice [h.T,h.Z,pu,pv,np,nm,nn]
  have noclip : s.clip (s.solveFor P u v m n) = s.solveFor P u v m n := by
    funext i
    have b : |s.solveFor P u v m n i| ≤ s.cap := by kgrow [h.cap,h.pos,pe.apply i]
    rw [clip,max_eq_right (abs_le.mp b).1,min_eq_right (abs_le.mp b).2]
  rw [same,noclip]
  constructor
  · rw [x,Pi.add_apply, add_div]
    change IntK (s.x P a + u * _ / _)
    rw [mul_div_cancel_right₀ _ tn,add_comm]; exact iu
  · convert iv using 1
    simp only [y,Pi.add_apply, solveFor, Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [add_mul, add_mul, div_mul_cancel₀ _ nn.low.ne_zero]
    linear_combination mul_div_cancel_right₀ v zn

end Ready

namespace Paid

variable {b : Two K}

theorem zero : s.Paid P 0 m n := by simp [Paid,x,y]

theorem add (p : s.Paid P a m n) (q : s.Paid P b m n) : s.Paid P (a+b) m n := by
  simp only [Paid,x,y,Pi.add_apply,add_mul]
  rw [add_add_add_comm,add_div,add_div]
  exact ⟨p.1.add q.1,p.2.add q.2⟩

theorem sub (p : s.Paid P a m n) (q : s.Paid P b m n) : s.Paid P (a-b) m n := by
  simp only [Paid,x,y,Pi.sub_apply,sub_mul]
  rw [sub_add_sub_comm,sub_div,sub_div]
  exact ⟨p.1.sub q.1,p.2.sub q.2⟩

theorem smul (p : s.Paid P a m n) {t} (h : IntK t) : s.Paid P (t • a) m n := by
  simp only [Paid,x,y,Pi.smul_apply,smul_eq_mul]
  rw [mul_assoc t, mul_assoc t, ← mul_add, mul_div_assoc, mul_div_assoc]
  exact ⟨h.mul p.1,h.mul p.2⟩

theorem delta (p : s.Paid P a m n) {t z}
    (nt : s.T ≠ 0) (nz : s.Z ≠ 0)
    (ht : IntK (t * s.T)) (hz : IntK (z * s.Z)) :
    IntK ((a 0 * (t + m * z) + a 1 * (n * z)) / P) := by
  convert (p.1.mul ht).add (p.2.mul hz) using 1
  rw [x,y, div_mul_eq_mul_div,div_mul_eq_mul_div]
  by_cases np : P = 0
  · simp [np]
  field_simp
  ring

end Paid

end Rails

section
variable {R : Type} [Field R] (w : Spindle R) (y : R)

/-- Sector azimuth and tilt. -/
def az := w.azim (pivot y)
def tilt := w.tilt (pivot y) 0 0

def node := (y - w.first) / w.step
end

def mark (r : Rails ℝ) (w : Spindle ℝ) (P : ℝ) (a : Two ℝ) (y : ℝ) : Two ℝ :=
  tent (fun k =>
    let z := w.first + k * w.step
    r.alter P a (az w z) (tilt w z)) (node w y)

variable [Zoom] [Request] [Design] [Forecast] {m : Menu}

section
variable {c : ℝ} {s : Rails K} {r : Hy (Rails ℝ)} (q : Rails.Ready c s r)
  {b : Roll m K} {w : Hy (Roll m ℝ)} (l : b.Renders w) (h : Hue m)
  {P : K} {a : Two K} {p : Hy ℝ} {A : Hy (Two ℝ)}
include q l

theorem mark_reach (rp : Reads P p) (np : ExactPrice 0 P)
    (ra : Reads a A) (step : (b.spindle h).step ≠ 0) :
    ∃ e : K → Two K, Models e (mark r (w.spindle h) p A) ∧ (∀ y, Price (-c) (e y)) ∧
      ∀ y, b.Key h y → s.Paid P (a + e y) (az (b.spindle h) y) (tilt (b.spindle h) y) := by
  let w0 := b.spindle h
  let W : Hy (Spindle ℝ) := w.spindle h
  let z : Hy (ℤ → ℝ) := fun k => W.first + k * W.step
  let F : Hy (ℤ → Two ℝ) := fun k => r.alter p A (az W (z k)) (tilt W (z k))
  obtain ⟨f,g,j,it⟩ := interp (F := F) (p := -c) (fun _ => q.clip_some _)
  have t := l.spindle h
  refine ⟨fun y => f (node w0 y), ?_, fun _ => j _, ?_⟩
  · intro y _ Y r
    exact g (Set.mem_univ _) ((r.sub t.first).div t.step step)
  · intro y hy
    obtain ⟨k,rk⟩ := hy.lattice
    have rz : Reads y (z k) := by
      simpa only [div_mul_cancel₀ _ step, add_sub_cancel] using
        t.first.add (rk.mul t.step)
    have ry : Reads (pivot y) (pivot (z k)) := by unfold pivot; zread [rz]
    exact q.pays rp np (t.azim trivial ry) (t.tilt trivial ry 0 0)
      hy.azim hy.tilt ra (it _ k rk)

end

/-! ## The prescription -/

section
variable {R : Type} [Field R]

omit [Zoom]

/-- Raw table before enforcement of coherence. -/
abbrev Table (m : Menu) (R : Type) :=
  Hue m → Pool m → Fin 24 → Fin 2 → R → Two R

/-- Negative sum adjustment at vertex zero, for transactions; no j=1
coefficient needed for solos. -/
def fine (v : Table m R) (h : Hue m) (p : Pool m) (i : Fin 24) (j : Fin 2) (y : R) : Two R :=
  if solo p then (if j = 0 then v h p i j y else 0)
  else v h p i j y - if i = 0 then ∑ k, v h p k j y else 0

/-- Corrected table, interpolated from two consecutive nodes. -/
def tuned (v : Table m R) (h : Hue m) (p : Pool m) (i : Fin 24) (j : Fin 2) (y : R) : Two R :=
  match p with
  | .pole L n _ =>
    let u := fine v h (lowPool L) i j y
    u + (n.val : R) • (fine v h (highPool L) i j y - u)
  | .solo k => fine v h (.solo k) i j y
  | .stress d g => fine v h (.stress d g) i j y

variable (v : Table m R) (h : Hue m) (j : Fin 2) (y : R)

theorem fine_sum (p : Pool m) (hp : solo p = false) :
    ∑ i, fine v h p i j y = 0 := by
  simp [fine,hp,Finset.sum_sub_distrib]

theorem tuned_sum (p : Pool m) (hp : solo p = false) :
    ∑ i, tuned v h p i j y = 0 := by
  cases p
  · contradiction
  · exact fine_sum v h j y _ hp
  · simp only [tuned, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib]
    rw [fine_sum _ _ _ _ _ (by rfl), fine_sum _ _ _ _ _ (by rfl)]
    simp

variable (b : Roll m R)

/-- Slope in mask. -/
def pale (h : Hue m) : Two R := ![b.soft h, b.soft h * b.pitch]

/-- Slope in pen without corrections. -/
def steep (h : Hue m) (p : Pool m) (i : Fin 24) (k t : R) : Two R :=
  (b.hard h * b.weight h p i k t) • ![(b.alpha^2)⁻¹, b.vel p i 0 / b.alpha]

end

def basisSlope {R : Type} [Field R] (b : Roll m R)
    (h : Hue m) (p : Pool m) (i : Fin 24) : Fin 2 → Two R :=
  ![steep b h p i 1 0, steep b h p i 0 1]

/-- Marked roll, in the prescription. -/
def finish (r : Rails ℝ) (w : Roll m ℝ) : Roll m ℝ :=
  w.mark (fun h => mark r (w.spindle h) 1 (pale w h))
    (tuned (fun h p i j => mark r (w.spindle h) w.turn (basisSlope w h p i j)))

section Tuning

theorem tuned_solo (v : Table m K) h p i : tuned v h (.solo p) i 1 = 0 := by
  funext y
  simp [tuned,fine,solo]

theorem tuned_family (v : Table m K) h i j y :
    PoleFamily (fun p => tuned v h p i j y) := by
  intro L
  let f p := fine v h p i j y
  refine ⟨f (lowPool L) - (f (highPool L) - f (lowPool L)), f (highPool L) - f (lowPool L),
    fun n _ => ?_⟩
  rw [add_smul, one_smul, add_comm (_ • _), ← add_assoc, sub_add_cancel]
  rfl

theorem tuned_read {v : Table m K} {V : Hy (Table m ℝ)}
    (r : ∀ h p i j, Models (v h p i j) (V h p i j)) (h p i j) :
    Models (tuned v h p i j) (tuned V h p i j) := by
  have t (p) : Models (fine v h p i j) (fine V h p i j) := by
    unfold fine
    zread [r]
  cases p
  · exact t _
  · exact t _
  · intro y _ Y rY
    simp only [tuned]
    zread [t,rY]

theorem tuned_price {c : ℝ} {v : Table m K}
    (r : ∀ h p i j y, Price c (v h p i j y)) (h p i j y) :
    Price c (tuned v h p i j y) := by
  have t (p) : Price c (fine v h p i j y) := by
    unfold fine; split
    · split
      · exact r h p i j y
      · exact .zero
    · refine (r h p i j y).sub ?_
      split
      · exact Price.sum fun k _ => r h p k j y
      · exact .zero
  cases p
  · exact t _
  · exact t _
  · simp only [tuned]
    refine (t _).add ?_
    simpa using (Price.natCast _).smul ((t _).sub (t _))

variable [Pen.Press] {f : ℝ} {b : Roll m K} (r : b.Temper f)
include r

theorem basis_family (h i j) : PoleFamily (fun p => basisSlope b h p i j) := by
  have g (k t) : PoleFamily (fun p => steep b h p i k t) := by
    intro L
    obtain ⟨u,v,e⟩ := r.family_weight h i k t L
    let z : Two K := ![(b.alpha^2)⁻¹, b.vel (lowPool L) i 0 / b.alpha]
    refine ⟨(b.hard h * u) • z, (b.hard h * v) • z, fun n pol => ?_⟩
    simp only [steep,e,r.pole_vel]
    change (_ * (_ + _ • v)) • z = _
    module
  fin_cases j <;> exact g _ _

theorem tuned_pays {s : Rails K} {P u z y : K} {h i j} {v : Table m K}
    (rv : ∀ p, s.Paid P (basisSlope b h p i j + v h p i j y) u z)
    {p} (i0 : solo p = false → i ≠ 0) :
    s.Paid P (basisSlope b h p i j + tuned v h p i j y) u z := by
  have d (p) (e : solo p = false) (ix : i ≠ 0) :
      s.Paid P (basisSlope b h p i j + fine v h p i j y) u z := by
    simpa [fine,e,ix] using rv p
  cases p
  · fin_cases j
    · exact rv _
    · rename_i a
      change s.Paid P (steep b _ _ _ 0 1 + tuned v h (.solo a) i 1 y) u z
      rw [tuned_solo,steep,r.weight_solo,mul_zero,zero_smul,Pi.zero_apply,zero_add]
      exact .zero
  · exact d _ rfl (i0 rfl)
  · rename_i L n pol
    have g := (basis_family r h i j).interp L n pol
    simp only [g,tuned]
    have a := d (lowPool L) rfl (i0 rfl)
    have b' := d (highPool L) rfl (i0 rfl)
    convert a.add ((b'.sub a).smul (.natCast n.val)) using 1
    module

end Tuning

section
variable (b : Roll m K) {s : Rails K} {T Z : K}

private theorem mask_shift (h : Hue m) (y : K) (l : Launch K)
    (nt : s.T ≠ 0) (nz : s.Z ≠ 0) (ht : IntK (T * s.T)) (hz : IntK (Z * s.Z))
    (a : s.Paid 1 (pale b h + b.fix h y) (az (b.spindle h) y) (tilt (b.spindle h) y)) :
    IntK (b.penMask h y (l + (b.spindle h).delta y T Z) - b.penMask h y l) := by
  convert a.delta nt nz ht hz using 1
  simp [penMask,Spindle.delta,pale,az,tilt]
  ring

def gradient (h : Hue m) (y : K) (p : Pool m) (i : Fin 24) (k t : K) : Two K :=
  k • (basisSlope b h p i 0 + b.dot h p i 0 y) +
    t • (basisSlope b h p i 1 + b.dot h p i 1 y)

variable (h : Hue m) (y : K) (p : Pool m) (i : Fin 24) (k t : K)

private theorem gradient_eq :
    gradient b h y p i k t = steep b h p i k t +
      (k • b.dot h p i 0 y + t • b.dot h p i 1 y) := by
  simp only [gradient,basisSlope,Matrix.cons_val_zero, Matrix.cons_val_one,steep,weight]
  module

private theorem pen_shift (l W) (nt : s.T ≠ 0) (nz : s.Z ≠ 0)
    (ht : IntK (T * s.T)) (hz : IntK (Z * s.Z))
    (a : s.Paid (2*K.pi) (gradient b h y p i k t)
      (az (b.spindle h) y) (tilt (b.spindle h) y)) :
    Turn (b.pen h p i k t (y,l + (b.spindle h).delta y T Z,W) -
      b.pen h p i k t (y,l,W)) := by
  unfold Turn
  convert a.delta nt nz ht hz using 1
  congr 1
  rw [gradient_eq]
  simp [pen,Spindle.delta,steep,az,tilt]
  ring

end

variable [Pen.Press]

structure Healed (b : Roll m K) (f : ℝ) (s : Rails K) : Prop extends Temper b f where
  marks : b.Marks f
  ink : b.Ink f
  mask_pay (h y) : b.Key h y →
    s.Paid 1 (pale b h + b.fix h y) (az (b.spindle h) y) (tilt (b.spindle h) y)
  pen_pay (h y p i j) : b.Key h y → (solo p = false → i ≠ 0) →
    s.Paid (2*K.pi) (basisSlope b h p i j + b.dot h p i j y)
      (az (b.spindle h) y) (tilt (b.spindle h) y)

theorem Healed.seam {b : Roll m K} {f : ℝ} {s : Rails K}
    (r : Healed b f s) (nt : s.T ≠ 0) (nz : s.Z ≠ 0)
    {h y} (k : b.Key h y) (l W) {T Z}
    (ht : IntK (T * s.T)) (hz : IntK (Z * s.Z)) :
    b.Seam h (y,l + (b.spindle h).delta y T Z,W) (y,l,W) where
  mask := mask_shift b h y l nt nz ht hz (r.mask_pay h y k)
  vertex p i u t hu ht' := by
    let v i := (b.pen h p i u t (y,l + (b.spindle h).delta y T Z,W) -
      b.pen h p i u t (y,l,W)) / (2*K.pi)
    have one i (c : solo p = false → i ≠ 0) : IntK (v i) :=
      pen_shift b h y p i u t l W nt nz ht hz <|
        ((r.pen_pay h y p i 0 k c).smul hu).add ((r.pen_pay h y p i 1 k c).smul ht')
    by_cases hp : solo p = false
    · have e : ∑ i, v i = 0 := by
        simp only [v, ← Finset.sum_div, Finset.sum_sub_distrib,
          r.ink.balanced h p hp, sub_self, zero_div]
      by_cases ih : i = 0
      · rw [Fin.sum_univ_succ] at e
        change IntK (v i)
        rw [ih, eq_neg_of_add_eq_zero_left e]
        have a (s : Finset (Fin 23)) : IntK (∑ j ∈ s, v j.succ) := by
          induction s using Finset.induction_on with
          | empty => rw [Finset.sum_empty]; exact .zero
          | @insert i s n h =>
            rw [Finset.sum_insert n]
            exact (one _ fun _ => Fin.succ_ne_zero i).add h
        exact (a _).neg
      · exact one _ fun _ => ih
    · exact one _ fun x => (hp x).elim

section
variable {f : ℝ} {s : Rails K} {r : Hy (Rails ℝ)} (q : Rails.Ready (clarity m f) s r)
  {b : Roll m K} {w : Hy (Roll m ℝ)} (v : b.Temper f) (l : b.Renders w)

include v l in
private theorem basisSlope_reads (h p i j) :
    Reads (basisSlope b h p i j) (basisSlope w h p i j) := by
  unfold basisSlope steep weight hard
  zread [l.ref,l.vel,l.n,l.tier,l.alpha,l.repair]
  all_goals have a := v.whole.alpha_ne
  all_goals first | exact a | exact pow_ne_zero _ a

include q v l

theorem finish_spec (step : ∀ h, (b.spindle h).step ≠ 0) :
    ∃ b' : Roll m K, b'.spindle = b.spindle ∧ Healed b' f s ∧
      b'.Copy (finish r w) := by
  have pale_rd (h) : Reads (pale b h) (pale w h) := by
    unfold pale
    zread [l.soft,l.pitch]
  choose g rg pg qg using fun h => mark_reach q l h .one .one (pale_rd h) (step h)
  have rt : Reads (2*K.pi) w.turn := v.turn ▸ l.turn
  have pt : ExactPrice 0 (2*K.pi) := by kgrow []
  choose d rd pd qd using fun h p i j =>
    mark_reach q l h rt pt (basisSlope_reads v l h p i j) (step h)
  let u := b.mark g (tuned d)
  have k {h y} (a : u.Key h y) : b.Key h y := {a with}
  have t := v.mark g (tuned d)
  refine ⟨u,rfl,?_,?_⟩
  · exact {
      toTemper := t
      marks := {
        fix := pg
        dot := tuned_price pd
        solo := tuned_solo d
        solo_pen h a i x y := t.solo_pen _ _ _ _ _ (tuned_solo d h a i)
        family_dot := tuned_family d
        family_weight := t.family_weight
        family_pen h i x y z := t.family_pen h i x y z fun j => tuned_family d _ _ j _
      }
      ink := t.ink (fun h p hp j y => tuned_sum d h j y p hp)
      mask_pay h y a := qg h y (k a)
      pen_pay h y p i j a := tuned_pays v (fun p => qd h p i j y (k a))
    }
  · exact ⟨l.mark rg (tuned_read rd),t.whole⟩

end

/-! ## Assembling -/

/-- Truncated axial multiplier. -/
def gear (X mz : ℝ) : ℤ :=
  if 1 ≤ round mz ∧ (round mz : ℝ) ≤ X then round mz else 1

def railsR (m : Menu) (a : Ann ℝ) (Y : Almanac ℝ) (mz : ℝ) : Rails ℝ where
  T := a.pocketUnit * a.red / (2*Real.pi)
  Z := a.pocketUnit / 3 *
    gear (feeR m Y (-(0.05 * pitchFee m) / 4)) mz / (2*Real.pi)
  cap := feeR m Y (-(0.05 * pitchFee m))

/-- Final recipe. -/
@[instance_reducible]
def makeFlute [Camera] : Flute where
  punch m a Y mz := finish (railsR m a Y mz) (unmarked m a Y)

section
omit [Request] [Design] [Forecast] [Pen.Press]

private theorem gear_value {c : ℝ} {X : Hy ℝ} (h : 0 < c)
    (r : Reads (mon (-c/4)) X) (w : Hy ℝ) :
    ∃ mz : K, Reads mz (↑(gear X w)) ∧ IntK mz ∧ 1 ≤ mz ∧ Price (-c/4) mz ∧
      ∀ m : K, Reads m w → IntK m → 1 ≤ m → Price (-c/10) m → m = mz := by
  have m := r.moderate
  have d : Ev (1 ≤ (gear X w : ℝ) ∧ (gear X w : ℝ) ≤ X) := by
    have gt : 1 < mon (-c / 4) := by kgrow [h]
    filter_upwards [Reads.one.ev_lt r gt] with _ h
    rw [gear]
    split
    · rename_i hc; exact ⟨by exact_mod_cast hc.1, hc.2⟩
    · rw [Int.cast_one]; exact ⟨le_rfl,h.le⟩
  have d₁ : Ev (1 ≤ (gear X w : ℝ)) := d.mono fun z => z.1
  have d₂ : Ev ((gear X w : ℝ) ≤ X) := d.mono fun z => z.2
  obtain ⟨z,g⟩ := Moderate.exists_value (x := ↑(gear X w))
    (by unfold Moderate at *; kgrow [m,d₁,d₂])
  refine ⟨z,g,⟨_,g⟩,Reads.one.le g d₁,?_,?_⟩
  · kgrow [Reads.one.le g d₁,g.le r d₂]
  · intro v rw' i a p
    have rr := (Score.Keys.keyedRound i rw').rd
    apply rr.eq g
    have lo := Reads.zero.ev_lt rr (one_pos.trans_le a)
    have hi := rr.ev_lt r (by kgrow [h,p])
    filter_upwards [lo,hi] with _ l u
    rw [gear,ite_eq_left]
    have n : 0 < round w := by exact_mod_cast l
    exact ⟨by omega,u.le⟩

end

omit [Pen.Press] in
private theorem rails_value {p : Concert m} (h : p.Ready) :
    let c := clarity m p.f
    ∃ (s : Rails K) (mz : K), Rails.Ready c s (railsR m p.raw p.Y p.mzRaw) ∧
      s.T = p.A.pocketUnit * p.A.red / (2*K.pi) ∧
      s.Z = p.A.pocketUnit / 3 * mz / (2*K.pi) ∧
      IntK mz ∧ ∀ v, Reads v p.mzRaw → IntK v → 1 ≤ v → Price (-c/10) v → v = mz := by
  intro c
  have cp : 0 < c := by unfold c; eprice [h.f_pos]
  have small : 2 * p.cost ≤ c/4 := by unfold c; eprice [h.buffer,h.f_pos]
  have r := h.read_fee (-(0.05 * pitchFee m) / 4)
  rw [← mul_div_assoc,mul_neg] at r
  obtain ⟨mz,rZ,i,v,pz,u⟩ := gear_value cp r p.mzRaw
  have sizes := h.regular.toRegular.toSizes
  have rn := mul_ne_zero two_ne_zero K.pi_pos.ne'
  have un := sizes.pocketUnit_pos.ne'
  have unit : Price (-c/4) p.A.pocketUnit := by
    rw [Spine.pocketUnit, div_eq_mul_inv p.A.len]
    exact (sizes.len.val.mul sizes.a.inv).mono (by linarith only [small])
  have ru := h.link.len.div h.link.a sizes.a.pos.ne'
  have rad : Reads (2*K.pi) (2*Real.pi) := (.mul (.ofNat _) (.real _))
  let T := p.A.pocketUnit * p.A.red / (2*K.pi)
  let Z := p.A.pocketUnit / 3 * mz / (2*K.pi)
  refine ⟨⟨T,Z,mon (-c)⟩,mz,?_,rfl,rfl,i,u⟩
  refine ⟨cp, ?_, ?_, div_ne_zero (mul_ne_zero un sizes.red_pos.ne') rn,
    div_ne_zero (mul_ne_zero (div_ne_zero un (by norm_num)) (one_pos.trans_le v).ne') rn,
    rfl, (ru.mul h.link.red).div rad rn,
    ((ru.div (.ofNat _) (by norm_num)).mul rZ).div rad rn, ?_⟩
  · dsimp only [T]
    rw [sizes.red]
    kgrow [unit,cp]
  · dsimp only [Z]
    kgrow [unit,pz]
  · have e := h.read_fee (-(0.05 * pitchFee m))
    rw [mul_neg] at e
    exact e

variable [Camera]

structure Begun [Flute] (p : Concert m) : Prop extends Temper p.roll p.f where
  copy : p.roll.Copy p.punch
  spindle (h) : p.roll.spindle h = (p.picture h.band).spindle h.seat
  ink : p.roll.Ink p.f
  marks : p.roll.Marks p.f
  basic (h y l W t z) : p.roll.Key h y → Turn (t * p.A.pocketUnit * p.A.red) →
    Turn (z * p.A.pocketUnit / 3) →
    p.roll.Seam h (y, l + (p.roll.spindle h).delta y t z, W) (y, l, W)
  period (mz : K) : Reads mz p.mzRaw → IntK mz → 1 ≤ mz →
    Price (-(clarity m p.f) / 10) mz →
    ∀ h y l W t z, p.roll.Key h y → Turn (t * p.A.pocketUnit * p.A.red) →
      Turn (z * p.A.pocketUnit / 3 * mz) →
      p.roll.Seam h (y, l + (p.roll.spindle h).delta y t z, W) (y, l, W)

attribute [local instance] makeFlute

theorem begin_concert {p : Concert m} (h : p.Ready)
    (ren : ∀ j : Hue m, ((p.picture j.band).spindle j.seat).Renders
      ((p.picture j.band).spool j.seat))
    (step : ∀ j : Hue m, ((p.picture j.band).spindle j.seat).step ≠ 0) :
    Begun p := by
  obtain ⟨s,mz,q,t,z,i,u⟩ := rails_value h
  obtain ⟨b,v,l,c⟩ := exists_temper h ren
  obtain ⟨a,d,w,g⟩ := finish_spec q v l (fun j => by rw [c]; exact step j)
  have e : p.roll = a := shadow_eq g.toRenders
  subst a
  have tn {a} (v : Turn (a * p.A.pocketUnit * p.A.red)) : IntK (a * s.T) := by
    rw [t,← mul_div_assoc,← mul_assoc]
    exact v
  have zn {a} (v : Turn (a * p.A.pocketUnit / 3 * mz)) : IntK (a * s.Z) := by
    rw [z,← mul_div_assoc,← mul_assoc,← mul_div_assoc]
    exact v
  refine ⟨w.toTemper,g,(fun j => (congrFun d j).trans (c j)),w.ink,w.marks,?_,?_⟩
  · intro _ _ _ _ _ _ k a b
    refine w.seam q.t0 q.z0 k _ _ (tn a) (zn ?_)
    rw [Turn,mul_div_right_comm]
    exact IntK.mul b i
  · intro y r j lo pr
    rw [u y r j lo pr]
    exact fun _ _ _ _ _ _ k a b => w.seam q.t0 q.z0 k _ _ (tn a) (zn b)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Head.Mark.makeFlute

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Mark

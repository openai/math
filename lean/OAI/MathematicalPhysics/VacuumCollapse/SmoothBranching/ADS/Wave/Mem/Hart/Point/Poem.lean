module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Jacobi

/-!
# Standard secular lines

We take bounded sequences solving the real tridiagonal system. They
automatically decay geometrically, so have canonical lifts to exact
eigenstates on the blown-up plane. The lift preserves norm **exactly**.
This will identify, in particular, the Gaussian squeeze of the
narrow species without any remainder.

Later in the file we prove the secular gap principle: positivity once
one moves away from finitely many lines. See `deck_gap`, `resolvent`,
`solve`, `localize`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section
open Pack ZoomCalc
open scoped ComplexConjugate

open scoped Stage
open Filter

def link (m n : ℕ) : ℝ :=
  Real.sqrt (n+1) / Real.sqrt (m + n + 1) / 4

structure Song (m : ℕ) (e : ℝ) (v : ℕ → ℝ) : Prop where
  bounded : ∃ C, ∀ n, |v n| ≤ C
  zero : rdiag m * v 0 + link m 0 * v 1 = e * v 0
  step (n) : rdiag (m+(n+1)) * v (n+1) + link m (n+1) * v (n+1+1) + link m n * v n =
    e * v (n+1)

/-- A real secular line with preferred sign. -/
structure Poem where
  m : ℕ
  e : ℝ
  v : ℕ → ℝ
  song : Song m e v
  norm : ∑' n, v n ^ 2 = 1
  pos : 0 < v 0

theorem link_pos (m n) : 0 < link m n := by unfold link; positivity

theorem link_le (m n) : link m n ≤ 1/4 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [div_le_one (by positivity)]
  exact Real.sqrt_le_sqrt (by karith [Nat.cast_nonneg (α := ℝ) m])

def Decay (v : ℕ → ℝ) : Prop := ∃ C, ∀ n, |v n| ≤ C * (1/2)^n

variable {v w : ℕ → ℝ}

namespace Decay

theorem geom : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

theorem summable (h : Decay v) : Summable v := by
  obtain ⟨c,l⟩ := h
  exact ((geom.mul_left c).summable.of_norm_bounded l)

theorem moment (h : Decay v) (j : ℕ) : ∃ C, ∀ n : ℕ, |(n : ℝ)^j * v n| ≤ C := by
  obtain ⟨c,l⟩ := h
  obtain ⟨b,g⟩ := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one j
    (show |(1/2:ℝ)| < 1 by norm_num)).const_mul c).bddAbove_range
  refine ⟨b, fun n => ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (l n) (by positivity)).trans (by
    rw [mul_left_comm]; exact g (Set.mem_range_self n))

theorem bounded (h : Decay v) : ∃ C, ∀ n, |v n| ≤ C := by simpa using h.moment 0

theorem mul (hv : Decay v) (hw : Decay w) : Decay (fun n => v n * w n) := by
  obtain ⟨c,l⟩ := hv.bounded
  obtain ⟨d,k⟩ := hw
  refine ⟨c*d, fun n => ?_⟩
  rw [mul_assoc, abs_mul]
  exact mul_le_mul (l n) (k n) (abs_nonneg _) ((abs_nonneg _).trans (l n))

theorem sq (h : Decay v) : Decay (fun n => v n ^ 2) := by simp_rw [pow_two]; exact h.mul h

theorem shift (h : Decay v) : Decay (fun n => v (n+1)) := by
  obtain ⟨c,l⟩ := h
  refine ⟨c*(1/2), fun n => ?_⟩
  rw [mul_assoc, ← pow_succ']
  exact l _

theorem tail (h : Decay v) : Decay (fun n => ∑' k, v (k+n)) := by
  obtain ⟨c,l⟩ := h
  refine ⟨2*c, fun n => ?_⟩
  rw [mul_assoc, mul_comm]
  refine tsum_of_norm_bounded (f := fun k => v (k+n)) (geom.mul_left _) (fun k => ?_)
  rw [mul_assoc, ← pow_add, add_comm]
  exact l _

end Decay

namespace Song

variable {m : ℕ} {e : ℝ}

theorem decay (h : Song m e v) : Decay v := by
  obtain ⟨c,l⟩ := h.bounded
  obtain ⟨N,Nbig⟩ := eventually_atTop.mp
    (rdiag_tendsto.eventually (eventually_ge_atTop (e+1)))
  have step (k : ℕ) : ∀ n ≥ N+k, |v n| ≤ c * (1/2)^k := by
    induction k with
    | zero => simpa only [pow_zero, mul_one] using show ∀ n ≥ N+0, |v n| ≤ c from fun n _ => l n
    | succ k ih =>
      rintro (_|n) hn
      · omega
      have a := Nbig (m + (n+1)) (by omega)
      calc
        |v (n+1)| ≤ |(rdiag (m+(n+1))-e) * v (n+1)| := by
          rw [abs_mul]
          exact le_mul_of_one_le_left (abs_nonneg _) (le_trans (by karith [a]) (le_abs_self _))
        _ = |link m (n+1)*v (n+1+1) + link m n*v n| := by
          rw [← abs_neg]
          congr 1
          karith [h.step n]
        _ ≤ |link m (n+1)*v (n+1+1)| + |link m n*v n| := abs_add_le ..
        _ ≤ 1/4 * (c * (1/2)^k) + 1/4 * (c * (1/2)^k) := by
          apply add_le_add <;> rw [abs_mul, abs_of_pos (link_pos ..)] <;>
            exact mul_le_mul (link_le ..) (ih _ (by omega)) (abs_nonneg _) (by norm_num)
        _ = _ := by rw [pow_succ]; karith
  refine ⟨c / (1/2)^N, fun n => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rcases le_total n N with i|i
  · exact mul_le_mul (l n)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) i) (by positivity)
      ((abs_nonneg _).trans (l n))
  · exact (mul_le_mul_of_nonneg_right (step (n-N) n (by omega)) (by positivity)).trans
      (by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel i])

theorem scale (h : Song m e v) (r : ℝ) : Song m e (fun n => r * v n) where
  bounded := by
    obtain ⟨c,l⟩ := h.bounded
    exact ⟨|r| * c, fun n => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (l n) (abs_nonneg _)⟩
  zero := by karith [h.zero * r]
  step n := by karith [h.step n * r]

theorem uniqueness (h : Song m e v) (g : Song m e w) (l : v 0 = w 0) : v = w := by
  suffices ∀ n, v n = w n ∧ v (n+1) = w (n+1) from funext fun n => (this n).1
  intro n
  induction n with
  | zero =>
    have a := h.zero
    rw [l] at a
    exact ⟨l,mul_left_cancel₀ (link_pos m 0).ne' (by karith [a,g.zero])⟩
  | succ n ih =>
    have a := h.step n
    rw [ih.1, ih.2] at a
    exact ⟨ih.2,mul_left_cancel₀ (link_pos m (n+1)).ne' (by karith [a,g.step n])⟩

theorem normalize (h : Song m e v) {i} (hne : v i ≠ 0) :
    ∃ a : Poem, a.m = m ∧ a.e = e ∧ ∃ r, r ≠ 0 ∧ ∀ n, v n = r * a.v n := by
  have p : v 0 ≠ 0 := by
    intro z
    exact hne ((congrFun (h.uniqueness (h.scale 0) (by rw [z,mul_zero])) i).trans (zero_mul _))
  let x n := (v 0)⁻¹ * v n
  have s : Song m e x := h.scale _
  have l : x 0 = 1 := inv_mul_cancel₀ p
  let q := ∑' n, x n ^ 2
  have qp : 0 < q := by
    refine lt_of_lt_of_le ?_ (s.decay.sq.summable.le_tsum 0 (fun _ _ => sq_nonneg _))
    rw [l,one_pow]; exact zero_lt_one
  let r := Real.sqrt q
  have rp : 0 < r := Real.sqrt_pos.mpr qp
  let y n := r⁻¹ * x n
  have t : ∑' n, y n ^ 2 = 1 := by
    simp only [y, mul_pow, inv_pow, tsum_mul_left]
    rw [show r^2 = q from Real.sq_sqrt qp.le]
    exact inv_mul_cancel₀ qp.ne'
  have yp : 0 < y 0 := mul_pos (by positivity) (by rw [l]; exact zero_lt_one)
  refine ⟨⟨m,e,y,s.scale _,t,yp⟩,rfl,rfl,v 0 * r,mul_ne_zero p rp.ne',fun n => ?_⟩
  change v n = _ * (r⁻¹ * ((v 0)⁻¹ * v n))
  rw [mul_assoc, mul_inv_cancel_left₀ rp.ne', mul_inv_cancel_left₀ p]

end Song

theorem Poem.ext {a b : Poem} (hm : a.m = b.m) (he : a.e = b.e) : a = b := by
  obtain ⟨m,e,v,h,t,p⟩ := a
  obtain ⟨m',e',w,g,s,q⟩ := b
  change m = m' at hm
  change e = e' at he
  subst m' e'
  have i := (h.scale (w 0)).uniqueness (g.scale (v 0)) (mul_comm ..)
  have j := congrArg (fun f => ∑' n, (f n)^2) i
  simp only [mul_pow, tsum_mul_left, t, s, mul_one] at j
  have l := h.uniqueness g ((sq_eq_sq₀ p.le q.le).mp j.symm)
  subst w
  rfl

/-! ## Lifting sequences -/

open Ultra

variable [Zoom]
variable {n : K} {x : Hy ℝ} {N : Hy ℕ}

/-- Round after clipping at zero. -/
def near (x : ℝ) := ⌊x + 1/2⌋₊

theorem Occ.read (hn : Occ n) : ∃ N : Hy ℕ, Reads n (↑N) := by
  obtain ⟨z,r⟩ := hn.1
  have h : Ev (0 ≤ z) :=
    (Reads.le_int_iff (by simpa using Reads.zero) r).mp hn.2
  exact ⟨z.toNat, r.congr (h.mono fun l => by exact_mod_cast (Int.toNat_of_nonneg l).symm)⟩

theorem near_eq (rx : Reads n x) (r : Reads n ↑N) : Ev (near x = N) := by
  have i := rx.add (Reads.real (1/2))
  have l := r.ev_lt i (by rw [map_div₀, map_one, map_ofNat]; karith)
  have u := i.ev_lt (r.add .one) (by rw [map_div₀, map_one, map_ofNat]; karith)
  refine (l.and u).mono fun h => ?_
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h.1.le)).mpr ⟨h.1.le,h.2⟩

def axis (v : ℕ → ℝ) (n : K) := K.of (v (near (rep n)))

def Grows (v : ℕ → ℝ) := ∃ C, ∀ n, |v n| ≤ n + C

omit [Zoom] in
theorem Decay.grows (h : Decay v) : Grows v := by
  obtain ⟨c,l⟩ := h.bounded
  exact ⟨c, fun n => (l n).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩

theorem axis_read (h : Grows v) (r : Reads n ↑N) :
    Reads (axis v n) (v N) := by
  obtain ⟨C,l⟩ := h
  have eq := (near_eq (Reads.rep n) r).mono (fun e => congrArg v e)
  have g : Moderate (v N) :=
    (r.add (Reads.real C)).moderate.of_bound
      (.of_abs_le (.of_forall ((l N).trans (le_abs_self _))))
  exact (g.congr (eq.mono fun e => e.symm)).reads.congr eq

theorem axis_nat (h : Grows v) (i : ℕ) : axis v i = K.real (v i) :=
  (axis_read h (N := i) (.natCast i)).uniq (Reads.real _)

theorem axis_zero (h : Grows v) : axis v 0 = K.real (v 0) := by simpa using axis_nat h 0

theorem axis_lifts (h : Grows v) (B) : LiftsOn (axis v) (row B).set := by
  refine ⟨fun x => v (near x), ?_⟩
  intro n hn x rx
  obtain ⟨N,r⟩ := (mem_row.mp hn).1.read
  exact (axis_read h r).congr ((near_eq rx r).mono fun e => congrArg v e.symm)

theorem read_succ (r : Reads n ↑N) :
    Reads (n+1) (↑(N+1)) := by simpa using (r.add .one)

theorem axis_price (h : Decay v) (hn : Occ n) (ne : axis v n ≠ 0) : Price 0 n := by
  obtain ⟨p,l⟩ := exists_low ne
  refine Price.close fun q hq => ?_
  by_contra u
  obtain ⟨j,hj⟩ := exists_nat_gt (p / -q)
  obtain ⟨C,c⟩ := h.moment j
  obtain ⟨N,r⟩ := hn.read
  have b := (((r.pow j).mul (axis_read h.grows r)).abs.le (Reads.real C) (.of_forall (c N)))
  have g := ((Price.real C).of_abs_le (b.trans (le_abs_self _))).le
    (((Low.of_not u).pow j).mul l)
  karith [g, (div_lt_iff₀ (neg_pos.mpr hq)).mp hj]

def spire : K := roof.floor + 1

theorem roof_spire : roof ≤ spire := roof.lt_floor_add_one.le

theorem occ_spire : Occ spire :=
  ⟨(IntK.floor _).add .one, (below (x := 0) .zero).le.trans roof_spire⟩

theorem axis_sum [Stage] (h : Decay v) :
    ∫ᶻ n, axis v n ∂row spire = K.real (∑' k, v k) := by
  let f i := ∑' k, v (k+i)
  have g : Decay f := h.tail
  have z : axis f (spire+1) = 0 := by
    by_contra u
    exact (below (axis_price g occ_spire.up u)).not_ge (roof_spire.trans (lt_add_one _).le)
  have t := gridBoxZ_telescope IntK.zero occ_spire.up.int occ_spire.up.nn
    ((axis_lifts g.grows _).neg)
  rw [add_sub_cancel_right, z, neg_zero, axis_zero g.grows, zero_sub, neg_neg] at t
  have e : f 0 = ∑' k, v k := by simp [f]
  rw [← e, ← t]
  refine integralZ_congr fun n hn => ?_
  obtain ⟨N,r⟩ := (mem_row.mp hn).1.read
  rw [neg_sub_neg]
  refine (axis_read h.grows r).uniq
    (((axis_read g.grows r).sub (axis_read g.grows (read_succ r))).congr (.of_forall ?_))
  intro
  have i := ((summable_nat_add_iff N).mpr h.summable).tsum_eq_zero_add
  simpa only [f, zero_add, add_right_comm _ 1 N, add_assoc, sub_eq_iff_eq_add] using i

section

variable [Stage]

theorem read_diag (hn : Occ n) (r : Reads n ↑N) : Reads (diag n) (rdiag N) := by
  have g : Grows rdiag := by
    refine ⟨0,fun k => ?_⟩
    rw [abs_of_nonneg (rdiag_mem k).1, add_zero]
    exact (rdiag_mem k).2
  have e : diag n = axis rdiag n := by
    have i := walk Occ.zero hn hn.nn (fun j => diag j - axis rdiag j)
      ((diag_lifts n).sub (axis_lifts g n)) ?_
    · rwa [diag_zero, axis_zero g, rdiag_zero, map_zero, sub_zero, sub_eq_zero] at i
    · intro j hj _ _
      obtain ⟨k,rk⟩ := hj.read
      have p := (add_pos_of_nonneg_of_pos hj.nn zero_lt_one).ne'
      have t := (axis_read g (read_succ rk)).uniq
        (((axis_read g rk).add ((Reads.one.div (.ofNat 2) (by norm_num)).div (rk.add .one) p)).congr
          (.of_forall (rdiag_succ _).symm))
      rw [diag_succ hj,t,add_sub_add_right_eq_sub]
  rw [e]
  exact axis_read g r

theorem read_hop (m : ℕ) (hn : Occ n) (r : Reads n ↑N) :
    Reads (hop (m+n) n) (link m N) := by
  have h := Occ.natCast m
  rw [hop_m h hn, ratio]
  exact ((r.add .one).sqrt.div (((Reads.natCast m).add r).add .one).sqrt
    (h.add hn).sqrt_up.ne').div (.ofNat 4) (by norm_num)

theorem hop_nat (m n : ℕ) : hop (m+n) n = K.real (link m n) :=
  (read_hop m (.natCast n) (N := n) (.natCast n)).uniq (Reads.real _)

end

/-! ## Exact eigenstates -/

namespace Poem

variable (a : Poem) {u : Orbital} {p q : K}

def term (n) := axis a.v n • Lag (a.m+n) n

def wave := oint (row spire) a.term

variable [Stage]

theorem term_clear : ∃ w, ClearOn w a.term (row spire).set := by
  obtain ⟨w,i,j,k⟩ := ((eventually_ge_atTop 0).and
    ((budget spire).and (Occ.natCast a.m).dial)).exists
  exact ⟨w,(clear_Lag ((LiftsOn.const _).add .id) .id i
    (fun _ h => k.add (dial_row j h)) (fun _ h => dial_row j h)).smul
    (axis_lifts a.song.decay.grows _)⟩

theorem soft : SoftZ a.wave :=
  let ⟨_,c⟩ := a.term_clear
  c.band_oint.softZ

theorem kip (hu : SoftZ u) :
    kip2 u a.wave = ∫ᶻ n, ↑(axis a.v n) * kip2 u (Lag (a.m+n) n) ∂row spire := by
  obtain ⟨_,c⟩ := a.term_clear
  exact (c.kip2_oint hu.lifts).trans (integralZ_congr fun _ _ => by
    rw [term, kip2_real_right, KC.smul_def])

theorem coeff (hp : Occ p) (hq : Occ q) :
    cf a.wave p q = if p = a.m+q then (axis a.v q : KC) else 0 := by
  rw [cf, a.kip (soft_Lag ..)]
  simp_rw [← cf.eq_def, cf_Lag hp hq]
  by_cases i : q ∈ (row spire).set
  · refine (gridBoxZ_eq_single i ?_).trans ?_
    · intro n _ ne; simp [Ne.symm ne]
    · by_cases e : p = a.m+q <;> simp [e]
  have z : axis a.v q = 0 := of_not_not fun h => i (mem_row.mpr
    ⟨hq,(below (axis_price a.song.decay hq h)).le.trans roof_spire⟩)
  rw [z, KC.ofK_zero, ite_self]
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  intro n hn
  simp [Ne.symm (ne_of_mem_of_not_mem hn i)]

theorem notes (hn : Occ n) : cf a.wave (a.m+n) n = axis a.v n := by
  rw [a.coeff ((Occ.natCast _).add hn) hn, ite_eq_left rfl]

theorem light : Light a.wave := by
  intro p q
  by_cases h : cf a.wave p q = 0
  · rw [h, map_zero]
  obtain ⟨hp,hq⟩ := valid_cf h
  rw [a.coeff hp hq]
  split <;> simp

theorem spin : Spin a.m a.wave := by
  intro p q h
  obtain ⟨hp,hq⟩ := valid_cf h
  exact sub_eq_iff_eq_add.mpr (by by_contra k; exact h (by rw [a.coeff hp hq, ite_eq_right k]))

theorem one : knorm2 a.wave = 1 := by
  apply (sq_eq_sq₀ (knorm2_nonneg _) zero_le_one).mp
  rw [← kip_re a.soft, a.kip a.soft, re_integralZ]
  refine (integralZ_congr ?_).trans ((axis_sum a.song.decay.sq).trans (by rw [a.norm, map_one, one_pow]))
  intro n hn
  have i := (mem_row.mp hn).1
  obtain ⟨N,r⟩ := i.read
  beta_reduce
  rw [← kip2_conj_symm, ← cf, a.notes i, KC.conj_ofK, ← KC.ofK_mul, KC.ofK_re, ← sq]
  exact ((axis_read a.song.decay.grows r).pow 2).uniq (axis_read a.song.decay.sq.grows r)

theorem zero :
    diag a.m * axis a.v 0 + hop a.m 0 * axis a.v 1 = K.real a.e * axis a.v 0 := by
  have h : hop a.m 0 = K.real (link a.m 0) := by simpa using hop_nat a.m 0
  rw [h, diag_nat, axis_zero a.song.decay.grows,
    show axis a.v 1 = K.real (a.v 1) by simpa using axis_nat a.song.decay.grows 1,
    ← map_mul, ← map_mul, ← map_add, a.song.zero, map_mul]

theorem step (hn : Occ n) :
    diag (a.m+(n+1)) * axis a.v (n+1) + hop (a.m+(n+1)) (n+1) * axis a.v (n+1+1)
      + hop (a.m+n) n * axis a.v n = K.real a.e * axis a.v (n+1) := by
  obtain ⟨N,r⟩ := hn.read
  have d := read_diag ((Occ.natCast a.m).add hn.up) (N := a.m+(N+1)) (by
    simpa only [Nat.cast_add] using (Reads.natCast a.m).add (read_succ r))
  have g := a.song.decay.grows
  have x := axis_read g (read_succ r)
  have y := (read_hop a.m hn.up (read_succ r)).mul (axis_read g (read_succ (read_succ r)))
  have z := (read_hop a.m hn r).mul (axis_read g r)
  exact ((((d.mul x).add y).add z).congr (.of_forall (a.song.step N))).uniq ((Reads.real _).mul x)

end Poem

theorem Spin.zero {u : Orbital} {m p q} (s : Spin m u) (h : p-q ≠ m) : cf u p q = 0 :=
  of_not_not fun ne => h (s _ _ ne)

variable [Stage]
variable {u : Orbital} {m : K}

theorem Spin.jac (s : Spin m u) (hu : SoftZ u) : Spin m (J u) := by
  intro p q ne
  by_contra h
  apply ne
  rw [cf_J hu, s.zero h, s.zero (by simpa), s.zero (by simpa), smul_zero, smul_zero, smul_zero,
    add_zero, add_zero]

theorem row_zero (hu : SoftZ u) (hm : Occ m) :
    cf (J u) m 0 = diag m • cf u m 0 + hop m 0 • cf u (m+1) 1 := by
  rw [cf_J hu, max_eq_left hm.nn, zero_add, cf_invalid (p := m-1) (fun h => by
    have t := h.2.nn; karith [t]), smul_zero, add_zero]

theorem row_step (hu : SoftZ u) (hm : Occ m) (n) :
    cf (J u) (m+(n+1)) (n+1) = diag (m+(n+1)) • cf u (m+(n+1)) (n+1)
      + hop (m+(n+1)) (n+1) • cf u (m+(n+1+1)) (n+1+1) + hop (m+n) n • cf u (m+n) n := by
  rw [cf_J hu, max_eq_left (le_add_of_nonneg_left hm.nn),
    show m+(n+1)-1 = m+n by karith, add_sub_cancel_right, add_assoc m (n+1)]

namespace Poem

variable (a : Poem)

theorem eigen : J a.wave = K.real a.e • a.wave := by
  refine cf_ext (soft_J a.soft) (soft_real _ a.soft) fun p q _ hq => ?_
  rw [cf_real]
  by_cases l : p = a.m + q
  · subst p
    rw [a.notes hq]
    have hm := Occ.natCast a.m
    rcases eq_or_ne q 0 with rfl|ne
    · rw [add_zero, row_zero a.soft hm, show cf a.wave a.m 0 = (axis a.v 0 : KC) by
        simpa using a.notes .zero, a.notes .one]
      simpa only [KC.ofK_add, KC.ofK_mul, KC.smul_def] using congrArg KC.ofK a.zero
    obtain ⟨n,hn,rfl⟩ : ∃ n, Occ n ∧ q = n+1 := ⟨_,hq.down ne,(sub_add_cancel q 1).symm⟩
    rw [row_step a.soft hm, a.notes hq, a.notes hq.up, a.notes hn]
    simpa only [KC.ofK_add, KC.ofK_mul, KC.smul_def] using congrArg KC.ofK (a.step hn)
  · have i := mt sub_eq_iff_eq_add.mp l
    rw [a.spin.zero i, (a.spin.jac a.soft).zero i, smul_zero]

theorem regular : Regular a.wave :=
  Regular.of_eigen a.soft (KBound.real _) (by rw [a.one]) a.eigen

end Poem

end

section
open scoped KArith.Vector
open Pack ZoomCalc
open scoped ComplexConjugate Stage

/-! ## Sector basis -/

structure Spoke extends Poem where
  odd : Bool
  radial : m = 0 → odd = false

theorem Spoke.ext {s t : Spoke} (hm : s.m = t.m) (he : s.e = t.e) (ho : s.odd = t.odd) :
    s = t := by
  have i := Poem.ext hm he
  cases s; cases t; cases i; cases ho; rfl

def Poem.plus (a : Poem) : Spoke := ⟨a,false,fun _ => rfl⟩
def Poem.minus (a : Poem) (h : a.m ≠ 0) : Spoke := ⟨a,true,fun z => (h z).elim⟩

variable [Zoom]

def sign (o : Bool) : K := if o then -1 else 1

@[simp] theorem sign_false : sign false = 1 := rfl
@[simp] theorem sign_true : sign true = -1 := rfl

theorem sign_inj : Function.Injective sign := by
  intro x y
  cases x <;> cases y <;> norm_num

def Parity (o : Bool) (u : Orbital) : Prop := M u = sign o • u

def Sector (m : ℕ) (u : Orbital) : Prop := ∀ p q, cf u p q ≠ 0 → |p-q| = m

def halfAmp : K := K.sqrt (1/2)

theorem halfAmp_pos : 0 < halfAmp := K.sqrt_pos.mpr (by norm_num)
theorem halfAmp_sq : halfAmp^2 = 1/2 := K.sq_sqrt (by norm_num)

def duo (o : Bool) (u : Orbital) :=
  halfAmp • (u + sign o • M u)

def Spoke.state (s : Spoke) :=
  if s.m = 0 then s.wave else duo s.odd s.wave

theorem M_add (u v) : M (u+v) = M u + M v := rfl
theorem M_real (c : K) (u) : M (c • u) = c • M u := rfl

variable {u v : Orbital} {o o' : Bool} {m n : ℕ}

theorem parity_duo (o u) : Parity o (duo o u) := by
  rw [Parity, duo, M_real, M_add, M_real, M_M, smul_comm (sign o) halfAmp, smul_add (sign o)]
  have h : sign o • sign o • M u = M u := by cases o <;> simp
  rw [h,add_comm]

theorem soft_duo (o) (hu : SoftZ u) : SoftZ (duo o u) :=
  soft_real _ (soft_add hu (soft_real _ (soft_M hu)))

theorem both_spin (h : Spin m u) : Sector m u :=
  fun p q ne => by rw [h p q ne, abs_of_nonneg (Nat.cast_nonneg _)]

variable [Stage]

theorem kip_M (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (M u) (M v) = kip2 u v :=
  kip_pull orth_mirror hu hv

theorem kip_M_left (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (M u) v = kip2 u (M v) := by
  simpa only [M_M] using kip_M hu (soft_M hv)

theorem cf_duo (o) (hu : SoftZ u) (p q) :
    cf (duo o u) p q = halfAmp • (cf u p q + sign o • cf u q p) := by
  rw [duo, cf_real, cf_add, cf_real, cf_M hu]

theorem duo_sector (o) (hu : SoftZ u) (s : Sector m u) :
    Sector m (duo o u) := by
  intro p q h
  by_contra i
  have a : cf u p q = 0 := of_not_not (mt (s _ _) i)
  have b : cf u q p = 0 := of_not_not (mt (s _ _) (by rwa [abs_sub_comm]))
  exact h (by rw [cf_duo _ hu, a,b, smul_zero, add_zero, smul_zero])

theorem radial_M (s : Spin 0 u) (hu : SoftZ u) : M u = u := by
  refine cf_ext (soft_M hu) hu fun p q _ _ => ?_
  rw [cf_M hu]
  by_cases i : p = q
  · rw [i]
  rw [s.zero (sub_ne_zero.mpr (Ne.symm i)), s.zero (sub_ne_zero.mpr i)]

theorem overlap (hu : SoftZ u) (hv : SoftZ v) (ne : kip2 u v ≠ 0) :
    ∃ p q, cf u p q ≠ 0 ∧ cf v p q ≠ 0 := by
  obtain ⟨B,h⟩ := (eventually_fits hv).exists
  rw [parseval hu hv h] at ne
  by_contra! e
  refine ne ((integralZ_congr ?_).trans (integralZ_zero _))
  intro x _
  beta_reduce
  rcases eq_or_ne (cf u x.1 x.2) 0 with a|a
  · rw [a,map_zero,zero_mul]
  · rw [e _ _ a,mul_zero]

theorem Sector.eq (s : Sector m u) (t : Sector n v) (hu : SoftZ u) (hv : SoftZ v)
    (ne : kip2 u v ≠ 0) : m = n :=
  let ⟨p,q,i,j⟩ := overlap hu hv ne
  Nat.cast_injective ((s p q i).symm.trans (t p q j))

theorem Parity.eq (s : Parity o u) (t : Parity o' v) (hu : SoftZ u) (hv : SoftZ v)
    (ne : kip2 u v ≠ 0) : o = o' := by
  have e := kip_M_left hu hv
  rw [s,t,kip2_real_left,kip2_real_right] at e
  exact sign_inj (smul_left_injective K ne e)

omit [Stage] in
theorem Jac.eigen_eq {L} (h : Jac L) {d e : K} (hu : SoftZ u) (hv : SoftZ v)
    (s : L u = d • u) (t : L v = e • v) (ne : kip2 u v ≠ 0) : d = e := by
  have i := h.adj hu hv
  rw [s,t,kip2_real_left,kip2_real_right] at i
  exact smul_left_injective K ne i

theorem kip_duo (o) (hu : SoftZ u) (or : kip2 u (M u) = 0) :
    kip2 (duo o u) (duo o u) = kip2 u u := by
  have e (z : KC) : sign o • sign o • z = z := by cases o <;> simp
  rw [duo, kip2_real_left, kip2_real_right]
  simp only [kip2_real_left, kip2_real_right, kip2_add_left, kip2_add_right]
  rw [kip_M hu hu, kip_M_left hu hu, or]
  simp only [smul_zero, add_zero, zero_add, e]
  rw [← mul_smul, ← sq, halfAmp_sq]
  kmodule K

theorem kip_unit (hu : SoftZ u) : kip2 u u = 1 ↔ knorm2 u = 1 := by
  rw [hu.integrableZ.kip2_self, ← KC.ofK_one, KC.ofK_inj,
    sq_eq_one_iff]
  exact or_iff_left (ne_of_gt ((neg_lt_zero.mpr zero_lt_one).trans_le (knorm2_nonneg _)))

namespace Spoke

variable (s : Spoke)

theorem soft : SoftZ s.state := by
  unfold state
  split
  · exact s.toPoem.soft
  · exact soft_duo _ s.toPoem.soft

theorem sector : Sector s.m s.state := by
  have i := both_spin s.toPoem.spin
  unfold state
  split
  · exact i
  · exact duo_sector _ s.toPoem.soft i

theorem light : Light s.state := by
  have g := s.toPoem.light
  unfold state
  split
  · exact g
  intro p q
  rw [cf_duo _ s.toPoem.soft]
  simp only [KC.smul_def, map_mul, KC.conj_ofK, map_add, g p q, g q p]

theorem parity : Parity s.odd s.state := by
  unfold state
  split
  · next z =>
      have h := s.toPoem.spin
      rw [z,Nat.cast_zero] at h
      rw [Parity,radial_M h s.toPoem.soft,s.radial z,sign_false, one_smul]
  · exact parity_duo ..

theorem eigen : J s.state = K.real s.e • s.state := by
  have h := s.toPoem.soft
  unfold state
  split
  · exact s.toPoem.eigen
  rw [duo, jac_J.map_real (soft_add h (soft_real _ (soft_M h))),
    jac_J.map_add h (soft_real _ (soft_M h)), jac_J.map_real (soft_M h),
    J_M h, s.toPoem.eigen, M_real]
  kmodule K

theorem unit : kip2 s.state s.state = 1 := by
  have h := s.toPoem.soft
  have i := (kip_unit h).mpr s.toPoem.one
  unfold state
  split
  · exact i
  next z =>
    refine (kip_duo _ h ?_).trans i
    by_contra ne
    obtain ⟨p,q,v,w⟩ := overlap h (soft_M h) ne
    exact z (Nat.cast_eq_zero (R := K) |>.mp (by
      karith [s.toPoem.spin _ _ v, s.toPoem.spin.M h p q w]))

theorem one : knorm2 s.state = 1 := (kip_unit s.soft).mp s.unit

theorem regular : Regular s.state :=
  Regular.of_eigen s.soft (KBound.real _) (by rw [s.one]) s.eigen

theorem orth (t : Spoke) (ne : s ≠ t) : kip2 s.state t.state = 0 := by
  by_contra h
  exact ne (ext (s.sector.eq t.sector s.soft t.soft h)
    (K.real_strictMono.injective (jac_J.eigen_eq s.soft t.soft s.eigen t.eigen h))
    (s.parity.eq t.parity s.soft t.soft h))

end Spoke

end

section
open Pack ZoomCalc
open scoped ComplexConjugate Stage

/-! ## Finite sums -/

variable [Zoom]
variable {u v : Orbital} {p q : K}

section
variable {α : Type} (s : Finset α) (f : α → Orbital)

theorem cf_sum (p q) :
    cf (∑ i ∈ s, f i) p q = ∑ i ∈ s, cf (f i) p q :=
  kip2_sum_right ..

theorem soft_sum (h : ∀ i ∈ s, SoftZ (f i)) :
    SoftZ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact soft_add (h i (Finset.mem_insert_self ..))
      (ih fun _ l => h _ (Finset.mem_insert_of_mem l))

end

abbrev Grid := ℕ × ℕ

def loc (x : Grid) : K × K := (x.1,x.2)

theorem loc_inj : Function.Injective loc := by
  rintro ⟨_,_⟩ ⟨_,_⟩; simp [loc]

def finiteWave (s : Finset Grid) (c : Grid → KC) :=
  ∑ x ∈ s, c x • Lag x.1 x.2

variable {s : Finset Grid}

theorem kip_finite (u : Orbital) (c) :
    kip2 u (finiteWave s c) = ∑ x ∈ s, conj (cf u x.1 x.2) * c x := by
  simp only [finiteWave, kip2_sum_right, kip2_smul_right, cf, kip2_conj_symm]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

def Holds (s : Finset Grid) (u : Orbital) : Prop :=
  ∀ p q, cf u p q ≠ 0 → ∃ x ∈ s, loc x = (p,q)

section

variable [Stage]

theorem soft_finite (s c) : SoftZ (finiteWave s c) :=
  soft_sum _ _ (fun _ _ => soft_smul _ (soft_Lag ..))

theorem cf_finite (c) {x} (h : x ∈ s) :
    cf (finiteWave s c) x.1 x.2 = c x := by
  rw [finiteWave,cf_sum]
  simp_rw [cf_smul, cf_Lag (.natCast _) (.natCast _)]
  rw [Finset.sum_eq_single_of_mem _ h, ite_eq_left ⟨rfl,rfl⟩,mul_one]
  intro y _ ne
  rw [ite_eq_right (fun i => ne (loc_inj (Prod.ext i.1.symm i.2.symm))),mul_zero]

theorem holds_finite (s c) : Holds s (finiteWave s c) := by
  intro p q ne
  obtain ⟨hp,hq⟩ := valid_cf ne
  rw [finiteWave, cf_sum] at ne
  obtain ⟨x,hx,i⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  rw [cf_smul, cf_Lag hp hq] at i
  split at i
  · next h => exact ⟨x,hx,Prod.ext h.1.symm h.2.symm⟩
  · exact (i (mul_zero _)).elim

theorem Holds.ext (a : Holds s u) (b : Holds s v) (hu : SoftZ u) (hv : SoftZ v)
    (h : ∀ x ∈ s, cf u x.1 x.2 = cf v x.1 x.2) : u = v := by
  refine cf_ext hu hv fun p q _ _ => ?_
  by_cases i : ∃ x ∈ s, loc x = (p,q)
  · obtain ⟨x,hx,e⟩ := i
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact h _ hx
  · rw [show cf u p q = 0 from of_not_not (mt (a p q) i),
      show cf v p q = 0 from of_not_not (mt (b p q) i)]

theorem Holds.expansion (a : Holds s u) (hu : SoftZ u) :
    finiteWave s (fun x => cf u x.1 x.2) = u :=
  (holds_finite _ _).ext a (soft_finite ..) hu fun _ hx => cf_finite _ hx

theorem Holds.kip (a : Holds s v) (hv : SoftZ v) (u) :
    kip2 u v = ∑ x ∈ s, conj (cf u x.1 x.2) * cf v x.1 x.2 :=
  (congrArg _ (a.expansion hv).symm).trans (kip_finite ..)

end

def tile (n : ℕ) := (Finset.range n) ×ˢ (Finset.range n)

omit [Zoom] in
theorem tile_card (n) : (tile n).card = n^2 := by simp [tile, pow_two]

omit [Zoom] in
theorem tile_mem {x} {n} : x ∈ tile n ↔ max x.1 x.2 < n := by simp [tile]

theorem Occ.standard (hp : Occ p) (h : Limited p) : ∃ n : ℕ, p = n := by
  obtain ⟨i,rfl⟩ := h.exists_int hp.int
  have z : 0 ≤ i := by exact_mod_cast hp.nn
  exact ⟨i.toNat, by exact_mod_cast (Int.toNat_of_nonneg z).symm⟩

theorem tile_cover {n : ℕ} (hp : Occ p) (hq : Occ q) (h : max p q < n) :
    ∃ x ∈ tile n, loc x = (p,q) := by
  obtain ⟨i,j⟩ := max_lt_iff.mp h
  have l : Limited (n : K) := (Shadows.natCast n).limited
  obtain ⟨a,rfl⟩ := hp.standard (l.of_le hp.nn i.le)
  obtain ⟨b,rfl⟩ := hq.standard (l.of_le hq.nn j.le)
  exact ⟨(a,b),tile_mem.mpr (max_lt (Nat.cast_lt.mp i) (Nat.cast_lt.mp j)),rfl⟩

theorem finite_gal [Stage] {n : ℕ} (h : Gal n u) : Holds (tile (n+1)) u := by
  intro p q ne
  obtain ⟨hp,hq⟩ := valid_cf ne
  refine tile_cover hp hq ((max_le (le_add_of_nonneg_right hq.nn)
    (le_add_of_nonneg_left hp.nn)).trans_lt ?_)
  exact ((gal_cf h.soft).mp h _ _ ne).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))

/-! ## No loss at infinity -/

theorem limited_iff {x : K} : Limited x ↔ x ≲ₖ 1 := by
  rw [kbound_one_iff]
  exact ⟨fun h => let ⟨_,g⟩ := h.bound; ⟨_,g.le⟩, fun ⟨_,g⟩ => .of_bound g⟩

variable [Stage]

theorem Regular.coeff (hu : Regular u) (p q) : Limited (cf u p q) :=
  limited_norm_iff.mp ((limited_iff.mpr hu.norm).of_le (KC.abs_nonneg _) (cf_bound hu.soft p q))

theorem shadow_kip (hu : Regular u) (hv : Regular v)
    (h : ∀ p q : ℕ, Shadows (conj (cf u p q) * cf v p q).re 0) :
    Shadows (kip2 u v).re 0 := by
  obtain ⟨r,rh⟩ := limited_norm_iff.mp (limited_iff.mpr (hu.kip hv))
  obtain ⟨b,bh⟩ := limited_iff.mpr (hu.norm.mul_left (hv.sob 2))
  suffices z : r.re = 0 by exact z ▸ rh.re
  by_contra ne
  obtain ⟨n,l⟩ := exists_nat_gt (b / |r.re|)
  have g := Gal.kProj (n:K) hv.soft
  have low : Shadows (kip2 u (kProj n v)).re 0 := by
    rw [(finite_gal g).kip g.soft, KC.re_sum]
    refine (show (∑ _ ∈ tile (n+1), (0:ℝ)) = 0 by simp) ▸ Shadows.sum ?_
    intro x _
    rw [cf_proj hv.soft]
    split
    · exact h ..
    · simp only [mul_zero, KC.zero_re]
      exact .zero
  have w := soft_sub hv.soft g.soft
  have t : Shadows (kip2 u (v - kProj n v)).re r.re := by
    rw [kip2_sub_right,KC.sub_re]
    simpa using rh.re.sub low
  apply not_le.mpr ((div_lt_iff₀ (abs_pos.mpr ne)).mp l)
  refine ((Shadows.natCast n).mul t.abs).le bh ?_
  refine (mul_le_mul_of_nonneg_left (kip_abs hu.soft w) (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (knorm2_nonneg _)
  have k := sob_tail hv.soft 0 2 n
  rw [sob_zero w, K.sq_sqrt (by positivity)] at k
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (knorm2_nonneg _)).trans k

theorem seen (hu : Regular u) (un : knorm2 u = 1) :
    ∃ p q : ℕ, ¬Shadows (cf u p q) 0 := by
  by_contra! z
  have t := shadow_kip hu hu (fun p q => by
    simpa using ((z p q).conj.mul (z p q)).re)
  rw [kip_re hu.soft,un,one_pow] at t
  exact zero_ne_one (t.uniq .one)

/-! ## The extraction argument -/

def Silent (r : ℝ) (u : Orbital) : Prop :=
  ∀ s : Spoke, s.e = r → kip2 s.state u = 0

namespace Silent

variable {r : ℝ}

omit [Stage] in
theorem smul (s : Silent r u) (c : KC) : Silent r (c • u) :=
  fun t e => by rw [kip2_smul_right, s t e, mul_zero]

theorem mirror (s : Silent r u) (hu : SoftZ u) : Silent r (M u) := by
  intro t e
  rw [← kip_M_left t.soft hu, t.parity, kip2_real_left,s t e,smul_zero]

omit [Stage] in
theorem poem (s : Silent r u) (a : Poem) (e : a.e = r) :
    kip2 a.wave u = 0 := by
  have p := s a.plus e
  by_cases z : a.m = 0
  · simpa only [Spoke.state,Poem.plus,z, ite_true] using p
  have m := s (a.minus z) e
  simp only [Spoke.state, Poem.plus, Poem.minus, z, ite_false, duo, sign_false, sign_true,
    neg_smul, one_smul, kip2_real_left, kip2_add_left, kip2_neg_left] at p m
  have i := (smul_eq_zero_iff_right halfAmp_pos.ne').mp p
  have j := (smul_eq_zero_iff_right halfAmp_pos.ne').mp m
  karith [i,j]

theorem listen {d : K} (ds : Shadows d r)
    (s : Silent r u) (hu : Regular u) (h : J u = d • u)
    (m i : ℕ) : Shadows (cf u (m+(i:K)) i).re 0 := by
  choose f sh using show ∀ n : ℕ, Limited (cf u (m+(n:K)) n).re from fun n =>
    (limited_complex_iff.mp (hu.coeff ..)).1
  have shJ (n : ℕ) : Shadows (cf (J u) (m+(n:K)) n).re (r * f n) := by
    rw [h, cf_real, KC.smul_re]
    exact ds.mul (sh n)
  have g : Song m r f := by
    refine ⟨?_,?_,?_⟩
    · obtain ⟨c,l⟩ := limited_iff.mpr hu.norm
      exact ⟨c, fun n => (sh n).abs.le l
        ((KC.abs_re_le_abs _).trans (cf_bound hu.soft ..))⟩
    · apply Shadows.uniq _ (shJ 0)
      rw [Nat.cast_zero, add_zero,row_zero hu.soft (.natCast m), KC.add_re,
        KC.smul_re, KC.smul_re, diag_nat, show hop m 0 = K.real (link m 0) by simpa using hop_nat m 0]
      exact ((Shadows.real _).mul (by simpa using sh 0)).add
        ((Shadows.real _).mul (by simpa using sh 1))
    · intro n
      apply Shadows.uniq _ (shJ (n+1))
      rw [Nat.cast_succ,row_step hu.soft (.natCast m),KC.add_re, KC.add_re,
        KC.smul_re, KC.smul_re, KC.smul_re, hop_nat m n,
        ← Nat.cast_succ,hop_nat m (n+1), ← Nat.cast_succ]
      have dg : diag (m+((n+1:ℕ):K)) = K.real (rdiag (m+(n+1))) := by
        rw [← Nat.cast_add, diag_nat]
      rw [dg]
      exact (((Shadows.real _).mul (sh _)).add ((Shadows.real _).mul (sh _))).add
        ((Shadows.real _).mul (sh _))
  by_cases z : f i = 0
  · rw [← z]; exact sh i
  obtain ⟨a,ma,e,c,hc,l⟩ := g.normalize z
  subst m
  have t := shadow_kip a.regular (hu.sub (a.regular.real (KBound.real c))) ?_
  · rw [kip2_sub_right, kip2_real_right, s.poem a e, zero_sub, KC.neg_re,
      KC.smul_re, kip_re a.soft, a.one, one_pow, mul_one] at t
    exact (hc (neg_eq_zero.mp ((Shadows.real _).neg.uniq t))).elim
  intro p q
  rw [cf_sub, cf_real,a.coeff (.natCast p) (.natCast q)]
  split
  · next eq =>
      rw [eq,axis_nat a.song.decay.grows, KC.conj_ofK, ← KC.smul_def,
        KC.smul_re,KC.sub_re,KC.smul_re,KC.ofK_re]
      have j := sh q
      rw [l q] at j
      simpa only [sub_self,mul_zero] using
        (Shadows.real (a.v q)).mul (j.sub ((Shadows.real c).mul (Shadows.real (a.v q))))
  · rw [map_zero,zero_mul,KC.zero_re]
    exact .zero

theorem listen_both {d : K} (ds : Shadows d r)
    (s : Silent r u) (hu : Regular u) (h : J u = d • u)
    {p q : ℕ} (l : q ≤ p) : Shadows (cf u p q) 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [Nat.cast_add,shadows_complex_iff]
  refine ⟨s.listen ds hu h m q,?_⟩
  have i := (s.smul (-KC.I)).listen ds (hu.smul (by rw [KC.abs_neg, KC.abs_I]))
    (by rw [jac_J.map_smul hu.soft,h,smul_comm]) m q
  rw [cf_smul] at i
  simpa using i

end Silent

theorem Regular.mirror (hu : Regular u) : Regular (M u) :=
  ⟨soft_M hu.soft, fun j => by
    rw [M, oPull, Function.comp_def, sob_orth hu.soft orth_mirror]
    exact hu.sob _⟩

/-- Extraction. Exact on K soft states! -/
theorem extract {d : K} {r : ℝ} (ds : Shadows d r)
    (hu : Regular u) (un : knorm2 u = 1) (h : J u = d • u) :
    ∃ s : Spoke, s.e = r ∧ kip2 s.state u ≠ 0 := by
  by_contra! z
  have a : Silent r u := z
  obtain ⟨p,q,n⟩ := seen hu un
  apply n
  rcases le_total q p with i|i
  · exact a.listen_both ds hu h i
  · rw [← cf_M hu.soft]
    exact (a.mirror hu.soft).listen_both ds hu.mirror (by rw [J_M hu.soft,h,M_real]) i

end

/-!
# Secular gap principle

After deleting finitely many low states, a quadratic form estimate on
the entire soft space. The low states are counted, not generated —
there is no hypothesis that a matrix truncated to any *standard*
number of modes gives the correct count.

Argument: if the estimate fails, take a high Galerkin cutoff and
find an exact compressed negative eigenvector of a shifted operator.
It is orthogonal to all deleted states; thus an eigenvector of
the unshifted compression. By ellipticity the compression is immaterial,
and by extraction this vector must be seen by one of the secular lines.
This contradiction establishes the estimate.

We include resolvent gaps, and existence of solutions at resonance.
-/

section
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open scoped Stage
open Classical

abbrev Deck := Finset Spoke

def Spoke.E (s : Spoke) := K.real s.e

theorem Spoke.limited (s : Spoke) : Limited s.E := (Shadows.real _).limited

def stack (d : Deck) (c : Spoke → KC) := ∑ s ∈ d, c s • s.state

def cue (u : Orbital) (s : Spoke) := kip2 s.state u

def away (d : Deck) (u : Orbital) := u - stack d (cue u)

def Off (d : Deck) (u : Orbital) : Prop := ∀ s ∈ d, cue u s = 0

variable {u v : Orbital} {d : Deck} {s : Spoke} {B : K}

theorem kip_stack (u) (d c) :
    kip2 u (stack d c) = ∑ s ∈ d, conj (cue u s) * c s := by
  rw [stack, kip2_sum_right]
  exact Finset.sum_congr rfl fun s _ => by
    rw [kip2_smul_right,cue,kip2_conj_symm,mul_comm]

theorem kip_stack_left (u) (d c) :
    kip2 (stack d c) u = ∑ s ∈ d, conj (c s) * cue u s := by
  rw [stack,kip2_sum_left]
  exact Finset.sum_congr rfl fun _ _ => kip2_smul_left ..

theorem stack_zero {c} (h : ∀ s ∈ d, c s = 0) : stack d c = 0 :=
  Finset.sum_eq_zero fun s hs => by rw [h s hs, zero_smul]

theorem cue_real (c : K) (u s) : cue (c • u) s = c • cue u s :=
  kip2_real_right ..

theorem cue_sub (u v s) : cue (u-v) s = cue u s - cue v s :=
  kip2_sub_right ..

section
variable {α : Type} {t : Finset α} {f : α → Orbital}

theorem gal_sum (h : ∀ i ∈ t, Gal B (f i)) : Gal B (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Gal.zero _
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ g => h _ (Finset.mem_insert_of_mem g))

theorem regular_sum [Stage] (h : ∀ i ∈ t, Regular (f i)) : Regular (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Regular.zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ g => h _ (Finset.mem_insert_of_mem g))
end

variable [Stage]

theorem soft_stack (d c) : SoftZ (stack d c) :=
  soft_sum _ _ fun s _ => soft_smul _ s.soft

theorem gal_stack (l : roof ≤ B) (d c) : Gal B (stack d c) :=
  gal_sum fun s _ => (s.regular.gal l).smul _

theorem regular_stack {c} (h : ∀ s ∈ d, (c s : KC).abs ≲ₖ 1) : Regular (stack d c) :=
  regular_sum fun s m => s.regular.smul (h s m)

theorem cue_stack (d c s) :
    cue (stack d c) s = if s ∈ d then c s else 0 := by
  rw [cue,kip_stack]
  have z (t) (n : t ≠ s) : conj (cue s.state t) * c t = 0 := by
    rw [cue,t.orth s n,map_zero,zero_mul]
  split
  · next h =>
      rw [Finset.sum_eq_single_of_mem _ h (fun _ _ => z _),cue,s.unit,map_one,one_mul]
  · next h => exact Finset.sum_eq_zero fun _ m => z _ (ne_of_mem_of_not_mem m h)

theorem soft_away (d) (hu : SoftZ u) : SoftZ (away d u) :=
  soft_sub hu (soft_stack ..)

theorem gal_away (l : roof ≤ B) (d) (hu : Gal B u) : Gal B (away d u) :=
  hu.sub (gal_stack l ..)

theorem Regular.cue (hu : Regular u) (s : Spoke) : (Point.cue u s).abs ≲ₖ 1 :=
  s.regular.kip hu

theorem regular_away (d) (hu : Regular u) : Regular (away d u) :=
  hu.sub (regular_stack fun s _ => hu.cue s)

theorem cue_away (d u s) :
    cue (away d u) s = if s ∈ d then 0 else cue u s := by
  rw [away,cue_sub,cue_stack]; split
  · exact sub_self _
  · exact sub_zero _

theorem off (d u) : Off d (away d u) :=
  fun _ m => by rw [cue_away,ite_eq_left m]

omit [Stage] in
theorem kip_off (h : Off d u) (v) : kip2 u (away d v) = kip2 u v := by
  rw [away,kip2_sub_right,kip_stack,
    Finset.sum_eq_zero (fun _ m => by rw [h _ m, map_zero,zero_mul]),sub_zero]

theorem kip_away (d u v) :
    kip2 (away d u) (away d v) = kip2 u v - ∑ s ∈ d, conj (cue u s) * cue v s := by
  rw [kip_off (off _ _),away,kip2_sub_left,kip_stack_left]

theorem norm_split (d) (hu : SoftZ u) :
    knorm2 u ^ 2 = knorm2 (away d u)^2 + ∑ s ∈ d, (cue u s).abs ^ 2 := by
  rw [← kip_re (soft_away d hu), kip_away, KC.sub_re, kip_re hu, KC.re_sum]
  simp only [conj_prod,sub_add_cancel]

theorem away_bound (d) (hu : SoftZ u) : knorm2 (away d u) ≤ knorm2 u := by
  apply le_of_sq_le_sq _ (knorm2_nonneg _)
  rw [norm_split d hu]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem spoke_residual (e) (s : Spoke) :
    residual e s.state = (s.E-e) • s.state := by
  rw [residual,s.eigen,sub_smul,Spoke.E]

theorem cue_residual (e) (hu : SoftZ u) (s : Spoke) :
    cue (residual e u) s = (s.E-e) • cue u s := by
  rw [cue, ← adj_residual e s.soft hu, spoke_residual, kip2_real_left,cue]

theorem residual_stack (e d c) :
    residual e (stack d c) = stack d (fun s => (s.E-e) • c s) := by
  refine KIPTheory.kip2_ext (soft_residual e (soft_stack ..)) (soft_stack ..) fun v hv => ?_
  rw [← adj_residual e hv (soft_stack ..), kip_stack,kip_stack]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cue_residual e hv, KC.smul_def,map_mul,KC.conj_ofK,mul_comm,KC.smul_def]; karith

theorem residual_away (e d) (hu : SoftZ u) :
    residual e (away d u) = away d (residual e u) := by
  have i : cue (residual e u) = _ := funext (cue_residual e hu)
  rw [away, (jac_residual e).map_sub hu (soft_stack ..), residual_stack, away,i]

theorem cue_proj (l : roof ≤ B) (hu : SoftZ u) : cue (kProj B u) = cue u :=
  funext fun s => kip_gal (s.regular.gal l) hu

theorem proj_away (l : roof ≤ B) (d) (hu : SoftZ u) :
    kProj B (away d u) = away d (kProj B u) := by
  rw [away, ←galMap_apply, map_sub, galMap_apply, galMap_apply, (gal_stack l ..).proj,
    away,cue_proj l hu]

theorem split_bill (d e) (hu : SoftZ u) :
    (kip2 u (away d (residual e u))).re =
      bill u - e * knorm2 u ^ 2 - ∑ s ∈ d, (s.E-e)*(cue u s).abs^2 := by
  rw [away,kip2_sub_right,KC.sub_re, kip_residual e hu,kip_stack,KC.re_sum]
  simp only [cue_residual e hu, conj_prod_smul,conj_prod]

theorem stack_bill (d c e) :
    (kip2 (stack d c) (residual e (stack d c))).re =
      ∑ s ∈ d, (s.E-e)*(c s).abs^2 := by
  rw [kip_stack_left,KC.re_sum]
  refine Finset.sum_congr rfl fun s m => ?_
  rw [cue_residual _ (soft_stack ..),cue_stack, ite_eq_left m,conj_prod_smul,conj_prod]

/-! ## Counting -/

def RangeAbove (e : K) (n : ℕ) : Prop :=
  ∀ u, SoftZ u → u ≠ 0 → (∀ p q, cf u p q ≠ 0 → (n:K) ≤ max p q) →
    e * knorm2 u ^ 2 < bill u

variable {e : K} {n : ℕ}

theorem RangeAbove.count (h : RangeAbove e n) (l : ∀ s ∈ d, s.E ≤ e) :
    d.card ≤ n^2 := by
  have a : LinearIndepOn KC
      (fun s : Spoke => fun x : tile n => cf s.state x.val.1 x.val.2) (d : Set Spoke) := by
    rw [linearIndepOn_finset_iff]
    intro c z s m
    by_contra ne
    have soft := soft_stack d c
    have pos : 0 < (kip2 (stack d c) (residual e (stack d c))).re := by
      rw [kip_residual _ soft]
      refine sub_pos.mpr (h _ soft ?_ ?_)
      · have i := cue_stack d c s
        rw [ite_eq_left m] at i
        exact fun g => ne (by rw [← i,g,cue,kip2_zero_right])
      intro p q nz
      obtain ⟨hp,hq⟩ := valid_cf nz
      by_contra! lt
      obtain ⟨x,hx,k⟩ := tile_cover hp hq lt
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
      apply nz
      simpa only [stack, cf_sum,cf_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
        congrFun z ⟨x,hx⟩
    rw [stack_bill] at pos
    exact pos.not_ge (Finset.sum_nonpos fun s m =>
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (l s m)) (sq_nonneg _))
  simpa [Module.finrank_pi,tile_card] using a.fintype_card_le_finrank

theorem range_exists (he : Limited e) : ∃ n, RangeAbove e n := by
  obtain ⟨n,l⟩ := diag_large (limited_iff.mp (he.add Limited.one))
  refine ⟨n, fun u hu ne k => lt_of_lt_of_le ?_ (bill_diag hu
    (fun p q nz => diag_mono (.natCast n) ((valid_cf nz).1.max (valid_cf nz).2) (k _ _ nz)))⟩
  exact mul_lt_mul_of_pos_right (by karith [l]) (pow_pos (hu.integrableZ.knorm2_pos.mpr ne) _)

theorem range_half : RangeAbove 0.49 2 := fun u hu ne k =>
  (mul_lt_mul_of_pos_right (show (0.49 : K) < 0.491 by karith)
    (pow_pos (hu.integrableZ.knorm2_pos.mpr ne) 2)).trans_le
      (Charge.count hu (by simpa using k))

theorem finite (he : Limited e) : Set.Finite {s : Spoke | s.E ≤ e} := by
  by_contra i
  obtain ⟨n,h⟩ := range_exists he
  obtain ⟨d,f,g⟩ := Set.Infinite.exists_subset_card_eq i (n^2+1)
  exact not_le_of_gt (g.symm ▸ Nat.lt_succ_self _) (h.count (d := d) (fun _ m => f m))

/-- All spokes at or below a threshold (used at limited thresholds). -/
def deck (e : K) : Deck :=
  if g : Set.Finite {s : Spoke | s.E ≤ e} then g.toFinset else ∅

theorem deck_mem (he : Limited e) : s ∈ deck e ↔ s.E ≤ e := by
  rw [deck,dite_eq_left (finite he), Set.Finite.mem_toFinset, Set.mem_ofPred]

/-! ## Finite-rank shift -/

omit [Stage] in
theorem away_adj (d u v) : kip2 (away d u) v = kip2 u (away d v) := by
  rw [away, away, kip2_sub_left, kip2_sub_right, kip_stack_left, kip_stack]

def scrub (e : K) (u : Orbital) := away (deck e) (residual e u)

theorem scrub_jac (e) : Jac (scrub e) where
  soft hu := soft_away _ (soft_residual _ hu)
  adj hu hv := by
    rw [scrub,scrub,away_adj,adj_residual e hu (soft_away _ hv), residual_away _ _ hv]
  lifts {α R _ s f w} hw h := by
    simp only [scrub,away,kip2_sub_right,kip_stack]
    refine ((jac_residual e).lifts hw h).sub (LiftsOn.sum fun x _ => ?_)
    have l : LiftsOn (fun t => cue (f t) x) s :=
      (ClearOn.const (x.regular.band.mono hw hw)).ip h
    exact l.conj.mul (((LiftsOn.const (x.E-e)).smul l).congr fun t m =>
      (cue_residual e (h.band t m).softZ x).symm)

theorem scrub_cue (hu : SoftZ u) (s : Spoke) :
    cue (scrub e u) s = (if s ∈ deck e then 0 else s.E-e) • cue u s := by
  rw [scrub,cue_away,cue_residual e hu]
  split
  · rw [zero_smul]
  · rfl

omit [Stage] in
theorem residual_add (a b u) : residual (a+b) u = residual a u - b • u := by
  rw [residual,add_smul,sub_add_eq_sub_sub,residual]

theorem scrub_positive (he : Limited e) (hv : SoftZ v) :
    0 ≤ (kip2 v (scrub e v)).re := by
  obtain ⟨B,l,vg⟩ := ((Filter.eventually_ge_atTop roof).and (eventually_gal hv)).exists
  have j := scrub_jac e
  refine j.semidefinite ?_ vg
  intro u g un t neg eq
  have h := g.soft
  -- A negative eigenvector misses every spoke.
  have z (s : Spoke) : cue u s = 0 := by
    by_contra ne
    have a := scrub_cue (e := e) h s
    rw [← cue_proj l (j.soft h),eq,cue_real] at a
    have i := smul_left_injective K ne a
    simp only [deck_mem he] at i
    apply neg.not_ge
    rw [i]
    exact by split <;> first | exact le_rfl | exact sub_nonneg.mpr (le_of_not_ge ‹_›)
  have i : kProj B (residual (e+t) u) = 0 := by
    rw [scrub,← residual_away e _ h,away,
      stack_zero (fun s _ => z s),sub_zero] at eq
    rw [residual_add, ←galMap_apply,map_sub, galMap_apply,galMap_apply,eq,(g.smulK _).proj,
      sub_self]
  -- Thus it is a genuine compressed eigenvector with energy e+t, hence bounded.
  have lo : -(1/2) ≤ e+t := by
    have a := kip_residual (e+t) h
    rw [← kip_gal g (soft_residual _ h),i,kip2_zero_right,KC.zero_re,
      un,one_pow,mul_one] at a
    simpa [un,sub_eq_zero.mp a.symm] using bill_min h
  have lt : Limited (e+t) :=
    Limited.one.neg.squeeze he ((show (-1:K) ≤ -(1/2) by karith).trans lo)
      (add_le_of_nonpos_right neg.le)
  have r := Regular.of_gal g (limited_iff.mp lt) (by rw [un]) (by rw [i]; exact Regular.zero)
  rw [r.proj_residual l,residual,sub_eq_zero] at i
  obtain ⟨_,b⟩ := lt
  obtain ⟨s,_,ne⟩ := extract b r un i
  exact ne (z s)

theorem deck_gap (he : Limited e) (hu : SoftZ u)
    (gap : ∀ s, cue u s ≠ 0 → e ≤ s.E) :
    e * knorm2 u ^ 2 ≤ bill u := by
  have z (s) (m : s ∈ deck e) : cue (residual e u) s = 0 := by
    rw [cue_residual _ hu]
    rcases eq_or_ne (cue u s) 0 with i|i
    · rw [i,smul_zero]
    · rw [sub_eq_zero.mpr (le_antisymm ((deck_mem he).mp m) (gap _ i)),zero_smul]
  have h := scrub_positive he hu
  rwa [scrub,away,stack_zero z, sub_zero, kip_residual _ hu, sub_nonneg] at h

theorem deck_off_gap (he : Limited e) (hu : SoftZ u) (h : Off (deck e) u) :
    e * knorm2 u ^ 2 ≤ bill u :=
  deck_gap he hu (fun s ne => le_of_not_ge (fun l => ne (h s ((deck_mem he).mpr l))))

/-! ## Resolvent gap -/

omit [Stage] in
theorem to_gap {x y a : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : a*x^2 ≤ x*y) :
    a*x ≤ y := by
  rcases hx.eq_or_lt with e|p
  · rw [← e,mul_zero]; exact hy
  exact (mul_le_mul_iff_right₀ p).mp (by rw [mul_left_comm,← sq]; exact h)

theorem off_norm {a : K} (g : Gal B u) (he : Limited (e+a)) (h : Off (deck (e+a)) u) :
    a * knorm2 u ≤ knorm2 (kProj B (residual e u)) := by
  refine to_gap (knorm2_nonneg _) (knorm2_nonneg _) ?_
  have j := g.soft
  have k := soft_residual e j
  refine le_trans ?_ (abs_le.mp (kip_abs j (softZ_kProj B k))).2
  rw [kip_gal g k,kip_residual _ j,le_sub_iff_add_le',← add_mul]
  exact deck_off_gap he j h

theorem resolvent_gal {a : K} (l : roof ≤ B) (g : Gal B u) (he : Limited (e+a))
    (gap : ∀ s, cue u s ≠ 0 → a ≤ |s.E - e|) :
    a * knorm2 u ≤ knorm2 (kProj B (residual e u)) := by
  rcases le_total a 0 with i|i
  · exact (mul_nonpos_of_nonpos_of_nonneg i (knorm2_nonneg _)).trans (knorm2_nonneg _)
  let d := deck (e+a)
  have h := g.soft
  have k := soft_residual e h
  apply le_of_sq_le_sq _ (knorm2_nonneg _)
  rw [mul_pow,norm_split d h,norm_split d (softZ_kProj _ k), mul_add,Finset.mul_sum]
  apply add_le_add
  · rw [←mul_pow, ←proj_away l _ k, ←residual_away _ _ h]
    exact pow_le_pow_left₀ (mul_nonneg i (knorm2_nonneg _))
      (off_norm (gal_away l d g) he (off _ _)) _
  · refine Finset.sum_le_sum fun s _ => ?_
    rw [cue_proj l k,cue_residual _ h, abs_smul,mul_pow]
    rcases eq_or_ne (cue u s) 0 with z|z
    · simp [z]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ i (gap s z) _) (sq_nonneg _)

theorem resolvent {a : K} (h : SoftZ u) (he : Limited (e+a))
    (gap : ∀ s, cue u s ≠ 0 → a ≤ |s.E - e|) :
    a * knorm2 u ≤ knorm2 (residual e u) := by
  obtain ⟨B,l,g,m⟩ := ((Filter.eventually_ge_atTop roof).and
    ((eventually_gal h).and (eventually_gal (soft_residual e h)))).exists
  rw [← m.proj]
  exact resolvent_gal l g he gap

theorem detect {a : K} (h : SoftZ u) (he : Limited (e+a))
    (lt : knorm2 (residual e u) < a * knorm2 u) :
    ∃ s, cue u s ≠ 0 ∧ |s.E - e| < a := by
  by_contra! gap
  exact lt.not_ge (resolvent h he gap)

/-! ## Solving at resonance -/

theorem solve_high (he : Limited e) (f : Regular v) :
    ∃ u, Regular u ∧ Off (deck (e+1)) u ∧ residual e u = away (deck (e+1)) v := by
  have j := (scrub_jac (e+1)).sub (jac_mul (-1))
  have l := he.add Limited.one
  have fg := f.gal le_rfl
  obtain ⟨u,g,m⟩ := j.onto zero_lt_one (by
    intro u g
    rw [kip2_sub_right,kip2_real_right, KC.sub_re, KC.smul_re, kip_re g.soft,
      one_mul,neg_one_mul,sub_neg_eq_add]
    exact le_add_of_nonneg_left (scrub_positive l g.soft)) fg
  let d := deck (e+1)
  have w := gal_away le_rfl d g
  have a : kProj roof (residual e (away d u)) = away d v := by
    rw [← m,←proj_away le_rfl _ (j.soft g.soft), residual_away _ _ g.soft]
    congr 1
    refine KIPTheory.kip2_ext (soft_away _ (soft_residual _ g.soft))
      (soft_away _ (j.soft g.soft)) fun x _ => ?_
    rw [← away_adj, ← away_adj d x, kip2_sub_right,
      scrub, kip_off (off _ _), residual_add, kip2_sub_right,one_smul,
      neg_one_smul,kip2_neg_right,sub_neg_eq_add,sub_add_cancel]
  have b := off_norm w l (off _ _)
  rw [one_mul,a] at b
  have r := Regular.of_gal w (limited_iff.mp he)
    ((KBound.of_le (knorm2_nonneg _) b).trans (regular_away _ f).norm)
    (by rw [a]; exact regular_away _ f)
  rw [r.proj_residual le_rfl] at a
  exact ⟨_,r,off _ _,a⟩

theorem solve {x : ℝ} (f : Regular v) (h : ∀ s : Spoke, s.e = x → cue v s = 0) :
    ∃ u, Regular u ∧ (∀ s : Spoke, s.e = x → cue u s = 0) ∧ residual (K.real x) u = v := by
  have e := (Shadows.real x).limited
  obtain ⟨u,r,k,m⟩ := solve_high e f
  let d := deck (K.real x+1)
  let c (s : Spoke) := (s.E - K.real x)⁻¹ • cue v s
  have g : Regular (stack d c) := regular_stack (fun s _ => by
    unfold c Spoke.E
    rw [abs_smul,←map_sub,←map_inv₀]
    exact (KBound.real _).abs.mul_left (f.cue s))
  refine ⟨_, r.add g, ?_, ?_⟩
  · intro s hs
    have mem : s ∈ d := (deck_mem (e.add .one)).mpr (by rw [Spoke.E,hs]; exact (lt_add_one _).le)
    rw [cue,kip2_add_right,←cue,←cue,k s mem,cue_stack,ite_eq_left mem,zero_add]
    unfold c
    rw [h s hs,smul_zero]
  · have i : (fun s => (s.E - K.real x) • c s) = cue v := by
      funext s
      by_cases hs : s.e = x
      · simp [c,h s hs]
      · exact smul_inv_smul₀ (sub_ne_zero.mpr (K.real_strictMono.injective.ne hs)) _
    rw [(jac_residual _).map_add r.soft g.soft,m,residual_stack,i,away,sub_add_cancel]

end

open Pack ZoomCalc
open scoped ComplexConjugate Stage
open Classical

/-! ## Weak convergence principle -/

variable [Zoom]

/-- Spokes at a standard energy. -/
def cluster (x : ℝ) := (deck (K.real x)).filter fun s => s.e = x

variable [Stage]

theorem mem_cluster {x} {s} : s ∈ cluster x ↔ s.e = x := by
  rw [cluster,Finset.mem_filter, deck_mem (Shadows.real _).limited]
  exact and_iff_right_of_imp (fun e => by rw [Spoke.E,e])

variable {x : ℝ} {u : Orbital}

/-- Tightness when testing against all regular probe states.
Only standard angular sectors can survive. -/
theorem localize (hu : Regular u)
    (test : ∀ v, Regular v → Shadows (kip2 v (residual (K.real x) u)) 0) :
    Shadows (knorm2 (away (cluster x) u)) 0 := by
  -- Invert on the off-cluster vector itself.
  obtain ⟨v,hv,-,h⟩ := solve (x := x) (regular_away (cluster x) hu)
    (fun _ e => off _ _ _ (mem_cluster.mpr e))
  have i := test v hv
  rw [← adj_residual _ hv.soft hu.soft,h, ← kip_off (off (cluster x) u) u] at i
  have j := i.re
  rw [kip_re (soft_away _ hu.soft),Complex.zero_re] at j
  have k := j.sqrt
  rwa [K.sqrt_sq_eq_abs,abs_of_nonneg (knorm2_nonneg _),Real.sqrt_zero] at k

theorem countable_spoke : Countable Spoke := by
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun n : ℕ =>
    (finite (Shadows.natCast n).limited).countable)).mono ?_
  intro s _
  obtain ⟨n,l⟩ := s.limited.nat_bound
  exact Set.mem_iUnion.mpr ⟨n, (le_abs_self _).trans l.le⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

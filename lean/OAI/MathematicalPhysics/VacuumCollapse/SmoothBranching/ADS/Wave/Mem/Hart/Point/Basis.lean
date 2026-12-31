module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartUtil

/-!
# Circular oscillator states

The Laguerre convention for the planar oscillator. For the treatment
of a narrow trap (ADS membrane calculation). Both position and
occupation labels here range over K.

Use vertical + i horizontal coordinate `z`. Mode labels `p`, `q`
are the occupations with angular momenta +1, −1 respectively.
Creation operators are
`z/2 − ∂/∂z*`, `−z*/2 + ∂/∂z`.
The minus sign gives the radial convention: at equal occupations,
the value at the origin is always positive.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped OClear
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Occupation numbers -/

structure Occ (p : K) : Prop where
  int : IntK p
  nn : 0 ≤ p

namespace Occ

theorem zero : Occ 0 := ⟨.zero, le_rfl⟩
theorem one : Occ 1 := ⟨.one, zero_le_one⟩
theorem natCast (n : ℕ) : Occ n := ⟨.natCast _, Nat.cast_nonneg _⟩
theorem ofNat (n : ℕ) [n.AtLeastTwo] : Occ ofNat(n) := natCast _

variable {p q : K}

theorem add (hp : Occ p) (hq : Occ q) : Occ (p+q) :=
  ⟨hp.int.add hq.int, add_nonneg hp.nn hq.nn⟩

theorem up (hp : Occ p) : Occ (p+1) := hp.add .one

theorem sub (hp : Occ p) (hq : Occ q) (h : q ≤ p) : Occ (p-q) :=
  ⟨hp.int.sub hq.int, sub_nonneg.mpr h⟩

theorem step (hp : Occ p) (hq : Occ q) (h : p < q) : p + 1 ≤ q :=
  hp.int.add_one_le hq.int h

theorem one_le (hp : Occ p) (h : p ≠ 0) : 1 ≤ p := by
  simpa only [zero_add] using zero.step hp (hp.nn.lt_of_ne h.symm)

theorem down (hp : Occ p) (h : p ≠ 0) : Occ (p-1) := hp.sub .one (hp.one_le h)

theorem sqrt_up (hp : Occ p) : 0 < K.sqrt (p+1) :=
  K.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hp.nn zero_lt_one)

end Occ

variable {p q r s : K} {u v : Orbital}

theorem plane_ext {x y : Y} (h : x 0 = y 0) (k : x 1 = y 1) : x = y :=
  funext fun i => by fin_cases i <;> assumption

theorem plane_eta (x : Y) : arr2 (x 0) (x 1) = x :=
  plane_ext rfl rfl

@[simp] theorem plane_inj : arr2 p q = arr2 r s ↔ p = r ∧ q = s :=
  ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => by rw [h.1, h.2]⟩

theorem plane_degree (x : Y) : kDeg x = x 0 + x 1 :=
  Fin.sum_univ_two _

@[simp] theorem degree_arr (p q : K) : kDeg (arr2 p q) = p + q :=
  plane_degree _

theorem occ {x : Y} (h : ModeIndex x) (i) : Occ (x i) :=
  ⟨h.int i, h.nonneg i⟩

theorem Occ.mode (hp : Occ p) (hq : Occ q) : ModeIndex (arr2 p q) where
  int i := by
    fin_cases i
    exact hp.int
    exact hq.int
  nonneg i := by
    fin_cases i
    exact hp.nn
    exact hq.nn

theorem price_arr {w : ℝ} (hp : Price w p) (hq : Price w q) :
    Price w (arr2 p q) := by
  intro i
  fin_cases i
  exact hp
  exact hq

/-! ## Frame -/

def U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of <|
  arr2 (fun _ => Complex.I / ↑(√2))
    (fun i => arr2 1 (-1) i / ↑(√2))

open Matrix in
omit [Zoom] in
theorem hU : Uᴴ * U = 1 := by
  have e : (↑(√2) : ℂ) * ↑(√2) = 2 := by
    exact_mod_cast (Real.mul_self_sqrt (show (0:ℝ) ≤ 2 from zero_le_two))
  ext i j : 2
  simp [Matrix.mul_apply, Matrix.one_apply, U, Fin.sum_univ_two,
    div_mul_div_comm, e, -one_div]
  fin_cases i <;> fin_cases j <;> norm_num

def Lag (p q : K) : Orbital := kMode U (arr2 p q)

def cf (u : Orbital) (p q : K) : KC := kip2 (Lag p q) u

theorem cf_arr (u) (p q) : kCoeff U u (arr2 p q) = cf u p q := rfl

theorem cf_pi (u) (m) : kCoeff U u m = cf u (m 0) (m 1) := by
  rw [← cf_arr, plane_eta]

theorem valid_Lag (h : Lag p q ≠ 0) : Occ p ∧ Occ q := by
  have hi := of_not_not fun he => h (kMode_of_not U he)
  exact ⟨occ hi 0, occ hi 1⟩

theorem valid_cf (h : cf u p q ≠ 0) : Occ p ∧ Occ q :=
  valid_Lag fun he => h (by rw [cf, he, kip2_zero_left])

theorem Lag_invalid (h : ¬(Occ p ∧ Occ q)) : Lag p q = 0 :=
  of_not_not fun e => h (valid_Lag e)

theorem cf_invalid (h : ¬(Occ p ∧ Occ q)) (u) : cf u p q = 0 :=
  of_not_not fun e => h (valid_cf e)

section
variable (u v : Orbital) (p q : K)

@[simp] theorem cf_zero : cf 0 p q = 0 := kip2_zero_right _

theorem cf_add : cf (u+v) p q = cf u p q + cf v p q :=
  kip2_add_right ..

theorem cf_sub : cf (u-v) p q = cf u p q - cf v p q :=
  kip2_sub_right ..

theorem cf_neg : cf (-u) p q = -cf u p q :=
  kip2_neg_right ..

theorem cf_smul (a : KC) : cf (a • u) p q = a * cf u p q :=
  kip2_smul_right ..

theorem cf_real (a : K) : cf (a • u) p q = a • cf u p q :=
  kip2_real_right ..

end

section
variable [ModeTheory]

theorem soft_Lag (p q) : SoftZ (Lag p q) :=
  softZ_kMode hU _

theorem band_Lag {w : ℝ} (hw : 0 ≤ w) (hp : Price (-2*w) p) (hq : Price (-2*w) q) :
    Band w (Lag p q) :=
  band_kMode hU hw (price_arr hp hq)

theorem cf_ext (hu : SoftZ u) (hv : SoftZ v)
    (h : ∀ p q, Occ p → Occ q → cf u p q = cf v p q) : u = v :=
  kCoeff_ext hU hu hv fun m hm => by rw [cf_pi, cf_pi, h _ _ (occ hm 0) (occ hm 1)]

theorem Lag_zero : Lag 0 0 = kVac := by
  rw [Lag, show arr2 (0:K) 0 = 0 from plane_ext rfl rfl, kMode_zero hU]

theorem cf_Lag (hp : Occ p) (hq : Occ q) (r s) :
    cf (Lag r s) p q = if p = r ∧ q = s then 1 else 0 := by
  rw [cf, Lag, Lag, kip2_kMode hU (hp.mode hq)]
  simp only [plane_inj]

theorem kip_Lag_self (hp : Occ p) (hq : Occ q) :
    kip2 (Lag p q) (Lag p q) = 1 :=
  (cf_Lag hp hq p q).trans (ite_eq_left ⟨rfl, rfl⟩)

theorem norm_Lag (hp : Occ p) (hq : Occ q) :
    knorm2 (Lag p q) = 1 := knorm2_kMode hU (hp.mode hq)

theorem number_Lag (p q) : kNumber (Lag p q) = (p+q) • Lag p q := by
  rw [Lag, kNumber_kMode hU, degree_arr]

variable [RotateTheory]

theorem cf_number (hu : SoftZ u) (p q) :
    cf (kNumber u) p q = (p+q) • cf u p q := by
  rw [← cf_arr, kCoeff_kNumber hU hu, degree_arr, cf_arr]

theorem cf_proj (hu : SoftZ u) (t p q) :
    cf (kProj t u) p q = if p+q ≤ t then cf u p q else 0 := by
  rw [← cf_arr, kCoeff_kProj hU t hu]
  simp only [degree_arr, cf_arr]

theorem rot_Lag (θ p q) :
    qRot θ (Lag p q) = KC.phase (-θ*(p+q)) • Lag p q := by
  rw [qRot, Lag, kRotate_kMode hU, degree_arr]

theorem cf_rot (hu : SoftZ u) (θ p q) :
    cf (qRot θ u) p q = KC.phase (-θ*(p+q)) * cf u p q := by
  rw [qRot, ← cf_arr, kCoeff_kRotate hU hu, degree_arr, cf_arr]

end

/-! ## Ladders -/

def z (y : Y) : KC := ↑(y 1) + KC.I * ↑(y 0)

def Dy (i : Fin 2) (u : Orbital) (y : Y) : KC :=
  difZ u y (Pi.single i 1)

/-- Complex frame derivatives. -/
def dz (u : Orbital) (y : Y) : KC := (Dy 1 u y - KC.I * Dy 0 u y) / 2
def dzb (u : Orbital) (y : Y) : KC := (Dy 1 u y + KC.I * Dy 0 u y) / 2

section
variable (u : Orbital) (y : Y)

private theorem col0 (i) :
    KC.complex (U 0 i) = KC.I / ↑(K.sqrt 2) := by
  change KC.complex (Complex.I / _) = _
  rw [map_div₀, KC.complex_ofReal, ← K.sqrt_real, map_ofNat,
    show KC.complex Complex.I = KC.I by ext <;> simp]

private theorem col1 (i) :
    KC.complex (U 1 i) = arr2 1 (-1) i / ↑(K.sqrt 2) := by
  change KC.complex (arr2 1 (-1) i / _) = _
  rw [map_div₀, KC.complex_ofReal, ← K.sqrt_real, map_ofNat]
  fin_cases i <;> simp

private theorem simp_fac (a b : KC) :
    (a / ↑(K.sqrt 2)) * b / ↑(K.sqrt 2) = a * b / 2 := by
  rw [div_mul_eq_mul_div, div_div, ← KC.ofK_mul, ← sq, K.sq_sqrt zero_le_two, KC.ofK_ofNat]

private theorem create (i : Fin 2) :
    kCreate U i u y =
    KC.I * (↑(y 0) * u y - Dy 0 u y) / 2 +
      arr2 1 (-1) i * (↑(y 1) * u y - Dy 1 u y) / 2 := by
  rw [kCreate, Fin.sum_univ_two, col0, col1, simp_fac, simp_fac,
    KC.smul_def, KC.smul_def]; rfl

private theorem annih (i : Fin 2) :
    kAnnih U i u y =
    -KC.I * (↑(y 0) * u y + Dy 0 u y) / 2 +
      arr2 1 (-1) i * (↑(y 1) * u y + Dy 1 u y) / 2 := by
  rw [kAnnih, Fin.sum_univ_two, col0, col1, map_div₀, map_div₀, KC.conj_I, KC.conj_ofK,
    show conj (arr2 1 (-1) i : KC) = arr2 1 (-1) i by fin_cases i <;> simp, simp_fac, simp_fac,
    KC.smul_def, KC.smul_def]
  rfl

theorem conj_z :
    conj (z y) = ↑(y 1) - KC.I * ↑(y 0) := by
  rw [z, map_add, map_mul, KC.conj_I, KC.conj_ofK, KC.conj_ofK, neg_mul, sub_eq_add_neg]

theorem create0 :
    kCreate U 0 u y = z y * u y / 2 - dzb u y := by
  rw [create, arr2_0, z, dzb]
  ring

theorem create1 :
    kCreate U 1 u y = -conj (z y) * u y / 2 + dz u y := by
  rw [create, arr2_1, conj_z, dz]
  ring

theorem annih0 :
    kAnnih U 0 u y = conj (z y) * u y / 2 + dz u y := by
  rw [annih, arr2_0, conj_z, dz]
  ring

theorem annih1 :
    kAnnih U 1 u y = -z y * u y / 2 - dzb u y := by
  rw [annih, arr2_1, z, dzb]
  ring

end

def Zop (u : Orbital) : Orbital := fun y => z y * u y
def Zbar (u : Orbital) : Orbital := fun y => conj (z y) * u y

theorem Zop_eq (u) : Zop u = kCreate U 0 u - kAnnih U 1 u := by
  funext y
  rw [Zop, Pi.sub_apply, create0, annih1]
  ring

theorem Zbar_eq (u) : Zbar u = kAnnih U 0 u - kCreate U 1 u := by
  funext y
  rw [Zbar, Pi.sub_apply, create1, annih0]
  ring

theorem kip_Zop (u v) : kip2 u (Zop v) = kip2 (Zbar u) v := by
  rw [kip2_kc, kip2_kc]
  refine integralZ_congr fun y _ => ?_
  rw [Zop, Zbar, map_mul, starRingEnd_self_apply, ← mul_assoc, mul_comm _ (z y)]

theorem kip_Zbar (u v) : kip2 u (Zbar v) = kip2 (Zop u) v := by
  rw [← kip2_conj_symm, ← kip_Zop, kip2_conj_symm]

theorem arr_up0 : arr2 p q + Pi.single 0 1 = arr2 (p+1) q := by
  apply plane_ext <;> simp

theorem arr_up1 : arr2 p q + Pi.single 1 1 = arr2 p (q+1) := by
  apply plane_ext <;> simp

theorem arr_down0 : arr2 p q - Pi.single 0 1 = arr2 (p-1) q := by
  apply plane_ext <;> simp

theorem arr_down1 : arr2 p q - Pi.single 1 1 = arr2 p (q-1) := by
  apply plane_ext <;> simp

section
variable [ModeTheory]

theorem create0_Lag (p q) :
    kCreate U 0 (Lag p q) = K.sqrt (p+1) • Lag (p+1) q := by
  rw [Lag, kCreate_kMode hU, arr_up0]; rfl

theorem create1_Lag (p q) :
    kCreate U 1 (Lag p q) = K.sqrt (q+1) • Lag p (q+1) := by
  rw [Lag, kCreate_kMode hU, arr_up1]; rfl

theorem annih0_Lag (p q) :
    kAnnih U 0 (Lag p q) = K.sqrt p • Lag (p-1) q := by
  rw [Lag, kAnnih_kMode hU, arr_down0]; rfl

theorem annih1_Lag (p q) :
    kAnnih U 1 (Lag p q) = K.sqrt q • Lag p (q-1) := by
  rw [Lag, kAnnih_kMode hU, arr_down1]; rfl

theorem cf_create0 (hu : SoftZ u) (p q) :
    cf (kCreate U 0 u) p q = K.sqrt p • cf u (p-1) q := by
  rw [← cf_arr, kCoeff_kCreate hU 0 hu, arr_down0]; rfl

theorem cf_create1 (hu : SoftZ u) (p q) :
    cf (kCreate U 1 u) p q = K.sqrt q • cf u p (q-1) := by
  rw [← cf_arr, kCoeff_kCreate hU 1 hu, arr_down1]; rfl

theorem cf_annih0 (hu : SoftZ u) (p q) :
    cf (kAnnih U 0 u) p q = K.sqrt (p+1) • cf u (p+1) q := by
  rw [← cf_arr, kCoeff_kAnnih hU 0 hu, arr_up0]; rfl

theorem cf_annih1 (hu : SoftZ u) (p q) :
    cf (kAnnih U 1 u) p q = K.sqrt (q+1) • cf u p (q+1) := by
  rw [← cf_arr, kCoeff_kAnnih hU 1 hu, arr_up1]; rfl

theorem Zop_Lag (p q) :
    Zop (Lag p q) = K.sqrt (p+1) • Lag (p+1) q - K.sqrt q • Lag p (q-1) := by
  rw [Zop_eq, create0_Lag, annih1_Lag]

theorem Zbar_Lag (p q) :
    Zbar (Lag p q) = K.sqrt p • Lag (p-1) q - K.sqrt (q+1) • Lag p (q+1) := by
  rw [Zbar_eq, annih0_Lag, create1_Lag]

theorem z_Lag (p q) (y) :
    z y * Lag p q y = ↑(K.sqrt (p+1)) * Lag (p+1) q y - ↑(K.sqrt q) * Lag p (q-1) y := by
  rw [← KC.smul_def, ← KC.smul_def]
  exact congrFun (Zop_Lag ..) y

theorem conj_z_Lag (p q) (y) :
    conj (z y) * Lag p q y = ↑(K.sqrt p) * Lag (p-1) q y - ↑(K.sqrt (q+1)) * Lag p (q+1) y := by
  rw [← KC.smul_def, ← KC.smul_def]
  exact congrFun (Zbar_Lag ..) y

end

/-! ## Telescoping -/

open Filter

structure Dial (w : ℝ) (n : K) : Prop where
  int : IntK n
  price : Price (-2*w) n

theorem eventually_dial {n} (h : IntK n) : ∀ᶠ w in atTop, Dial w n := by
  obtain ⟨p, hp⟩ := exists_price n
  exact (eventually_ge_atTop (p / -2)).mono fun w hw =>
    ⟨h, hp.mono ((div_le_iff_of_neg' (by norm_num : (-2:ℝ) < 0)).mp hw)⟩

theorem Occ.dial (hp : Occ p) : ∀ᶠ w in atTop, Dial w p :=
  eventually_dial hp.int

namespace Dial
variable {w : ℝ}

theorem zero : Dial w 0 := ⟨.zero, .zero⟩

theorem one (hw : 0 ≤ w) : Dial w 1 :=
  ⟨.one, Price.one.mono (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hw)⟩

theorem add (hp : Dial w p) (hq : Dial w q) : Dial w (p+q) :=
  ⟨hp.int.add hq.int, hp.price.add hq.price⟩

theorem sub (hp : Dial w p) (hq : Dial w q) : Dial w (p-q) :=
  ⟨hp.int.sub hq.int, hp.price.sub hq.price⟩

theorem box (hp : Dial w p) (h : q ∈ (gridBoxZ 0 p).set) : Dial w q :=
  let ⟨i,l,r⟩ := mem_gridBoxZ_set_k.mp h
  ⟨i, hp.price.of_le l r⟩

end Dial

theorem dial_set {w : ℝ} (hp : Dial w p) (hq : Dial w q) :
    arr2 p q ∈ gridZ.set := by
  apply cartInt_pi.mpr
  intro i
  apply cartInt_k.mpr
  fin_cases i
  exact hp.int
  exact hq.int

section
variable {α R : Type} [Reps α R] {w : ℝ} {S : Set α} {j k : α → K}

theorem clear_Lag [ModeTheory] (lj : LiftsOn j S) (lk : LiftsOn k S)
    (hw : 0 ≤ w) (hj : ∀ x ∈ S, Dial w (j x)) (hk : ∀ x ∈ S, Dial w (k x)) :
    ClearOn w (fun x => Lag (j x) (k x)) S where
  lifts :=
    (liftsOn_kMode hU).comp
      (U := S ×ˢ Set.univ) (f := fun t : α × Y => (arr2 (j t.1) (k t.1), t.2)) (by oclear)
        (fun _ hx => ⟨dial_set (hj _ hx.1) (hk _ hx.1), trivial⟩)
  band _ hx := band_Lag hw (hj _ hx).price (hk _ hx).price

end

theorem telescope [IntegrationTheory] (hp : Occ p) (f : K → KC)
    (l : LiftsOn f (gridBoxZ 0 p).set)
    (step : ∀ n, Occ n → n < p → f (n+1) = f n) :
    f p = f 0 := by
  rw [← sub_eq_zero, ← gridBoxZ_telescope IntK.zero hp.int hp.nn l]
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  intro n hn
  obtain ⟨i,left,right⟩ := mem_gridBoxZ_set_k.mp hn
  exact sub_eq_zero.mpr (step n ⟨i,left⟩ (right.trans_lt (sub_one_lt _)))

/-! ## Symmetries

Use a difference characterization. The `z`, `z*` recurrences along
with the level property determine the system, once the vacuum is
specified: the overlap between any two such systems telescopes.
-/

theorem cancel_phase (a : K) (h : a ≠ 0) (b : KC)
    (e : ∀ t, KC.phase (t*a) * b = b) : b = 0 := by
  have e' := e (K.pi/a)
  rw [div_mul_cancel₀ _ h, KC.phase_pi, neg_one_mul] at e'
  exact neg_eq_self.mp e'

theorem rot_eigen_orth [QuadTheory] (hu : SoftZ u) (hv : SoftZ v)
    (he : ∀ t, qRot t u = KC.phase (-t*p) • u)
    (hf : ∀ t, qRot t v = KC.phase (-t*q) • v) (hpq : p ≠ q) :
    kip2 u v = 0 :=
  cancel_phase _ (sub_ne_zero.mpr hpq) _ fun t => by
    have h := kip2_qRot hu hv t
    rw [he, hf, kip2_smul_left, kip2_smul_right, KC.conj_phase,
      ← mul_assoc, ← KC.phase_add, show -(-t*p)+ -t*q = t*(p-q) by ring] at h
    exact h

structure Copy (f : K → K → Orbital) : Prop where
  soft : ∀ p q, SoftZ (f p q)
  rot : ∀ p q θ, qRot θ (f p q) = KC.phase (-θ*(p+q)) • f p q
  clear : ∀ {w : ℝ} {S : Set K} {j k : K → K}, LiftsOn j S → LiftsOn k S →
    0 ≤ w → (∀ x ∈ S, Dial w (j x)) → (∀ x ∈ S, Dial w (k x)) →
    ClearOn w (fun x => f (j x) (k x)) S
  pos : ∀ p q y,
    z y * f p q y =
      ↑(K.sqrt (p+1)) * f (p+1) q y - ↑(K.sqrt q) * f p (q-1) y
  neg : ∀ p q y,
    conj (z y) * f p q y =
      ↑(K.sqrt p) * f (p-1) q y - ↑(K.sqrt (q+1)) * f p (q+1) y

theorem copy_Lag [ModeTheory] [RotateTheory] : Copy Lag :=
  ⟨soft_Lag, fun _ _ θ => rot_Lag θ .., clear_Lag, z_Lag, conj_z_Lag⟩

namespace Copy
variable {f g : K → K → Orbital}

theorem pos' (hf : Copy f) (p q) :
    Zop (f p q) = K.sqrt (p+1) • f (p+1) q - K.sqrt q • f p (q-1) :=
  funext fun y => by
    simpa only [← KC.smul_def] using! hf.pos p q y

theorem neg' (hf : Copy f) (p q) :
    Zbar (f p q) = K.sqrt p • f (p-1) q - K.sqrt (q+1) • f p (q+1) :=
  funext fun y => by
    simpa only [← KC.smul_def] using! hf.neg p q y

variable [QuadTheory]

theorem orth (hf : Copy f) (hg : Copy g) (h : p+q ≠ r+s) :
    kip2 (f p q) (g r s) = 0 :=
  rot_eigen_orth (hf.soft ..) (hg.soft ..) (hf.rot _ _) (hg.rot _ _) h

theorem up_pos (hf : Copy f) (hg : Copy g) (hp : Occ p) (q) :
    kip2 (f (p+1) q) (g (p+1) q) = kip2 (f p q) (g p q) := by
  have h := kip_Zop (f (p+1) q) (g p q)
  rw [hg.pos', hf.neg', add_sub_cancel_right,
    kip2_sub_left, kip2_sub_right, kip2_real_left, kip2_real_left,
    kip2_real_right, kip2_real_right,
    hf.orth hg (show p+1+q ≠ p+(q-1) by linarith only),
    hf.orth hg (show p+1+(q+1) ≠ p+q by linarith only),
    smul_zero, smul_zero, sub_zero, sub_zero] at h
  exact smul_right_injective _ hp.sqrt_up.ne' h

theorem up_neg (hf : Copy f) (hg : Copy g) (p) (hq : Occ q) :
    kip2 (f p (q+1)) (g p (q+1)) = kip2 (f p q) (g p q) := by
  have h := kip_Zbar (f p (q+1)) (g p q)
  rw [hg.neg', hf.pos', add_sub_cancel_right,
    kip2_sub_left, kip2_sub_right, kip2_real_left, kip2_real_left,
    kip2_real_right, kip2_real_right,
    hf.orth hg (show p+(q+1) ≠ p-1+q by linarith only),
    hf.orth hg (show p+1+(q+1) ≠ p+q by linarith only),
    smul_zero, smul_zero, sub_right_inj] at h
  exact smul_right_injective _ hq.sqrt_up.ne' h

variable [KIPTheory] [IntegrationTheory]

theorem kip (hf : Copy f) (hg : Copy g) (hp : Occ p) (hq : Occ q) :
    kip2 (f p q) (g p q) = kip2 (f 0 0) (g 0 0) := by
  obtain ⟨w, hw, dp, dq⟩ := ((eventually_ge_atTop 0).and (hp.dial.and hq.dial)).exists
  refine (telescope hp (fun n => kip2 (f n q) (g n q))
    ((hf.clear .id (.const _) hw (fun _ => dp.box) (fun _ _ => dq)).ip
      (hg.clear .id (.const _) hw (fun _ => dp.box) (fun _ _ => dq)))
    (fun _ hn _ => hf.up_pos hg hn q)).trans ?_
  exact telescope hq (fun n => kip2 (f 0 n) (g 0 n))
    ((hf.clear (.const _) .id hw (fun _ _ => .zero) (fun _ => dq.box)).ip
      (hg.clear (.const _) .id hw (fun _ _ => .zero) (fun _ => dq.box)))
    (fun _ hn _ => hf.up_neg hg _ hn)

theorem eq (hf : Copy f) (hg : Copy g) (h : f 0 0 = g 0 0)
    (hp : Occ p) (hq : Occ q) : f p q = g p q := by
  have hsub : SoftZ (f p q - g p q) := (hf.soft ..).sub (hg.soft ..)
  rw [← sub_eq_zero,
    ← hsub.integrableZ.kip2_self_eq_zero,
    kip2_sub_left, kip2_sub_right, kip2_sub_right,
    hf.kip hf hp hq, hf.kip hg hp hq, hg.kip hf hp hq, hg.kip hg hp hq,
    h, sub_self]

end Copy

/-! ### Orthogonal actions -/

def mirror (x : Y) : Y := arr2 (x 0) (-x 1)
def reflect (x : Y) : Y := arr2 (-x 0) (x 1)
def turn (θ : K) (x : Y) : Y :=
  let w := KC.phase θ * z x
  arr2 w.im w.re

section
variable (x y : Y)

@[simp] theorem re_z : (z x).re = x 1 := by simp [z]
@[simp] theorem im_z : (z x).im = x 0 := by simp [z]
@[simp] theorem z_zero : z 0 = 0 := by ext <;> simp

theorem z_inj : Function.Injective z :=
  fun a b h => plane_ext (by rw [← im_z a, ← im_z b, h]) (by rw [← re_z a, ← re_z b, h])

theorem dot_plane : pairZ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [pairZ_pi, Fin.sum_univ_two, pairZ_k, pairZ_k]

theorem dot_z : pairZ x y = (conj (z x) * z y).re := by
  rw [dot_plane, KC.mul_re, KC.conj_re, KC.conj_im, re_z, re_z, im_z, im_z,
    neg_mul, sub_neg_eq_add, add_comm]

theorem z_mirror : z (mirror x) = -conj (z x) := by ext <;> simp [mirror]
theorem z_reflect : z (reflect x) = conj (z x) := by ext <;> simp [reflect]
theorem z_turn (θ) : z (turn θ x) = KC.phase θ * z x :=
  KC.ext (re_z _) (im_z _)

theorem orth_mirror : KOrth mirror := by
  intro x y
  rw [dot_plane, dot_plane, mirror, mirror]
  simp

theorem orth_reflect : KOrth reflect := by
  intro x y
  rw [dot_plane, dot_plane, reflect, reflect]
  simp

theorem orth_turn (θ) : KOrth (turn θ) := by
  intro x y
  rw [dot_z, dot_z x y, z_turn, z_turn, map_mul, mul_mul_mul_comm,
    KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_mul]

@[simp] theorem mirror_mirror : mirror (mirror x) = x := by
  simp [mirror, plane_eta]

@[simp] theorem reflect_reflect : reflect (reflect x) = x := by
  simp [reflect, plane_eta]

theorem reflect_eq : reflect x = -mirror x := by
  apply plane_ext <;> simp [mirror, reflect]

@[simp] theorem turn_zero (θ) : turn θ 0 = 0 := by
  apply z_inj; rw [z_turn, z_zero, mul_zero]

@[simp] theorem zero_turn : turn 0 x = x := by
  apply z_inj; rw [z_turn, KC.phase_zero, one_mul]

theorem turn_add (θ σ) : turn (θ + σ) x = turn θ (turn σ x) := by
  apply z_inj; rw [z_turn, z_turn, z_turn, KC.phase_add, mul_assoc]

end

theorem soft_pull {e : Y → Y} (he : KOrth e) (hu : SoftZ u) :
    SoftZ (oPull e u) :=
  let ⟨_, h⟩ := hu
  (h.precomp he.equiv.toLinearMap (fun _ => he.price_iff.mp) (fun _ => he.price_iff.mpr)).softZ

theorem rot_pull_Lag [ModeTheory] [RotateTheory] [QuadTheory]
    {e : Y → Y} (he : KOrth e) (p q θ) :
    qRot θ (oPull e (Lag p q)) = KC.phase (-θ*(p+q)) • oPull e (Lag p q) := by
  rw [oPull, qRot_orth (soft_Lag ..) he, rot_Lag]
  rfl

theorem pull_Lag_zero [ModeTheory] {e : Y → Y} (he : KOrth e) :
    oPull e (Lag 0 0) = Lag 0 0 := by
  funext x
  change Lag 0 0 (e x) = _
  rw [Lag_zero, kVac, kVac, he]

section
variable [ModeTheory] [RotateTheory] [QuadTheory]

theorem mirror_copy : Copy (fun p q => oPull mirror (Lag q p)) where
  soft _ _ := soft_pull orth_mirror (soft_Lag ..)
  rot _ _ _ := by rw [rot_pull_Lag orth_mirror, add_comm]
  clear lj lk hw hj hk := (clear_Lag lk lj hw hk hj).pull orth_mirror
  pos p q y := by
    have h := conj_z_Lag q p (mirror y)
    rw [z_mirror, map_neg, starRingEnd_self_apply, neg_mul, neg_eq_iff_eq_neg, neg_sub] at h
    exact h
  neg p q y := by
    have h := z_Lag q p (mirror y)
    rw [z_mirror, neg_mul, neg_eq_iff_eq_neg, neg_sub] at h
    exact h

theorem Lag_mirror [KIPTheory] [IntegrationTheory] (p q y) :
    Lag p q (mirror y) = Lag q p y := by
  by_cases h : Occ q ∧ Occ p
  · exact congrFun (mirror_copy.eq copy_Lag (pull_Lag_zero orth_mirror) h.1 h.2) y
  rw [Lag_invalid h, Lag_invalid (mt And.symm h)]; rfl

theorem reflect_copy : Copy (fun p q y => conj (oPull reflect (Lag p q) y)) where
  soft _ _ := (soft_pull orth_reflect (soft_Lag ..)).conj
  rot p q θ := by
    rw [qRot_conj (soft_pull orth_reflect (soft_Lag ..)), rot_pull_Lag orth_reflect]
    funext y
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, KC.conj_phase,
      neg_neg, neg_mul, smul_eq_mul]
  clear lj lk hw hj hk :=
    have h := (clear_Lag lj lk hw hj hk).pull orth_reflect
    ⟨h.lifts.conj, fun _ hx => (h.band _ hx).conj⟩
  pos p q y := by
    have h := congrArg conj (z_Lag p q (reflect y))
    rw [z_reflect, map_mul, starRingEnd_self_apply, map_sub, map_mul, map_mul,
      KC.conj_ofK, KC.conj_ofK] at h
    exact h
  neg p q y := by
    have h := congrArg conj (conj_z_Lag p q (reflect y))
    rw [z_reflect, starRingEnd_self_apply, map_mul, map_sub, map_mul, map_mul,
      KC.conj_ofK, KC.conj_ofK] at h
    exact h

theorem Lag_reflect [KIPTheory] [IntegrationTheory] (p q y) :
    Lag p q (reflect y) = conj (Lag p q y) := by
  by_cases h : Occ p ∧ Occ q
  · have e : conj (Lag p q (reflect y)) = Lag p q y :=
      congrFun (reflect_copy.eq copy_Lag (by
        funext x
        rw [pull_Lag_zero orth_reflect, Lag_zero, kVac, KC.conj_ofK]) h.1 h.2) y
    rw [← e, starRingEnd_self_apply]
  rw [Lag_invalid h, Pi.zero_apply, Pi.zero_apply, map_zero]

omit [ModeTheory] [RotateTheory] [QuadTheory] in
private theorem turn_step {a b c d e x : KC} (φ θ : K)
    (h : (KC.phase θ * x) * a = d * b - e * c) :
    x * (KC.phase φ * a) =
      d * (KC.phase (φ-θ) * b) - e * (KC.phase (φ-θ) * c) := by
  rw [mul_left_comm d, mul_left_comm e, ← mul_sub, ← h, ← mul_assoc (KC.phase (φ-θ)),
    ← mul_assoc _ _ x, ← KC.phase_add, sub_add_cancel, mul_comm _ x, mul_assoc]

theorem turn_copy (t) :
    Copy (fun p q => KC.phase (t*(q-p)) • oPull (turn t) (Lag p q)) where
  soft _ _ := (soft_pull (orth_turn t) (soft_Lag ..)).const_mul _
  rot p q θ := by
    rw [qRot_smul, rot_pull_Lag (orth_turn t), smul_comm]
  clear lj lk hw hj hk := ((clear_Lag lj lk hw hj hk).pull (orth_turn t)).csmul (by oclear)
  pos p q y := by
    rw [show t*(q-(p+1)) = t*(q-p)-t by ring, show t*(q-1-p) = t*(q-p)-t by ring]
    have h := z_Lag p q (turn t y)
    rw [z_turn] at h
    exact turn_step _ _ h
  neg p q y := by
    rw [show t*(q-(p-1)) = t*(q-p)- -t by ring, show t*(q+1-p) = t*(q-p)- -t by ring]
    have h := conj_z_Lag p q (turn t y)
    rw [z_turn, map_mul, KC.conj_phase] at h
    exact turn_step _ _ h

variable [KIPTheory] [IntegrationTheory]

theorem Lag_turn (t p q y) :
    Lag p q (turn t y) = KC.phase (t*(p-q)) * Lag p q y := by
  by_cases h : Occ p ∧ Occ q
  · have e : KC.phase (t*(q-p)) * Lag p q (turn t y) = Lag p q y :=
      congrFun ((turn_copy t).eq copy_Lag (by
        rw [pull_Lag_zero (orth_turn _), sub_self, mul_zero, KC.phase_zero, one_smul])
        h.1 h.2) y
    rw [← e, ← mul_assoc, ← KC.phase_add, ← mul_add, sub_add_sub_cancel,
      sub_self, mul_zero, KC.phase_zero, one_mul]
  rw [Lag_invalid h, Pi.zero_apply, Pi.zero_apply, mul_zero]

theorem Lag_origin_vanish (h : p ≠ q) : Lag p q 0 = 0 :=
  cancel_phase _ (sub_ne_zero.mpr h) _ fun t => by rw [← Lag_turn, turn_zero]

end

theorem dim_Y : Nat.card (Cart.Index Y) = 2 := by
  change Nat.card ((_ : Fin 2) × Unit) = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

def amp : K := K.pi.sqrt⁻¹

theorem amp_pos : 0 < amp :=
  inv_pos.mpr (K.sqrt_pos.mpr K.pi_pos)

theorem amp_sq : amp ^ 2 = K.pi⁻¹ := by
  rw [amp, inv_pow, K.sq_sqrt K.pi_pos.le]

theorem Lag_origin [ModeTheory] [IntegrationTheory] (hp : Occ p) :
    Lag p p 0 = amp := by
  obtain ⟨w, hw, dp⟩ := ((eventually_ge_atTop 0).and hp.dial).exists
  have l := (clear_Lag .id .id hw (fun _ => dp.box) (fun _ => dp.box)).eval (.const 0)
  refine (telescope hp (fun n => Lag n n 0) l (fun n hn _ => ?_)).trans ?_
  · have h := z_Lag n (n+1) 0
    rw [z_zero, zero_mul, add_sub_cancel_right, eq_comm, sub_eq_zero] at h
    exact mul_left_cancel₀ (by simpa using hn.sqrt_up.ne') h
  · rw [Lag_zero, kVac, dim_Y, inv_pow, K.sq_sqrt (K.sqrt_nonneg _)]
    simp [amp]

/-! ## Sector decomposition -/

/-- Angular sector, by support of coefficients. -/
def Spin (m : K) (u : Orbital) : Prop := ∀ p q, cf u p q ≠ 0 → p-q = m

/-- All coefficients real. -/
def Light (u : Orbital) : Prop := ∀ p q, conj (cf u p q) = cf u p q

def M (u : Orbital) := oPull mirror u
def lightConj (u : Orbital) : Orbital := fun y => conj (u (reflect y))

theorem soft_M (hu : SoftZ u) : SoftZ (M u) := soft_pull orth_mirror hu

theorem soft_lightConj (hu : SoftZ u) : SoftZ (lightConj u) :=
  (soft_pull orth_reflect hu).conj

@[simp] theorem M_M (u) : M (M u) = u :=
  funext fun y => congrArg u (mirror_mirror y)

section
variable [LinChangeTheory] [IntegrationTheory]

theorem kip_pull {e : Y → Y} (he : KOrth e) (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (oPull e u) (oPull e v) = kip2 u v := by
  rw [kip2_kc, kip2_kc]
  exact he.integralZ_comp (hu.conj.mul hv).integrableZ

theorem kip_lightConj (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (lightConj u) (lightConj v) = conj (kip2 u v) := by
  rw [kip2_conj_symm, ← kip_pull orth_reflect hv hu, kip2_kc, kip2_kc]
  exact integralZ_congr fun y _ => by
    rw [lightConj, starRingEnd_self_apply, mul_comm]; rfl

variable [KIPTheory] [ModeTheory] [RotateTheory] [QuadTheory]
variable {m : K}

theorem cf_M (hu : SoftZ u) (p q) : cf (M u) p q = cf u q p := by
  have h := kip_pull orth_mirror (soft_Lag q p) hu
  rw [show oPull mirror (Lag q p) = _ from funext (Lag_mirror q p)] at h
  exact h

theorem cf_lightConj (hu : SoftZ u) (p q) :
    cf (lightConj u) p q = conj (cf u p q) := by
  have e : lightConj (Lag p q) = Lag p q := funext fun y => by
    rw [lightConj, Lag_reflect, starRingEnd_self_apply]
  rw [cf, cf, ← kip_lightConj (soft_Lag ..) hu, e]

theorem light_iff (hu : SoftZ u) : Light u ↔ lightConj u = u :=
  ⟨fun h => cf_ext (soft_lightConj hu) hu fun p q _ _ => (cf_lightConj hu p q).trans (h p q),
    fun h p q => by rw [← cf_lightConj hu, h]⟩

theorem Light.reflect (l : Light u) (hu : SoftZ u) (y) :
    u (Point.reflect y) = conj (u y) :=
  let h : conj (u (Point.reflect y)) = u y := congrFun ((light_iff hu).mp l) y
  by rw [← h, starRingEnd_self_apply]

theorem Light.M (l : Light u) (hu : SoftZ u) : Light (Point.M u) :=
  fun _ _ => by rw [cf_M hu]; apply l

theorem Spin.M (sp : Spin m u) (hu : SoftZ u) : Spin (-m) (Point.M u) :=
  fun p q h => by
    rw [cf_M hu] at h
    rw [← sp q p h, neg_sub]

theorem cf_turn (hu : SoftZ u) (θ p q) :
    cf (oPull (turn θ) u) p q = KC.phase (θ*(p-q)) * cf u p q := by
  have h := kip_pull (orth_turn θ) (soft_Lag p q) hu
  have e : oPull (turn θ) (Lag p q) = KC.phase (θ*(p-q)) • Lag p q :=
    funext (Lag_turn _ _ _)
  rw [e, kip2_smul_left, KC.conj_phase] at h
  rw [cf, cf, ← h, ← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul]

theorem Spin.turn (sp : Spin m u) (hu : SoftZ u) (θ y) :
    u (Point.turn θ y) = KC.phase (θ*m) * u y :=
  have h : oPull (Point.turn θ) u = KC.phase (θ*m) • u :=
    cf_ext (soft_pull (orth_turn _) hu) (hu.const_mul _) fun p q _ _ => by
      rw [cf_turn hu, cf_smul]
      by_cases k : cf u p q = 0
      · rw [k, mul_zero, mul_zero]
      rw [sp p q k]
  congrFun h y

theorem spin_iff (hu : SoftZ u) :
    Spin m u ↔ ∀ θ y, u (turn θ y) = KC.phase (θ*m) * u y := by
  refine ⟨fun sp => sp.turn hu, fun h p q k => ?_⟩
  by_contra he
  apply k
  refine cancel_phase _ (sub_ne_zero.mpr he) _ fun θ => ?_
  have e : oPull (turn θ) u = KC.phase (θ*m) • u := funext (h θ)
  rw [mul_sub θ _ m, sub_eq_neg_add, KC.phase_add, mul_assoc, ← cf_turn hu, e,
    cf_smul, ← mul_assoc, ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_mul]

end

theorem abs_z (y : Y) : (z y).abs = knorm y := by
  rw [KC.abs, knorm, dot_z, mul_comm, KC.mul_conj, KC.ofK_re]

theorem z_arr (a b : K) : z (arr2 a b) = ↑b + KC.I * ↑a := rfl

theorem phase_exists (w : KC) : ∃ θ, ↑w.abs * KC.phase θ = w := by
  have h : Moderate (Complex.arg (rep w)) :=
    (Moderate.const Real.pi).of_bound (.of_abs_le
      (.of_forall ((Complex.abs_arg_le_pi _).trans (le_abs_self _))))
  obtain ⟨θ,l⟩ := h.exists_value
  exact ⟨θ, (((Reads.rep w).norm.ofK.mul l.phase).congr
    (.of_forall (Complex.norm_mul_exp_arg_mul_I _))).uniq (Reads.rep w)⟩

theorem turn_exists (y : Y) :
    ∃ θ, turn θ (arr2 0 (knorm y)) = y := by
  obtain ⟨θ,h⟩ := phase_exists (z y)
  refine ⟨θ, z_inj ?_⟩
  rw [z_turn, z_arr, KC.ofK_zero, mul_zero, add_zero, mul_comm, ← abs_z, h]

section
variable [LinChangeTheory] [IntegrationTheory] [KIPTheory] [ModeTheory] [RotateTheory] [QuadTheory]

theorem Spin.rad (sp : Spin 0 u) (hu : SoftZ u) (y) :
    u y = u (arr2 0 (knorm y)) := by
  obtain ⟨θ,h⟩ := turn_exists y
  have e := sp.turn hu θ (arr2 0 (knorm y))
  rw [h, mul_zero, KC.phase_zero, one_mul] at e
  exact e

theorem spin_zero_iff (hu : SoftZ u) :
    Spin 0 u ↔ ∀ x y, pairZ x x = pairZ y y → u x = u y := by
  constructor
  · intro sp x y h
    rw [sp.rad hu x, sp.rad hu y, knorm, h]; rfl
  · intro h
    refine (spin_iff hu).mpr fun θ y => ?_
    rw [mul_zero, KC.phase_zero, one_mul]
    exact h _ _ (orth_turn θ y y)

theorem Spin.real (sp : Spin 0 u) (hu : SoftZ u) (l : Light u) (y) :
    conj (u y) = u y :=
  (l.reflect hu y).symm.trans ((spin_zero_iff hu).mp sp _ _ (orth_reflect y y))

theorem Spin.cart (sp : Spin 1 u) (hu : SoftZ u) (y) :
    ↑(knorm y) * u y = z y * u (arr2 0 (knorm y)) := by
  obtain ⟨θ,h⟩ := turn_exists y
  have e := sp.turn hu θ (arr2 0 (knorm y))
  have e' := z_turn (arr2 0 (knorm y)) θ
  rw [h, mul_one] at e
  rw [h, z_arr, KC.ofK_zero, mul_zero, add_zero] at e'
  rw [e, e', ← mul_assoc, mul_comm _ (KC.phase θ)]

end

/-! ## Expansion

Work on any sufficiently large finite square of the lattice.
This is convenient even for liftability questions: all the
modes involved then have a common bandwidth bound.
-/

variable {B : K} {w : ℝ}

abbrev row (B : K) := gridBoxZ 0 B
abbrev square (B : K) := gridBoxZ (0,0) (B,B)

theorem mem_row : p ∈ (row B).set ↔ Occ p ∧ p ≤ B := by
  rw [mem_gridBoxZ_set_k]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩, fun h => ⟨h.1.int,h.1.nn,h.2⟩⟩

theorem mem_square {x} :
    x ∈ (square B).set ↔ x.1 ∈ (row B).set ∧ x.2 ∈ (row B).set := by
  rw [gridBoxZ_set_prod]
  rfl

def Fits (B : K) (u : Orbital) : Prop :=
  ∀ p q, cf u p q ≠ 0 → p ≤ B ∧ q ≤ B

theorem Fits.mem (h : Fits B u) (ne : cf u p q ≠ 0) : (p,q) ∈ (square B).set :=
  let ⟨i,j⟩ := valid_cf ne
  let ⟨a,b⟩ := h p q ne
  mem_square.mpr ⟨mem_row.mpr ⟨i,a⟩,mem_row.mpr ⟨j,b⟩⟩

theorem Fits.mono (h : Fits B u) {C} (hC : B ≤ C) : Fits C u :=
  fun p q ne =>
    let ⟨i,j⟩ := h p q ne
    ⟨i.trans hC, j.trans hC⟩

theorem dial_row (l : Price (-2*w) B) (h : p ∈ (row B).set) : Dial w p :=
  let ⟨i,r⟩ := mem_row.mp h
  ⟨i.int, l.of_le i.nn r⟩

theorem dial1 (l : Price (-2*w) B) {x} (h : x ∈ (square B).set) : Dial w x.1 :=
  dial_row l (mem_square.mp h).1

theorem dial2 (l : Price (-2*w) B) {x} (h : x ∈ (square B).set) : Dial w x.2 :=
  dial_row l (mem_square.mp h).2

theorem budget (B : K) : ∀ᶠ w in atTop, Price (-2*w) B :=
  let ⟨a,h⟩ := exists_price B
  (eventually_ge_atTop (a / -2)).mono fun _ l =>
    h.mono ((div_le_iff_of_neg' (by norm_num : (-2:ℝ) < 0)).mp l)

variable [ModeTheory]

theorem band_iff (hu : SoftZ u) (hw : 0 ≤ w) :
    Band w u ↔ ∀ p q, cf u p q ≠ 0 → Price (-2*w) p ∧ Price (-2*w) q := by
  rw [band_iff_kCoeff hU hu hw]
  exact ⟨fun h p q ne =>
    have l := h (arr2 p q) ne
    ⟨l 0,l 1⟩,
    fun h x ne => by
      rw [cf_pi] at ne
      obtain ⟨a,b⟩ := h _ _ ne
      rw [← plane_eta x]; exact price_arr a b⟩

theorem fits_of_band (hu : Band w u) (hw : 0 ≤ w) :
    Fits (mon (-2*w-1)) u := fun _ _ ne =>
  let ⟨a,b⟩ := (band_iff hu.softZ hw).mp hu _ _ ne
  ⟨(le_abs_self _).trans ((a.high (sub_one_lt _)).abs_lt_mon.le),
    (le_abs_self _).trans ((b.high (sub_one_lt _)).abs_lt_mon.le)⟩

theorem eventually_fits (hu : SoftZ u) : ∀ᶠ B in atTop, Fits B u := by
  obtain ⟨w,h,l⟩ := (hu.bands.and (eventually_ge_atTop 0)).exists
  exact (eventually_ge_atTop _).mono fun _ => (fits_of_band h l).mono

section

theorem lifts_square (hu : SoftZ u) (B) :
    LiftsOn (Function.uncurry (cf u)) (square B).set := by
  obtain ⟨_, h⟩ := exists_modeBand_kCoeff hU hu
  exact h.lifts.comp (U := (square B).set) (f := fun y : K × K => arr2 y.1 y.2) (by oclear)
    (fun _ hx =>
      ((mem_row.mp (mem_square.mp hx).1).1.mode (mem_row.mp (mem_square.mp hx).2).1).cartInt)

theorem clear_square (hw : 0 ≤ w) (l : Price (-2*w) B) :
    ClearOn w (Function.uncurry Lag) (square B).set :=
  clear_Lag (.fst .id) (.snd .id) hw (fun _ => dial1 l) (fun _ => dial2 l)

def synth (B : K) (c : K → K → KC) : Orbital :=
  oint (square B) fun x => c x.1 x.2 • Lag x.1 x.2

variable [IntegrationTheory] [GenericTheory]
variable {c : K → K → KC}

theorem soft_synth (l : LiftsOn (Function.uncurry c) (square B).set) :
    SoftZ (synth B c) :=
  let ⟨_,h,b⟩ := ((eventually_ge_atTop 0).and (budget B)).exists
  ((clear_square h b).csmul l).band_oint.softZ

variable [KIPTheory]

theorem kip_synth (hu : Lifts u) (l : LiftsOn (Function.uncurry c) (square B).set) :
    kip2 u (synth B c) =
      ∫ᶻ x, c x.1 x.2 * kip2 u (Lag x.1 x.2) ∂square B :=
  let ⟨_,h,b⟩ := ((eventually_ge_atTop 0).and (budget B)).exists
  (((clear_square h b).csmul l).kip2_oint hu).trans
    (integralZ_congr fun _ _ => kip2_smul_right ..)

theorem cf_synth (l : LiftsOn (Function.uncurry c) (square B).set)
    (supp : ∀ p q, Occ p → Occ q → c p q ≠ 0 → p ≤ B ∧ q ≤ B)
    (hp : Occ p) (hq : Occ q) : cf (synth B c) p q = c p q := by
  rw [cf, kip_synth (soft_Lag ..).lifts l]
  have z (x : K × K) (h : x ≠ (p,q)) :
      c x.1 x.2 * kip2 (Lag p q) (Lag x.1 x.2) = 0 := by
    rw [← cf, cf_Lag hp hq, ite_eq_right (fun k => h (Prod.ext k.1.symm k.2.symm)), mul_zero]
  by_cases e : (p,q) ∈ (square B).set
  · refine (gridBoxZ_eq_single e (fun x _ => z x)).trans ?_
    change c p q * _ = _
    rw [kip_Lag_self hp hq, mul_one]
  · have he : c p q = 0 := by
      by_contra h
      obtain ⟨a,b⟩ := supp _ _ hp hq h
      exact e (mem_square.mpr ⟨mem_row.mpr ⟨hp,a⟩,mem_row.mpr ⟨hq,b⟩⟩)
    rw [he]
    refine (integralZ_congr ?_).trans (integralZ_zero _)
    exact fun x hx => z x (ne_of_mem_of_not_mem hx e)

theorem expansion (hu : SoftZ u) (h : Fits B u) :
    synth B (cf u) = u :=
  cf_ext (soft_synth (lifts_square hu B)) hu fun _ _ =>
    cf_synth (lifts_square hu B) (fun p q _ _ => h p q)

theorem eval (hu : SoftZ u) (h : Fits B u) (y) :
    u y = ∫ᶻ x, cf u x.1 x.2 * Lag x.1 x.2 y ∂square B :=
  congrFun (expansion hu h).symm y

theorem parseval (hu : SoftZ u) (hv : SoftZ v) (h : Fits B v) :
    kip2 u v = ∫ᶻ x, conj (cf u x.1 x.2) * cf v x.1 x.2 ∂square B := by
  have e := kip_synth hu.lifts (lifts_square hv B)
  rw [expansion hv h] at e
  exact e.trans (integralZ_congr fun _ _ => by rw [cf, cf, kip2_conj_symm, mul_comm])

end

theorem lifts_diag (hu : SoftZ u) (B) :
    LiftsOn (fun n => cf u n n) (row B).set :=
  (lifts_square hu B).comp (f := fun x : K => (x,x)) (U := (row B).set)
    (.pair .id .id) (fun _ hx => mem_square.mpr ⟨hx,hx⟩)

variable [IntegrationTheory]

omit [ModeTheory] in
theorem diag_square {f : K × K → KC} (l : LiftsOn f (square B).set)
    (h : ∀ x ∈ (square B).set, x.1 ≠ x.2 → f x = 0) :
    integralZ (square B) f = ∫ᶻ n, f (n,n) ∂row B :=
  (gridBoxZ_prod l).trans <| integralZ_congr fun n hn =>
    gridBoxZ_eq_single hn fun k hk ne => h (n,k) (mem_square.mpr ⟨hn,hk⟩) ne.symm

variable [GenericTheory] [KIPTheory]

theorem norm_parseval (hu : SoftZ u) (h : Fits B u) :
    knorm2 u ^ 2 = ∫ᶻ x, (cf u x.1 x.2).abs ^ 2 ∂square B := by
  apply KC.ofK_injective
  rw [← hu.integrableZ.kip2_self, parseval hu hu h, coe_integralZ]
  exact integralZ_congr fun _ _ => by rw [mul_comm, KC.mul_conj, KC.sq_abs]

theorem parseval_rad (hu : SoftZ u) (hv : SoftZ v) (h : Fits B v) (sp : Spin 0 v) :
    kip2 u v = ∫ᶻ n, conj (cf u n n) * cf v n n ∂row B :=
  (parseval hu hv h).trans <| diag_square ((lifts_square hu B).conj.mul (lifts_square hv B))
    fun _ _ ne => mul_eq_zero_of_right _ (of_not_not fun e => ne (sub_eq_zero.mp (sp _ _ e)))

theorem eval_zero [RotateTheory] [QuadTheory] (hu : SoftZ u) (h : Fits B u) :
    u 0 = ↑amp * ∫ᶻ n, cf u n n ∂row B := by
  obtain ⟨_,hw,b⟩ := ((eventually_ge_atTop 0).and (budget B)).exists
  have l : LiftsOn (fun x => cf u x.1 x.2 * Lag x.1 x.2 0) (square B).set :=
    (lifts_square hu B).mul ((clear_square hw b).eval (.const 0))
  rw [eval hu h, diag_square l (fun x _ he => by rw [Lag_origin_vanish he, mul_zero]),
    ← integralZ_const_mul_c]
  refine integralZ_congr fun n hn => ?_
  change cf u n n * Lag n n 0 = _
  rw [Lag_origin (mem_row.mp hn).1, mul_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

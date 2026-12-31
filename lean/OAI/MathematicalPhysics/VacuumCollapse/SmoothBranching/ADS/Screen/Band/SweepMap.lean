module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SweepBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearSentinel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.BridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Geometry of the bands

ADS qscreen. Shared by the matched solver and inner-band tilt analysis.
Though the inner and outer bands do not cover the domain, price testing
on them suffices; see the sentinel principle for matched profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Wave Wave.Lab Echo Kin Hear Band
open scoped Matrix
variable [Request] [Design] [Block] [Loom]

/- Internal file of the solver; use uniform contract contexts. -/

set_option linter.unusedSectionVars false

open scoped ZoomCalc.KGrow

structure World (R : Range) (j D : ℝ) : Prop extends Budget R.k D where
  valid : R.Valid j

variable {R : Range} {j D : ℝ} {x y : KV 4}

theorem pm : 0 < ftn := mon_pos _
theorem small : 2 * ftn < 1 := by kgrow []

theorem full : Mass ftn := .inl rfl
theorem front : Mass 0 := .inr rfl

open HearWork

theorem field_shell : fieldSet ftn = fieldShell ftn := field_ftn

theorem back : fieldSet ftn ⊆ fieldSet 0 :=
  fun _ h => ⟨h.1, by rw [mul_zero]; exact h.1.le, h.2.2⟩

theorem field0 (hx : x ∈ outerBand D) : x ∈ fieldSet 0 :=
  ⟨hx.2.1, by rw [mul_zero]; exact hx.2.1.le, hx.1⟩

theorem srad_eq (x : KV 4) : srad x = krad (space x) := by
  rw [srad, ← krad_sq, K.sqrt_sq (krad_nonneg _)]
  rfl

theorem rho_eq (x : KV 4) : rhoDisk x = 2 * srad x := by rw [srad_eq]; rfl

theorem rho_price (hx : x ∈ kTube) : Price 0 (rhoDisk x) := by
  rw [tube_iff] at hx
  unfold rhoDisk
  kgrow [krad_nonneg (space x), hx]

theorem inv_srad (hy : 3 ≤ srad y) : Price 0 (srad y)⁻¹ := by kgrow [hy]

theorem z_sub {p} (hp : 0 < p) (hx : Price p (rhoDisk x)) :
    Price (2*p) (kZ x - 1) := by
  unfold rhoDisk at hx
  rw [kZ, KSph.factor, ← krad_sq]
  generalize krad (space x) = r at *
  have hn : 1 + r^2 ≠ 0 := by positivity
  have e : 2 / (1+r^2) - 1 - 1 = (-2 * r^2) / (1+r^2) := by
    field_simp
    ring
  rw [e]
  zprice [hp, hx]

theorem wall (hr : R.Valid j) (hx : 1 ≤ rhoDisk x) :
    1 ≤ xRat R.P.s j x := by
  unfold xRat
  kgrow [hx, high_b hr (x 0), b_pos hr (x 0)]

theorem max_budget {k} (h : k ≤ (s 488 : ℝ)) :
    Budget k (s 500) := ⟨by price [h], le_rfl⟩

theorem buffer_max (hr : R.Valid j) :
    Price (-((s 500 : ℝ) / 10)) R.T := hr.buffer_price.mono (by price [])

namespace World
variable (w : World R j D)
include w

theorem k0 : 0 ≤ R.k := k_nonneg w.valid
theorem k10 : 10 * R.k < D := by price [w.low]
theorem k2 : 2 * R.k < D := by price [w.k10, w.k0]
theorem pos : 0 < D := by price [w.k0, w.k2]
theorem hz : (c 132 : ℝ) * haze ≤ D := by price [w.low, w.k0]
theorem wd : 10 * R.w < D := by price [w.hz, w.valid.width_hi]
theorem slot : (c 150 : ℝ) * D < lumen := by price [w.high]

theorem buffer (h : Price (-(D/10)) R.T) : High (-D) R.T :=
  h.high (by price [w.pos])

theorem heat {j'} (hj : Heat j') : World R j' D :=
  ⟨w.toBudget, { w.valid with heat := hj }⟩

/-! ### Outer band -/

theorem out (hx : x ∈ outerBand D) : x ∈ fieldSet ftn :=
  ⟨hx.2.1, by kgrow [hx.2.1, hx.2.2, w.high], hx.1⟩

theorem far (hx : x ∈ outerBand D) : 4*ftn < rhoDisk x := by
  kgrow [hx.2.1, hx.2.2, w.high]

theorem outer_y (h : Price (-(D/10)) R.T) (hx : x ∈ outerBand D) :
    Price (life - 2*D) (yRat ftn R.T x) := by
  unfold yRat
  zprice [h, hx.2.2, w.pos]

theorem outer_of (hx : x ∈ kTube) (hl : ¬ High 0 (xRat R.P.s j x)) :
    x ∈ outerBand D := by
  refine ⟨hx, (lit w.valid full hl).2.1, ?_⟩
  unfold xRat at hl
  zprice [hl, inv_b w.valid (x 0), j_lt w.valid, w.k2]

theorem outer_hot (hx : x ∈ kTube) (hl : 1 ≤ xRat R.P.s j x) :
    x ∈ outerBand D :=
  w.outer_of hx (by kgrow [hl])

theorem outer_wall (hx : x ∈ kTube) (hl : 1 ≤ rhoDisk x) :
    x ∈ outerBand D :=
  w.outer_hot hx (wall w.valid hl)

/-! ### Inner band -/

theorem cabin_test : cabin ⊆ innerBand D := by
  intro y hy
  exact ⟨hy.1, by kgrow [hy.1, hy.2, w.pos]⟩

theorem seating : Seating ftn R.Q := ⟨pm, w.valid.axes⟩

variable [BridgeTheory]

theorem ship : Transfer ftn R.Q := transfer w.seating

theorem rho_lab (y) : rhoDisk (toLab ftn R.Q y) = ftn * srad y := by
  rw [rho_eq, w.ship.lab_srad]; ring

theorem srad_cabin (x) : srad (toCabin ftn R.Q x) = rhoDisk x / ftn := by
  rw [rho_eq, w.ship.cabin_srad]; ring

theorem time_lab (y) : toLab ftn R.Q y 0 = ftn * y 0 := by rw [w.ship.toLab_eq]; rfl

theorem screen (hy : 3 ≤ srad y) : 3 * ftn ≤ rhoDisk (toLab ftn R.Q y) := by
  rw [w.rho_lab, mul_comm 3]
  exact mul_le_mul_of_nonneg_left hy pm.le

theorem back_screen (hx : 3 * ftn ≤ rhoDisk x) : 3 ≤ srad (toCabin ftn R.Q x) := by
  rw [w.srad_cabin]
  exact (le_div_iff₀ pm).mpr hx

theorem rho_in (hy : y ∈ innerBand D) :
    Price (life - D) (rhoDisk (toLab ftn R.Q y)) := by
  rw [w.rho_lab]
  zprice [hy.2]

theorem into (hy : y ∈ innerBand D) :
    toLab ftn R.Q y ∈ fieldSet ftn := by
  have hp : 0 < 3 * ftn := mul_pos (by norm_num) pm
  exact ⟨hp.trans_le (w.screen hy.1), w.screen hy.1,
    tube_high ((w.rho_in hy).high (by price [w.high]))⟩

theorem inner_x (hy : y ∈ innerBand D) :
    Price (life - 2*D) (xRat R.P.s j (toLab ftn R.Q y)) := by
  unfold xRat
  zprice [w.rho_in hy, inv_b w.valid (toLab ftn R.Q y 0), j_lt w.valid, w.k2]

theorem x_hi (hy : y ∈ innerBand D) :
    High 0 (xRat R.P.s j (toLab ftn R.Q y)) :=
  (w.inner_x hy).high (by price [w.high])

theorem mask_in (hy : y ∈ innerBand D) :
    mask R.P.s j (toLab ftn R.Q y) = 0 :=
  mask_zero (w.x_hi hy)

theorem spot (hy : y ∈ innerBand D) :
    toLab ftn R.Q y ∈ R.spot ftn j :=
  ⟨(field_thru R _ (w.into hy)).1, (w.x_hi hy).price⟩

theorem in_z (hy : y ∈ innerBand D) :
    Price (2*(life-D)) (kZ (toLab ftn R.Q y) - 1) :=
  z_sub (by price [w.high]) (w.rho_in hy)

theorem z_exact (hy : y ∈ innerBand D) :
    ExactPrice 0 (kZ (toLab ftn R.Q y)) := by
  zprice [w.in_z hy, w.high]

theorem neutral {v} {g : LabTen} (hg : R.Full j v g)
    (hy : y ∈ innerBand D) (θ) :
    g θ (toLab ftn R.Q y) = g 0 (toLab ftn R.Q y) :=
  hg.mantle.neutral _ (w.spot hy) θ

theorem cabin_inner (hx : x ∈ fieldSet ftn) (hi : Price (-D) (rhoDisk x / ftn)) :
    toCabin ftn R.Q x ∈ innerBand D :=
  ⟨w.back_screen hx.2.1, by rwa [w.srad_cabin]⟩

/-- Inner band test. The price hypothesis is only at phase zero. -/
theorem test_in {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] [Reps A B] {v q} {f : TField A}
    (hf : R.Full j v f) (hin : ∀ y ∈ innerBand D, Price q (f 0 (toLab ftn R.Q y)))
    (hx : x ∈ fieldSet ftn) (hi : Price (-D) (rhoDisk x / ftn)) (θ) :
    Price q (f θ x) := by
  have hy := w.cabin_inner hx hi
  rw [← w.ship.lab_cabin x, hf.mantle.neutral _ (w.spot hy) θ]
  exact hin _ hy

end World

structure Hall (R : Range) (j D : ℝ) : Prop extends World R j D where
  cost : Price (-(D/10)) R.T

theorem max_hall (h : R.Valid j) : Hall R j (s 500) :=
  ⟨⟨max_budget h.ceiling, h⟩, buffer_max h⟩

namespace Hall
variable (w : Hall R j D)
include w

theorem heat {j'} (hj : Heat j') : Hall R j' D :=
  ⟨w.toWorld.heat hj, w.cost⟩

theorem dark : High (-D) R.T := w.buffer w.cost

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B] {v q : ℝ} {f : TField A}

theorem test [HearTheory] [BridgeTheory]
    (hf : R.Full j v f)
    (ho : ∀ θ, ∀ x ∈ outerBand D, Price q (f θ x))
    (hi : ∀ y ∈ innerBand D, Price q (f 0 (toLab ftn R.Q y))) :
    R.Full j q f :=
  hf.sentinel w.valid full w.k2 (fun _ => w.dark) fun θ x hx ht =>
    ht.elim (fun h => ho θ x ⟨hx.2.2, hx.1, h⟩)
      (fun h => w.test_in hf hi hx h.2 θ)

variable [ArcTheory] [KmanTheory] [Neck.ExpansionTheory] {j' : ℝ}

theorem test_hot [BridgeTheory]
    (hf : R.Full j v f) (h : Heat j') (hj : j < j')
    (ho : ∀ θ, ∀ x ∈ outerBand D, 1 ≤ xRat R.P.s j' x → Price q (f θ x))
    (hi : ∀ y ∈ innerBand D, Price q (f 0 (toLab ftn R.Q y))) :
    R.Full j q f :=
  hf.sentinelHeat w.valid full w.k2 (fun _ => w.dark) hj fun θ x hx ht =>
    ht.elim (fun h' => ho θ x ((w.heat h).outer_hot hx.2.2 h') h')
      (fun h' => w.test_in hf hi hx h'.2 θ)

theorem test_hot_front
    (hf : R.Front j v f) (h : Heat j') (hj : j < j')
    (ho : ∀ θ, ∀ x ∈ outerBand D, 1 ≤ xRat R.P.s j' x → Price q (f θ x)) :
    R.Front j q f :=
  hf.sentinelHeat w.valid front w.k2 (fun _ => w.dark) hj fun θ x hx ht =>
    ht.elim (fun h' => ho θ x ((w.heat h).outer_hot hx.2.2 h') h')
      (fun h' => (h'.1 rfl).elim)

end Hall

/-! ### Tensor transformations -/

abbrev Ten := KMat 4 4

/-- Pull both covariant indices. -/
def wrap (A : Ten) : Ten →ₗ[K] Ten where
  toFun X := Aᵀ * X * A
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by rw [mul_smul_comm, smul_mul_assoc]; rfl

theorem wrap_id (X) : wrap 1 X = X := by
  change (1 : Ten)ᵀ * _ * _ = _
  rw [Matrix.transpose_one, one_mul, mul_one]

theorem wrap_apply (A X) : wrap A X = Aᵀ * X * A := rfl

theorem wrap_wrap (A B X) : wrap A (wrap B X) = wrap (B*A) X := by
  simp only [wrap_apply, Matrix.transpose_mul, mul_assoc]

theorem wrap_tr (A X) : wrap Aᵀ X = A * X * Aᵀ := by
  rw [wrap_apply, Matrix.transpose_transpose]

theorem wrap_symm (A) {X : Ten} (h : X.IsSymm) : (wrap A X).IsSymm := by
  rw [Matrix.IsSymm, wrap_apply, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, h.eq, mul_assoc]

theorem wrap_price {A X} {v} (h : Price 0 A) (hx : Price v X) :
    Price v (wrap A X) := by rw [wrap_apply]; zprice [h, hx]

theorem wrap_iso {A B} (ha : Price 0 A) (hb : Price 0 B) (h : A*B = 1)
    {X v} : Price v (wrap A X) ↔ Price v X :=
  ⟨fun hx => by simpa only [wrap_wrap, h, wrap_id] using wrap_price hb hx, wrap_price ha⟩

theorem fromLab_apply (R g y) :
    fromLab R g y =
      (kZ (toLab ftn R.Q y) ^ 2)⁻¹ • wrap (cabinMat R.Q) (g 0 (toLab ftn R.Q y)) := rfl

theorem fromLoad_apply (R f y) :
    fromLoad R f y =
      ((ftn^2/8) * kZ (toLab ftn R.Q y)^2) •
        wrap ((cabinMat R.Q)⁻¹ᵀ) (f 0 (toLab ftn R.Q y)) := by rw [wrap_tr]; rfl

theorem fromLab_zero (R) :
    fromLab R (0) = 0 := by
  funext y
  simp only [Pi.zero_apply, fromLab_apply, map_zero, smul_zero]

theorem fromLab_add (R g h) :
    fromLab R (g + h) = fromLab R g + fromLab R h := by
  funext y
  simp only [Pi.add_apply, fromLab_apply, map_add, smul_add]

theorem fromLab_sub (R g h) :
    fromLab R (g - h) = fromLab R g - fromLab R h := by
  funext y
  simp only [Pi.sub_apply, fromLab_apply, map_sub, smul_sub]

theorem fromLab_neg (R g) :
    fromLab R (-g) = -fromLab R g := by
  funext y
  simp only [Pi.neg_apply, fromLab_apply, map_neg, smul_neg]

theorem fromLab_smul (R) (a : K) (g) :
    fromLab R (a • g) = a • fromLab R g := by
  funext y
  simp only [Pi.smul_apply, fromLab_apply, map_smul]
  rw [smul_comm]

theorem fromLoad_zero (R) :
    fromLoad R (0) = 0 := by
  funext y
  simp only [Pi.zero_apply, fromLoad_apply, map_zero, smul_zero]

theorem fromLoad_add (R g h) :
    fromLoad R (g + h) = fromLoad R g + fromLoad R h := by
  funext y
  simp only [Pi.add_apply, fromLoad_apply, map_add, smul_add]

theorem fromLoad_sub (R g h) :
    fromLoad R (g - h) = fromLoad R g - fromLoad R h := by
  funext y
  simp only [Pi.sub_apply, fromLoad_apply, map_sub, smul_sub]

theorem fromLoad_neg (R g) :
    fromLoad R (-g) = -fromLoad R g := by
  funext y
  simp only [Pi.neg_apply, fromLoad_apply, map_neg, smul_neg]

theorem fromLoad_smul (R) (a : K) (g) :
    fromLoad R (a • g) = a • fromLoad R g := by
  funext y
  simp only [Pi.smul_apply, fromLoad_apply, map_smul]
  rw [smul_comm]

namespace World

variable [BridgeTheory] (w : World R j D)
include w

theorem det : IsUnit (cabinMat R.Q).det := by
  rw [w.ship.cabin_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem inv_mul : (cabinMat R.Q)⁻¹ * cabinMat R.Q = 1 :=
  Matrix.nonsing_inv_mul _ w.det

theorem mul_inv : cabinMat R.Q * (cabinMat R.Q)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ w.det

theorem lab_price (hy : y ∈ innerBand D) {v g} :
    Price v (fromLab R g y) ↔ Price v (g 0 (toLab ftn R.Q y)) := by
  obtain ⟨ha, hb⟩ := w.ship.cabin_price
  rw [fromLab_apply, ← wrap_iso ha hb w.mul_inv (X := g 0 _)]
  zprice [w.z_exact hy]

theorem load_price (hy : y ∈ innerBand D) {v f} :
    Price v (fromLoad R f y) ↔ Price (v - 2*life) (f 0 (toLab ftn R.Q y)) := by
  obtain ⟨ha, hb⟩ := w.ship.cabin_price
  have ha' : Price 0 (cabinMat R.Q)ᵀ := by zprice [ha]
  have hb' : Price 0 (cabinMat R.Q)⁻¹ᵀ := by zprice [hb]
  have h : (cabinMat R.Q)⁻¹ᵀ * (cabinMat R.Q)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, w.mul_inv, Matrix.transpose_one]
  rw [fromLoad_apply, ← wrap_iso hb' ha' h (X := f 0 _)]
  zprice [w.z_exact hy]

end World

/-! ### Inversion symmetry -/

abbrev mirror : Ten →ₗ[K] Ten := wrap mirDisk

theorem mirDisk_t : mirDiskᵀ = mirDisk := Matrix.diagonal_transpose _

theorem mirror_apply (X) : mirror X = mirDisk * X * mirDisk := by
  rw [mirror, wrap_apply, mirDisk_t]

theorem time_parity (x) : parity x 0 = x 0 := rfl

theorem space_parity (x) : space (parity x) = -space x := rfl

theorem ksp_parity (x) : ksp (parity x) = -ksp x := rfl

theorem parity_ktx (t z) : parity (ktx t z) = ktx t (-z) := rfl

theorem srad_parity (x) : srad (parity x) = srad x := by
  rw [srad_eq, space_parity, krad_neg, ← srad_eq]

theorem rho_parity (x) : rhoDisk (parity x) = rhoDisk x := by
  rw [rho_eq, srad_parity, ← rho_eq]

theorem z_parity (x) : kZ (parity x) = kZ x := by
  simp only [kZ, KSph.factor, space_parity, neg_dotProduct, dotProduct_neg, neg_neg]

theorem mask_parity (s j x) : mask s j (parity x) = mask s j x := by
  simp only [mask, xRat, rho_parity, time_parity]

theorem parity_field {m} (hx : x ∈ fieldSet m) : parity x ∈ fieldSet m :=
  ⟨(rho_parity x).symm ▸ hx.1,
   (rho_parity x).symm ▸ hx.2.1,
   by rw [tube_iff, space_parity, krad_neg]; exact tube_iff.mp hx.2.2⟩

theorem parityM_eq : parityM = mirDisk := by
  rw [parityM, keta, Matrix.diagonal_neg, mirDisk]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

theorem even_iff {X x} : EvenAt X x ↔ X (parity x) = mirror (X x) := by
  rw [mirror_apply, EvenAt, parityM_eq]

theorem invt_iff {f U} : InvtT f U ↔ ∀ θ, ∀ x ∈ U, f θ (parity x) = mirror (f θ x) := by
  simp only [mirror_apply]
  exact ⟨fun h θ x hx => by
            rw [← parts x]
            rw [parity_ktx]
            exact h θ (x 0) (space x) (by rwa [parts]),
         fun h θ t z hx => h _ _ hx⟩

def Fixed (A : Ten) : Prop := A * mirDisk = mirDisk * A

theorem Fixed.wrap_mirror {A} (ha : Fixed A) (X) :
    wrap A (mirror X) = mirror (wrap A X) := by
  rw [mirror, wrap_wrap, wrap_wrap, ha]

theorem Fixed.tr {A} (ha : Fixed A) : Fixed Aᵀ := by
  rw [Fixed, ← mirDisk_t, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ha]

theorem cabin_fixed (Q) : Fixed (cabinMat Q) := by
  have dt' (j : Fin 3) : dt j.succ = 0 := by fin_cases j <;> rfl
  rw [Fixed, mirDisk]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [cabinMat, dt', ktx]

namespace World

variable [BridgeTheory] (w : World R j D)
include w

theorem cabin_inv_fixed : Fixed (cabinMat R.Q)⁻¹ := by
  let C := cabinMat R.Q
  change C⁻¹ * mirDisk = mirDisk * C⁻¹
  calc C⁻¹ * mirDisk
   _ = C⁻¹ * (mirDisk * (C * C⁻¹)) := by rw [w.mul_inv, mul_one]
   _ = _ := by rw [← mul_assoc mirDisk, ← cabin_fixed, mul_assoc C,
                    ← mul_assoc, w.inv_mul, one_mul]

theorem cabin_parity (x) : toCabin ftn R.Q (parity x) = parity (toCabin ftn R.Q x) := by
  rw [w.ship.toCabin_eq, w.ship.toCabin_eq, parity_ktx, time_parity, ksp_parity,
      Matrix.mulVec_neg, smul_neg]

theorem lab_parity (y) : toLab ftn R.Q (parity y) = parity (toLab ftn R.Q y) := by
  rw [w.ship.toLab_eq, w.ship.toLab_eq, parity_ktx, time_parity, ksp_parity,
      Matrix.mulVec_neg, smul_neg]

end World

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band

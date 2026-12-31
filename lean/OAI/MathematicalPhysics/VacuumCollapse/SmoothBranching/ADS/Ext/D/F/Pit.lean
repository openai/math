module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Frozen algebra at the pocket

The polarization and slice algebra we use for an emission-lane inversion.
We leave wavelengths in the momentum itself. The slice is fixed once
the frame has been given; momentum only changes which vectors in the
slice are used as transverse polarizations. This file spells out the
tests, coordinates and pointwise identities for the preconditioner,
based on `SW` (in particular the symbol/transport identities).

We take a frame matrix with columns `forward`, `back`,
and an ordered screen pair, metric `g`, inverse `u`. Test slice: tensors
annihilating the fixed null vector `back`. There is no positivity or
reality condition on `g` here.

* Off shell we invert with `virtualTop` and the inverse square.
* For near-null momentum P the normal form instead uses a *comparison*
  null covector p (`nullify`), and principal term
  `μ B² symbol(g,u,p)`, where B is `P(back)`. p is genuinely null if B≠0,
  whether or not P is.
* Two coordinates on slice tensors, `read`, are independent of p.
  Their split `write` is pure transverse-traceless for p; it
  incorporates momentum pitch. The other four polarizations can be dealt
  with by `SW.complement`.

The sign convention for the Gram pairing between the null
directions is −1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pit

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open SW EE
open scoped Matrix

variable {R : Type} [Field R]

/-- Slice vector. -/
def back (E : Mat R) : Vec R := E.col 1

/-- Reference momentum for tests against the slice. -/
def pivot (g E : Mat R) : Vec R := -(g *ᵥ E.col 0)

/-- Frame screen vectors. -/
def screen (E : Mat R) (i : Fin 2) : Vec R := E.col (if i = 0 then 2 else 3)

/-- Scale, the coefficient applying P to the back null vector. -/
def gain (E : Mat R) (P : Vec R) : R := P ⬝ᵥ back E

/-- Pitch components. -/
def pitch (E : Mat R) (P : Vec R) (i : Fin 2) : R :=
  (P ⬝ᵥ screen E i) / gain E P

/-- Transverse vectors. -/
def wing (E : Mat R) (P : Vec R) (i : Fin 2) : Vec R :=
  screen E i - pitch E P i • back E

/-- Screen co-frame. -/
def co (g E : Mat R) (P : Vec R) (i : Fin 2) : Vec R :=
  g *ᵥ wing E P i

/-- Plus and cross polarizations. -/
def pol (g E : Mat R) (P : Vec R) : Fin 2 → Mat R := pols (co g E P)

/-- Write polarized components into a field. -/
def write (g E : Mat R) (P : Vec R) (t : Lane R) : Mat R :=
  writeTT (pol g E P) t

/-- Momentum normalized for virtual inversion. -/
def normalized (E : Mat R) (P : Vec R) : Vec R :=
  (gain E P)⁻¹ • P

variable [CharZero R]

/-- Read two TT components independent of pitch. -/
def read (E : Mat R) (h : Mat R) : Lane R := fun i =>
  half * if i = 0 then
      screen E 0 ⬝ᵥ (h *ᵥ screen E 0) - screen E 1 ⬝ᵥ (h *ᵥ screen E 1)
    else
      screen E 0 ⬝ᵥ (h *ᵥ screen E 1) + screen E 1 ⬝ᵥ (h *ᵥ screen E 0)

/-- Null, normalized comparison momentum. -/
def nullify (g u E : Mat R) (P : Vec R) : Vec R :=
  normalized E P - (half * sq u (normalized E P)) • (g *ᵥ back E)

/-- Background frame assumptions. -/
structure Gram (g u E : Mat R) : Prop where
  symm : g.IsSymm
  inv : g * u = 1
  table : Eᵀ * g * E = Geo.Meridian.nullGram

theorem half_eq : (half : R) = 2⁻¹ := by rw [half, map_inv₀, map_ofNat]

theorem linear_read (E : Mat R) : IsLinearMap R (Pit.read E) where
  map_add x y := by
    ext i
    simp only [Pit.read, Matrix.add_mulVec, dotProduct_add, Pi.add_apply]
    split <;> ring
  map_smul c x := by
    ext i
    simp only [Pit.read, Matrix.smul_mulVec, dotProduct_smul, Pi.smul_apply, smul_eq_mul]
    split <;> ring

omit [CharZero R] in
theorem linear_write (g E : Mat R) (P : Vec R) : IsLinearMap R (write g E P) :=
  lin_writeTT _

variable {g u E : Mat R} {P : Vec R}

namespace Gram

variable (G : Gram g u E)
include G

section
omit [CharZero R]

theorem inv' : u * g = 1 := mul_eq_one_comm.mp G.inv

theorem lower_raise (v) : g *ᵥ (u *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, G.inv, Matrix.one_mulVec]

theorem raise_lower (v) : u *ᵥ (g *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, G.inv', Matrix.one_mulVec]

theorem symm' : u.IsSymm := by
  rw [← Matrix.inv_eq_right_inv G.inv]
  exact G.symm.inv

omit G in
theorem swap {m : Mat R} (hm : m.IsSymm) (v w) :
    v ⬝ᵥ (m *ᵥ w) = (m *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hm.eq]

theorem table_entry (i j) :
    E.col i ⬝ᵥ (g *ᵥ E.col j) = Geo.Meridian.nullGram i j := by
  rw [← G.table, mul_assoc]
  rfl

theorem pivot_dot : pivot g E ⬝ᵥ back E = 1 := by
  rw [pivot, back, neg_dotProduct, ← swap G.symm, G.table_entry]
  exact neg_neg _

theorem back_dot : back E ⬝ᵥ (g *ᵥ back E) = 0 := G.table_entry _ _

theorem screen_dot (i) : screen E i ⬝ᵥ (g *ᵥ back E) = 0 := by
  fin_cases i <;> exact G.table_entry _ _

theorem screen_pair (i j) :
    screen E i ⬝ᵥ (g *ᵥ screen E j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> exact G.table_entry _ _

theorem wing_dot (P) (i) :
    wing E P i ⬝ᵥ (g *ᵥ back E) = 0 := by
  rw [wing, sub_dotProduct, G.screen_dot, smul_dotProduct, G.back_dot, smul_zero, sub_zero]

theorem co_dot (P) (i) : co g E P i ⬝ᵥ back E = 0 :=
  (swap G.symm _ _).symm.trans (G.wing_dot ..)

theorem co_pair (P) (i j) :
    co g E P i ⬝ᵥ (u *ᵥ co g E P j) = if i = j then 1 else 0 := by
  nth_rw 2 [co]
  rw [G.raise_lower, wing, dotProduct_sub, dotProduct_smul,
    G.co_dot, smul_zero, sub_zero, dotProduct_comm, co, wing, Matrix.mulVec_sub,
    Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, G.screen_dot, smul_zero, sub_zero,
    G.screen_pair]
  simp only [eq_comm]

omit G in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pit.normalized_dot (h : gain E P ≠ 0) :
    normalized E P ⬝ᵥ back E = 1 := by
  rw [normalized, smul_dotProduct]
  exact inv_mul_cancel₀ h

end

theorem nullify_dot (h : gain E P ≠ 0) :
    nullify g u E P ⬝ᵥ back E = 1 := by
  rw [nullify, sub_dotProduct, normalized_dot h, smul_dotProduct, dotProduct_comm, G.back_dot,
    smul_zero, sub_zero]

theorem nullify_sq (h : gain E P ≠ 0) :
    sq u (nullify g u E P) = 0 := by
  rw [SW.sq]
  nth_rw 1 [nullify]
  rw [sub_dotProduct, smul_dotProduct, ← swap G.symm, G.lower_raise,
    dotProduct_comm (back E), G.nullify_dot h,
    nullify, Matrix.mulVec_sub, Matrix.mulVec_smul, G.raise_lower, dotProduct_sub,
    dotProduct_smul, normalized_dot h, smul_eq_mul, mul_one, half_eq, SW.sq]
  ring

theorem nullify_screen (P) (i) :
    nullify g u E P ⬝ᵥ screen E i = pitch E P i := by
  rw [nullify, sub_dotProduct, smul_dotProduct, dotProduct_comm (g *ᵥ _), G.screen_dot,
    smul_zero, sub_zero, normalized, smul_dotProduct, pitch, div_eq_inv_mul]
  rfl

theorem co_ray (h : gain E P ≠ 0) (i) :
    co g E P i ⬝ᵥ (u *ᵥ nullify g u E P) = 0 := by
  rw [co, ← swap G.symm, G.lower_raise, dotProduct_comm, wing, dotProduct_sub,
    G.nullify_screen, dotProduct_smul, G.nullify_dot h, smul_eq_mul, mul_one, sub_self]

omit G [CharZero R] in
private theorem complete (hinv : g * u = 1) (hs : u.IsSymm)
    {p r : Vec R} {c : Fin 2 → Vec R}
    (pp : p ⬝ᵥ (u *ᵥ p) = 0) (rr : r ⬝ᵥ (u *ᵥ r) = 0) (pr : p ⬝ᵥ (u *ᵥ r) = 1)
    (cp : ∀ i, c i ⬝ᵥ (u *ᵥ p) = 0) (cr : ∀ i, c i ⬝ᵥ (u *ᵥ r) = 0)
    (cc : ∀ i j, c i ⬝ᵥ (u *ᵥ c j) = if i = j then 1 else 0) :
    ∑ i, Matrix.vecMulVec (c i) (c i) = g - sym p r := by
  let A : Mat R := Matrix.of ![r,p,c 0,c 1]
  let B : Mat R := Matrix.of ![p,r,c 0,c 1]
  have e : A * (u * Bᵀ) = 1 := by
    ext i j
    change A i ⬝ᵥ (u *ᵥ B j) = _
    fin_cases i <;> fin_cases j
    · rw [swap hs, dotProduct_comm]; exact pr
    · exact rr
    · rw [swap hs, dotProduct_comm]; exact cr 0
    · rw [swap hs, dotProduct_comm]; exact cr 1
    · exact pp
    · exact pr
    · rw [swap hs, dotProduct_comm]; exact cp 0
    · rw [swap hs, dotProduct_comm]; exact cp 1
    · exact cp 0
    · exact cr 0
    · exact cc 0 0
    · exact cc 0 1
    · exact cp 1
    · exact cr 1
    · exact cc 1 0
    · exact cc 1 1
  have eg : g = Bᵀ * A := by
    rw [← one_mul (Bᵀ * A), ← hinv, mul_assoc, ← mul_assoc u, mul_eq_one_comm.mp e, mul_one]
  rw [eg, Fin.sum_univ_two, eq_sub_iff_add_eq', ← add_assoc]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  rfl

/-- Pitched screen. -/
theorem coframe (h : gain E P ≠ 0) :
    Coframe g u (nullify g u E P) (back E) (co g E P) := by
  refine ⟨G.co_dot _, G.co_ray h, G.co_pair _, ?_⟩
  rw [SW.screen, partner, SW.sq, G.back_dot, mul_zero, zero_smul, sub_zero]
  refine complete G.inv G.symm' (G.nullify_sq h) ?_ ?_ (G.co_ray h) ?_ (G.co_pair _)
  · rw [G.raise_lower, dotProduct_comm, G.back_dot]
  · rw [G.raise_lower, G.nullify_dot h]
  · intro i; rw [G.raise_lower, G.co_dot]

theorem setup (h : gain E P ≠ 0) :
    Setup g u (nullify g u E P) (back E) :=
  ⟨G.symm, G.inv, G.nullify_dot h⟩

omit [CharZero R] in
theorem setup_normalized (h : gain E P ≠ 0) :
    Setup g u (normalized E P) (back E) :=
  ⟨G.symm, G.inv, normalized_dot h⟩

theorem frame [SW.Theory] (h : gain E P ≠ 0) :
    Frame u (nullify g u E P) (back E) (pol g E P) :=
  SW.Theory.frame_pols (G.setup h) (G.nullify_sq h) (G.coframe h)

end Gram

omit [CharZero R] in
theorem pair_square (x y : Vec R) (h) :
    pair (Matrix.vecMulVec x y) h = x ⬝ᵥ (h *ᵥ y) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, pair, Matrix.vecMulVec_apply]
  simp only [mul_assoc, mul_comm (y _) (h ..)]

variable {X : Mat R}

omit [CharZero R] in
theorem pair_ext {Y : Mat R} (h : ∀ Z, pair Z X = pair Z Y) : X = Y := by
  ext i j
  simpa only [pair_square, single_dotProduct, Matrix.mulVec_single, one_mul,
    Pi.smul_apply, Matrix.col_apply, MulOpposite.op_one, one_smul] using
    h (Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1))

namespace Gram
variable (G : Gram g u E)
include G

omit [CharZero R] in
private theorem co_pairing (s : Slice (back E) X) (P) (i j) :
    pair (raise u (Matrix.vecMulVec (co g E P i) (co g E P j))) X =
      screen E i ⬝ᵥ (X *ᵥ screen E j) := by
  simp only [co]
  rw [raise, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, G.symm'.eq,
    G.raise_lower, G.raise_lower, pair_square]
  simp only [wing]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, s.2, smul_zero, sub_zero, sub_dotProduct,
    smul_dotProduct, swap s.1 (back E), s.2, zero_dotProduct, smul_zero, sub_zero]

theorem to_read (s : Slice (back E) X) (P) :
    readTT u (pol g E P) X = Pit.read E X := by
  ext i
  simp only [readTT, pol, pols, Pit.read]
  split
  · rw [raise_sub, sub_pair, G.co_pairing s, G.co_pairing s]
  · have e (v w : Vec R) : sym v w = Matrix.vecMulVec v w + Matrix.vecMulVec w v := rfl
    rw [e, raise_add, add_pair, G.co_pairing s, G.co_pairing s]

variable [SW.Theory]

theorem tt (h : gain E P ≠ 0) (t) :
    TT u (nullify g u E P) (back E) (write g E P t) :=
  (G.frame h).tt_writeTT t

theorem read_write (h : gain E P ≠ 0) (t) :
    Pit.read E (write g E P t) = t := by
  rw [← G.to_read (G.tt h t).slice P]
  exact (G.frame h).read_write t

end Gram

/-! ## Pointwise maps of the preconditioner

For the tests we use a reference covector (`pivot`). Vanishing
is independent of its choice. -/

section
variable [SW.Theory]

theorem test_iff {p v : Vec R} (h : p ⬝ᵥ v = 1) (f) :
    test p v f = 0 ↔ ∀ X, Slice v X → pair X f = 0 := by
  constructor
  · intro e Y s
    rw [← SW.Theory.cut_slice p s, SW.Theory.pair_cut, e, pair_zero]
  · intro g
    apply pair_ext
    intro Z
    rw [← SW.Theory.pair_cut, g _ (SW.Theory.slice_cut h _), pair_zero]

theorem test_change {p p' v : Vec R} (h : p ⬝ᵥ v = 1) (h' : p' ⬝ᵥ v = 1) (f) :
    test p v f = 0 ↔ test p' v f = 0 := by rw [test_iff h, test_iff h']

theorem test_slice {p : Vec R} (v) (s : Slice p X) :
    test p v X = X := by
  have e := SW.Theory.test_decomp p v X s.1
  rw [SW.sq, s.2, dotProduct_zero, mul_zero, zero_smul, sub_self, (lin_sym _).map_zero,
    add_zero] at e
  exact e

end

theorem virtualTop_zero {p v : Vec R} {f} (h : test p v f = 0) (g) :
    virtualTop g p v f = 0 := by
  simp only [virtualTop, h, raise_zero, pair_zero, mul_zero, zero_smul, sub_self,
    (lin_cut _ _).map_zero]

theorem complement_zero {p v : Vec R} {f} (h : test p v f = 0) (g) :
    complement g p v f = 0 := by
  rw [← (lin_complement g p v).map_zero]
  simp only [complement, h, (lin_test _ _).map_zero]

/-- Off-shell backsolve. d is `μ B²`. -/
def off (d : R) (g u E : Mat R) (P : Vec R) (f : Mat R) : Mat R :=
  (-(d * sq u (normalized E P))⁻¹) • virtualTop g (normalized E P) (back E) f

/-- The complementary part. -/
def compress (d : R) (g u E : Mat R) (P : Vec R) (f : Mat R) : Mat R :=
  (-d⁻¹) • complement g (nullify g u E P) (back E) f

/-- The transverse read of a **source** f. The normalization s accounts
for factors `i μ` and a longitudinal speed scale. -/
def ears (s : R) (g E : Mat R) (P : Vec R) (f : Mat R) : Lane R :=
  fun j => (half / s) * pair (pol g E P j) f

/-- Insertion as a transverse source. -/
def feed (s : R) (g u E : Mat R) (P : Vec R) (t : Lane R) : Mat R :=
  s • raise u (write g E P t)

theorem linear_off (d : R) (g u E) (P) : IsLinearMap R (off d g u E P) where
  map_add _ _ := by rw [off, off, off, (lin_virtualTop _ _ _).map_add, smul_add]
  map_smul _ _ := by rw [off, off, (lin_virtualTop _ _ _).map_smul, smul_comm]

theorem linear_compress (d : R) (g u E) (P) : IsLinearMap R (compress d g u E P) where
  map_add _ _ := by rw [compress, compress, compress, (lin_complement _ _ _).map_add, smul_add]
  map_smul _ _ := by rw [compress, compress, (lin_complement _ _ _).map_smul, smul_comm]

theorem linear_ears (s : R) (g E) (P) : IsLinearMap R (ears s g E P) where
  map_add _ _ := by
    ext i
    rw [Pi.add_apply, ears, ears, ears, pair_add, mul_add]
  map_smul _ _ := by
    ext i
    rw [Pi.smul_apply, ears, ears, pair_smul, mul_left_comm, smul_eq_mul]

omit [CharZero R] in
theorem linear_feed (s : R) (g u E) (P) : IsLinearMap R (feed s g u E P) where
  map_add _ _ := by rw [feed, feed, feed, (linear_write ..).map_add, raise_add, smul_add]
  map_smul _ _ := by rw [feed, feed, (linear_write ..).map_smul, raise_smul, smul_comm]

omit [CharZero R] in
theorem square_normalized (h : gain E P ≠ 0) (u) (μ) :
    μ * gain E P ^ 2 * sq u (normalized E P) = μ * sq u P := by
  rw [normalized, SW.sq, SW.sq, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  field_simp

variable [SW.Theory] {d s : R}

theorem slice_off (h : gain E P ≠ 0) (d g u f) :
    Slice (back E) (off d g u E P f) :=
  SW.Theory.slice_virtual (normalized_dot h) g _ f

namespace Gram
variable (G : Gram g u E)
include G

/-- Frozen inversion off shell. -/
theorem test_off_iff (h : gain E P ≠ 0) (q : d * sq u (normalized E P) ≠ 0)
    (sX : Slice (back E) X) (f) :
    test (pivot g E) (back E) (d • symbol g u (normalized E P) X + f) = 0 ↔
      X = off d g u E P f := by
  rw [test_change G.pivot_dot (normalized_dot h)]
  constructor
  · intro z
    have e := virtualTop_zero z g
    rw [(lin_virtualTop ..).map_add, (lin_virtualTop ..).map_smul,
      SW.Theory.virtualTop_symbol (G.setup_normalized h) sX.1, SW.Theory.cut_slice _ sX,
      smul_smul, add_comm, add_eq_zero_iff_eq_neg] at e
    rw [off, e, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ q, neg_smul, one_smul, neg_neg]
  · intro e
    rw [(lin_test ..).map_add, (lin_test ..).map_smul, SW.Theory.test_symbol G.symm G.inv _ _ sX.1,
      e, off, (symbol_linear ..).map_smul, SW.Theory.symbol_virtualTop (G.setup_normalized h),
      smul_comm d, smul_smul d, smul_smul, neg_mul, inv_mul_cancel₀ q, neg_smul, one_smul,
      neg_add_cancel]

theorem slice_compress (h : gain E P ≠ 0) (d f) :
    Slice (back E) (compress d g u E P f) :=
  (SW.Theory.slice_complement (G.nullify_dot h) g f).smul _

theorem read_compress (h : gain E P ≠ 0) (d f) :
    Pit.read E (compress d g u E P f) = 0 := by
  rw [← G.to_read (G.slice_compress h ..) P, compress]
  ext i
  rw [readTT, pair_smul, SW.Theory.pair_tt_complement (G.setup h) (G.nullify_sq h)
    ((G.frame h).tt i), mul_zero, mul_zero, Pi.zero_apply]

theorem ears_feed (h : gain E P ≠ 0) (s0 : s ≠ 0) (t) :
    ears s g E P (feed s g u E P t) = t := by
  ext i
  rw [ears, feed, pair_smul, ← mul_assoc, div_mul_cancel₀ _ s0, pair_raise G.symm']
  exact congrFun ((G.frame h).read_write t) i

theorem slice_feed (h : gain E P ≠ 0) (s t) :
    Slice (nullify g u E P) (feed s g u E P t) := by
  refine Slice.smul ⟨raise_isSymm G.symm' (G.tt h t).1.1, ?_⟩ _
  rw [raise, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (G.tt h t).2.1,
    Matrix.mulVec_zero]

theorem complement_feed (h : gain E P ≠ 0) (s t) :
    complement g (nullify g u E P) (back E) (feed s g u E P t) = 0 := by
  apply pair_ext
  intro Z
  rw [← SW.Theory.complement_pair (G.setup h) (G.nullify_sq h), pair_zero, feed, pair_smul,
    pair_comm, SW.Theory.pair_tt_complement (G.setup h) (G.nullify_sq h) (G.tt h t), mul_zero]

theorem symbol_compress (h : gain E P ≠ 0) (ds : d ≠ 0) (s0 : s ≠ 0) (f) :
    d • symbol g u (nullify g u E P) (compress d g u E P f) =
      feed s g u E P (ears s g E P f) - test (nullify g u E P) (back E) f := by
  rw [compress, (symbol_linear ..).map_smul,
    SW.Theory.symbol_complement (G.setup h) (G.nullify_sq h) (G.frame h),
    smul_smul, mul_neg, mul_inv_cancel₀ ds, neg_smul, one_smul, neg_sub, feed, write, writeTT]
  simp only [Fin.sum_univ_two, raise_add, raise_smul, smul_add, smul_smul, ears,
    ← mul_assoc, mul_div_cancel₀ _ s0]

/-- The six tests are equivalent to four complementary equations
and the two transverse equations. Here t represents freedom to insert a
transverse source (we use this for end conditions). -/
theorem test_compress_iff (h : gain E P ≠ 0) (ds : d ≠ 0) (s0 : s ≠ 0)
    (sX : Slice (back E) X) (f t) :
    test (pivot g E) (back E)
        (d • symbol g u (nullify g u E P) X + f - feed s g u E P t) = 0 ↔
      X = compress d g u E P f + write g E P (Pit.read E X) ∧ ears s g E P f = t := by
  rw [test_change G.pivot_dot (G.nullify_dot h)]
  constructor
  · intro z
    constructor
    · have e := complement_zero z g
      rw [(lin_complement g _ _).map_sub, (lin_complement ..).map_add, (lin_complement ..).map_smul,
        G.complement_feed h, sub_zero,
        SW.Theory.complement_symbol (G.setup h) (G.nullify_sq h) (G.frame h) sX.1,
        SW.Theory.cut_slice _ sX, G.to_read sX, add_comm, add_eq_zero_iff_eq_neg] at e
      rw [compress, e, smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ ds, neg_smul, one_smul,
        neg_neg, write, sub_add_cancel]
    · ext i
      have e := (test_iff (G.nullify_dot h) _).mp z _ ((G.frame h).tt i).slice
      rw [pair_sub, pair_add, pair_smul, SW.Theory.pair_tt_symbol (G.setup h) (G.nullify_sq h)
        ((G.frame h).tt i) sX.1, mul_zero, zero_add, sub_eq_zero] at e
      rw [ears, e]
      exact congrFun (G.ears_feed h s0 t) i
  · rintro ⟨e,a⟩
    have k (y) := (SW.Theory.symbol_eq_zero (G.setup h) (G.nullify_sq h)
      (G.tt h y).slice).mpr (G.tt h y)
    rw [(lin_test _ (back E)).map_sub, (lin_test ..).map_add, (lin_test ..).map_smul,
      SW.Theory.test_symbol G.symm G.inv _ _ sX.1, test_slice _ (G.slice_feed h ..),
      e, (symbol_linear ..).map_add, k, add_zero, G.symbol_compress h ds s0, a, sub_add_cancel,
      sub_self]

end Gram

/-! ## Frozen transport term

Consider `linDensity` on an oscillatory jet with momentum P, acting on
a field `write t`. After subtracting the principal term (which here
uses Q = B p in place of P), next pick out the cross term in the
second derivative, using Q and the polarized part of the envelope
derivative `dy = write (dt)`. Its transverse read is a diagonal
transport by the ray of Q. That is the identity below; we will bound the
rest of the jet directly.

This needs the subprincipal transport identity of `SW` only at
a zero of the section, so connection terms do not enter.
-/

/-- The cross derivative block with momentum Q. -/
def strand (ι : R) (Q : Vec R) (dy : Fin 4 → Mat R) (i j : Fin 4) : Mat R :=
  ι • (Q i • dy j + Q j • dy i)

omit [SW.Theory] in
theorem principal (us : u.IsSymm) (xs : X.IsSymm)
    (Λ μ g dg ddg) (B : R) (p) :
    linDensity Λ μ g u dg ddg 0 0 (plane (B • p) X) =
      (μ * B^2) • symbol g u p X := by
  have e : plane (B • p) X = (B ^ 2) • plane p X := by
    funext i j
    simp only [plane, Pi.smul_apply, smul_smul, smul_eq_mul]
    congr 1
    ring
  have h := (linDensity_linear Λ μ g u dg ddg).smul (B^2) 0 0 (plane p X)
  rw [smul_zero, smul_zero, linDensity_plane _ _ _ us _ _ _ xs] at h
  rw [e, h, smul_smul, mul_comm]

omit [SW.Theory] in
theorem strand_mid (Λ μ : R) (g u dg ddg) (ι B : R) (p) (dy) :
    linDensity Λ μ g u dg ddg 0 0 (strand ι (B • p) dy) =
      (ι * B * μ) • mid g u 0 p 0 0 dy := by
  have a dd :
      linDensity Λ μ g u dg ddg 0 0 dd = μ • linDensity 0 1 g u 0 0 0 0 dd := by
    simp only [linDensity_dd, linEinstein_dd, linRicci_dd, mul_one, smul_smul]
    rw [mul_comm]
  have e : strand ι (B • p) dy = (ι * B) • strand 1 p dy := by
    funext i j
    rw [strand, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, strand,
      one_smul, mul_smul, smul_add B, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul]
  have b := (linDensity_linear Λ μ g u dg ddg).smul (ι * B) 0 0 (strand 1 p dy)
  rw [smul_zero, smul_zero] at b
  rw [e, b, a, smul_smul, mid]
  have e' : strand 1 p dy = fun i j => p i • dy j + p j • dy i := by
    funext i j; rw [strand, one_smul]
  simp only [e', smul_zero, zero_add]
  rfl

theorem Gram.ears_strand (G : Gram g u E) (h : gain E P ≠ 0)
    {ι μ τ : R} (hi : ι ≠ 0) (hm : μ ≠ 0) (ht : τ ≠ 0)
    (Λ dg ddg) (dt : Fin 4 → Lane R) :
    let Q := gain E P • nullify g u E P
    ears (-(2 * ι * μ * τ)) g E P (linDensity Λ μ g u dg ddg 0 0
        (strand ι Q (fun i => write g E P (dt i)))) =
      ∑ i, ((u *ᵥ Q) i / τ) • dt i := by
  let dy := fun i => write g E P (dt i)
  have k i : TT u (nullify g u E P) (back E) (dy i) := G.tt h _
  have stays' : stays u 0 (nullify g u E P) 0 0 dy :=
    fun i => by rw [(k i).2.1, Matrix.zero_mulVec, add_zero]
  dsimp only
  ext j
  have a := SW.Theory.mid_conn (G.setup h) (G.nullify_sq h) (G.frame h)
    (fun _ => Matrix.isSymm_zero) (tt_zero ..) (fun i => (k i).1.1) stays' (one_mul _)
    0 0 0 dt (by rw [(lin_writeTT _).map_zero, smul_zero])
    (fun i => by rw [(lin_writeTT _).map_zero, (lin_writeTT _).map_zero, smul_zero, zero_add,
      one_smul, zero_add]; rfl) (gain E P / τ) j
  rw [mul_one, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at a
  rw [strand_mid, ears, pair_smul, ← mul_assoc]
  have eq : half / -(2 * ι * μ * τ) * (ι * gain E P * μ) =
      -(half * half) * (gain E P / τ) := by rw [half_eq]; field_simp
  rw [eq]
  refine a.trans ?_
  rw [Finset.mul_sum, Finset.sum_apply, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

end

/-! ## Regularity of the pointwise formulas

We need the algebraic blocks in many different contexts, e.g. as
expressions in analytic germs, or having integral prices, or respecting
an equivalence or conjugation. To reuse proofs we simply test if they
work in an arbitrary ring of scalar functions (containing one half).
The tests will also isolate all singular denominators.
-/

section

open SW EE
open scoped Matrix

/-- A stock of admissible coefficient functions. -/
structure Stock (R Z : Type) [Field R] [CharZero R] where
  has : (Z → R) → Prop
  zero : has fun _ => 0
  add {a b} : has a → has b → has fun z => a z + b z
  neg {a} : has a → has fun z => -(a z)
  one : has fun _ => 1
  mul {a b} : has a → has b → has fun z => a z * b z
  half : has fun _ => EE.half

namespace Stock

variable {R Z : Type} [Field R] [CharZero R]
variable (A : Stock R Z)

abbrev vec {ι : Type} (v : Z → ι → R) := ∀ i, A.has (fun z => v z i)

abbrev mat (M : Z → Mat R) := ∀ i j, A.has (fun z => M z i j)

theorem sub {a b} (ha : A.has a) (hb : A.has b) :
    A.has (fun z => a z - b z) := by
  simp only [sub_eq_add_neg]
  exact A.add ha (A.neg hb)

theorem sum {ι : Type} {s : Finset ι} {a : Z → ι → R}
    (h : A.vec a) : A.has (fun z => ∑ i ∈ s, a z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using A.zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using A.add (h i) ih

variable {x y : Z → Vec R} {M N : Z → Mat R}

theorem dot (hx : A.vec x) (hy : A.vec y) :
    A.has (fun z => x z ⬝ᵥ y z) :=
  A.sum (fun i => A.mul (hx i) (hy i))

theorem mv (hM : A.mat M) (hx : A.vec x) :
    A.vec (fun z => M z *ᵥ x z) :=
  fun i => A.dot (hM i) hx

theorem mm (hM : A.mat M) (hN : A.mat N) :
    A.mat (fun z => M z * N z) :=
  fun i j => A.dot (hM i) (fun k => hN k j)

theorem tp (hM : A.mat M) : A.mat (fun z => (M z)ᵀ) :=
  fun i j => hM j i

theorem mscale {a} (ha : A.has a) (hM : A.mat M) :
    A.mat (fun z => a z • M z) :=
  fun i j => A.mul ha (hM i j)

theorem pair (hM : A.mat M) (hN : A.mat N) :
    A.has (fun z => EE.pair (M z) (N z)) :=
  A.sum fun i => A.sum fun j => A.mul (hM i j) (hN i j)

theorem raise (hM : A.mat M) (hN : A.mat N) :
    A.mat (fun z => EE.raise (M z) (N z)) :=
  A.mm (A.mm hM hN) hM

theorem sym (hx : A.vec x) (hy : A.vec y) :
    A.mat (fun z => EE.sym (x z) (y z)) :=
  fun i j => A.add (A.mul (hx i) (hy j)) (A.mul (hy i) (hx j))

variable {g u E : Z → Mat R} {P : Z → Vec R}

theorem square (hu : A.mat u) (hx : A.vec x) :
    A.has (fun z => sq (u z) (x z)) :=
  A.dot hx (A.mv hu hx)

theorem proj (hx : A.vec x) (hy : A.vec y) :
    A.mat (fun z => SW.proj (x z) (y z)) := by
  intro i j
  have a : A.has (fun _ => (1 : Mat R) i j) := by
    rw [Matrix.one_apply]
    split
    · exact A.one
    · exact A.zero
  exact A.sub a (A.mul (hy i) (hx j))

theorem symm (hM : A.mat M) : A.mat (fun z => SW.symm (M z)) :=
  fun i j => A.mul A.half (A.add (hM i j) (hM j i))

theorem test (hx : A.vec x) (hy : A.vec y) (hM : A.mat M) :
    A.mat (fun z => SW.test (x z) (y z) (M z)) :=
  A.mm (A.mm (A.proj hx hy) (A.symm hM)) (A.tp (A.proj hx hy))

theorem cut (hx : A.vec x) (hy : A.vec y) (hM : A.mat M) :
    A.mat (fun z => SW.cut (x z) (y z) (M z)) :=
  A.mm (A.mm (A.tp (A.proj hx hy)) (A.symm hM)) (A.proj hx hy)

theorem virtualTop (hg : A.mat g) (hx : A.vec x) (hy : A.vec y) (hM : A.mat M) :
    A.mat (fun z => SW.virtualTop (g z) (x z) (y z) (M z)) :=
  let hz := A.test hx hy hM
  A.cut hx hy fun i j => A.sub (A.raise hg hz i j)
    (A.mul (A.mul A.half (A.pair hg hz)) (hg i j))

theorem complement (hg : A.mat g) (hx : A.vec x) (hy : A.vec y) (hM : A.mat M) :
    A.mat (fun z => SW.complement (g z) (x z) (y z) (M z)) :=
  let hr : A.vec (fun z => partner (g z) (x z) (y z)) := fun i =>
    A.sub (A.mv hg hy i) (A.mul (A.mul A.half (A.square hg hy)) (hx i))
  let he : A.mat (fun z => SW.screen (g z) (x z) (y z)) := fun i j =>
    A.sub (hg i j) (A.sym hx hr i j)
  let hz := A.test hx hy hM
  A.cut hx hy fun i j =>
    A.add (A.sub (A.mul (A.mul A.half (A.pair he hz)) (A.mul (hr i) (hr j)))
      (A.sym hr (A.mv he (A.mv hz hr)) i j)) (A.mul (A.mul A.half (A.square hz hr)) (he i j))

theorem back (hE : A.mat E) :
    A.vec (fun z => Pit.back (E z)) :=
  fun i => hE i 1

theorem screen (hE : A.mat E) (i) :
    A.vec (fun z => Pit.screen (E z) i) :=
  fun _ => hE _ _

theorem pivot (hg : A.mat g) (hE : A.mat E) :
    A.vec (fun z => Pit.pivot (g z) (E z)) :=
  fun i => A.neg (A.mv hg (fun k => hE k 0) i)

theorem gain (hE : A.mat E) (hP : A.vec P) :
    A.has (fun z => Pit.gain (E z) (P z)) :=
  A.dot hP (A.back hE)

theorem read (hE : A.mat E) (hM : A.mat M) :
    A.vec (fun z => Pit.read (E z) (M z)) := by
  intro i
  simp only [Pit.read]
  have d i j := A.dot (A.screen hE i) (A.mv hM (A.screen hE j))
  split
  · exact A.mul A.half (A.sub (d ..) (d ..))
  · exact A.mul A.half (A.add (d ..) (d ..))

theorem nullify (hg : A.mat g) (hu : A.mat u) (hE : A.mat E)
    (hp : A.vec (fun z => normalized (E z) (P z))) :
    A.vec (fun z => Pit.nullify (g z) (u z) (E z) (P z)) :=
  fun i => A.sub (hp i)
    (A.mul (A.mul A.half (A.square hu hp)) (A.mv hg (A.back hE) i))

theorem pitch (hE : A.mat E) (hp : A.vec (fun z => normalized (E z) (P z))) (i) :
    A.has (fun z => Pit.pitch (E z) (P z) i) := by
  simpa only [Pit.pitch, div_eq_inv_mul, normalized, smul_dotProduct, smul_eq_mul] using
    A.dot hp (A.screen hE i)

theorem co (hg : A.mat g) (hE : A.mat E) (hp : A.vec (fun z => normalized (E z) (P z))) (i) :
    A.vec (fun z => Pit.co (g z) (E z) (P z) i) :=
  A.mv hg fun j => A.sub (A.screen hE i j) (A.mul (A.pitch hE hp i) (A.back hE j))

theorem pol (hg : A.mat g) (hE : A.mat E) (hp : A.vec (fun z => normalized (E z) (P z))) (i) :
    A.mat (fun z => Pit.pol (g z) (E z) (P z) i) := by
  have c := A.co hg hE hp
  simp only [Pit.pol, pols]
  split
  · exact fun j k => A.sub (A.mul (c 0 j) (c 0 k)) (A.mul (c 1 j) (c 1 k))
  · exact A.sym (c 0) (c 1)

variable {d s : Z → R} {t : Z → Lane R}

theorem write (hg : A.mat g) (hE : A.mat E)
    (hp : A.vec (fun z => normalized (E z) (P z))) (ht : A.vec t) :
    A.mat (fun z => Pit.write (g z) (E z) (P z) (t z)) := by
  simp only [Pit.write, writeTT, Fin.sum_univ_two]
  exact fun i j =>
    A.add (A.mul (ht 0) (A.pol hg hE hp 0 i j)) (A.mul (ht 1) (A.pol hg hE hp 1 i j))

theorem off (hg : A.mat g) (hE : A.mat E) (hp : A.vec (fun z => normalized (E z) (P z)))
    (hd : A.has (fun z => (d z * sq (u z) (normalized (E z) (P z)))⁻¹))
    (hM : A.mat M) :
    A.mat (fun z => Pit.off (d z) (g z) (u z) (E z) (P z) (M z)) :=
  A.mscale (A.neg hd) (A.virtualTop hg hp (A.back hE) hM)

theorem compress (hd : A.has (fun z => (d z)⁻¹)) (hg : A.mat g) (hu : A.mat u) (hE : A.mat E)
    (hp : A.vec (fun z => normalized (E z) (P z))) (hM : A.mat M) :
    A.mat (fun z => Pit.compress (d z) (g z) (u z) (E z) (P z) (M z)) :=
  A.mscale (A.neg hd) (A.complement hg (A.nullify hg hu hE hp) (A.back hE) hM)

theorem feed (hs : A.has s) (hg : A.mat g) (hu : A.mat u) (hE : A.mat E)
    (hp : A.vec (fun z => normalized (E z) (P z))) (ht : A.vec t) :
    A.mat (fun z => Pit.feed (s z) (g z) (u z) (E z) (P z) (t z)) :=
  A.mscale hs (A.raise hu (A.write hg hE hp ht))

theorem ears (hs : A.has (fun z => (s z)⁻¹)) (hg : A.mat g) (hE : A.mat E)
    (hp : A.vec (fun z => normalized (E z) (P z))) (hM : A.mat M) :
    A.vec (fun z => Pit.ears (s z) (g z) (E z) (P z) (M z)) := by
  intro i
  simp only [Pit.ears, div_eq_mul_inv]
  exact A.mul (A.mul A.half hs) (A.pair (A.pol hg hE hp i) hM)

end Stock

/-! ## Application in the complex symbolic field

Prices of Pit primitives in the regime where geometry and normalized
momentum components cost only unit price.
-/

open ZoomCalc

variable [Zoom]

theorem price_half : Price 0 (EE.half : KC) := by
  rw [half_eq, ← one_add_one_eq_two]
  simpa using Price.complex ((1 + 1 : ℂ)⁻¹)

/-- Unit-price stock. -/
def integral : Stock KC Unit where
  has f := Price 0 (f ())
  zero := .zero
  add := Price.add
  neg := Price.neg
  one := .one
  mul h k := (h.mul k).mono (by simp)
  half := price_half

private theorem imat {M : Mat KC} (h : Price 0 M) :
    integral.mat (fun _ => M) := h

private theorem ivec {ι : Type} {v : ι → KC} (h : Price 0 v) :
    integral.vec (fun _ => v) := h

private theorem pmat {M : Unit → Mat KC} (h : integral.mat M) : Price 0 (M ()) := h

private theorem pvec {ι : Type} {v : Unit → ι → KC} (h : integral.vec v) : Price 0 (v ()) := h

variable {g u E : Mat KC} {P : Vec KC}

theorem price_back (hE : Price 0 E) : Price 0 (back E) :=
  pvec (integral.back (imat hE))

theorem price_pivot (hg : Price 0 g) (hE : Price 0 E) :
    Price 0 (pivot g E) :=
  pvec (integral.pivot (imat hg) (imat hE))

theorem price_co (hg : Price 0 g) (hE : Price 0 E) (hp : Price 0 (normalized E P)) :
    Price 0 (co g E P) :=
  fun i => pvec (integral.co (P := fun _ => P) (imat hg) (imat hE) (ivec hp) i)

theorem price_pol (hg : Price 0 g) (hE : Price 0 E) (hp : Price 0 (normalized E P)) :
    Price 0 (pol g E P) :=
  fun i => pmat (integral.pol (P := fun _ => P) (imat hg) (imat hE) (ivec hp) i)

theorem price_nullify (hg : Price 0 g) (hu : Price 0 u) (hE : Price 0 E)
    (hp : Price 0 (normalized E P)) :
    Price 0 (nullify g u E P) :=
  pvec (integral.nullify (P := fun _ => P) (imat hg) (imat hu) (imat hE) (ivec hp))

variable {p q : ℝ}

theorem price_scale {V W : Type}
    [AddCommGroup V] [Module KC V] [Prices V] [PriceSMul KC V]
    [AddCommGroup W] [Module KC W] [Prices W] [PriceSMul KC W]
    {f : V → W} {v : V} (hf : IsLinearMap KC f)
    (h : ∀ x, Price 0 x → Price 0 (f x)) (hv : Price p v) :
    Price p (f v) := by
  have e := (ExactPrice.mon p).ofK
  have k := h _ ((e.inv.price.smul hv).mono (neg_add_cancel p).ge)
  simpa only [hf.map_smul, smul_smul, mul_inv_cancel₀ e.low.ne_zero, one_smul, add_zero] using
    e.price.smul k
variable {M : Mat KC} {t : Lane KC} {v : Vec KC}

theorem price_read (hE : Price 0 E) (hM : Price p M) :
    Price p (Pit.read E M) :=
  price_scale (linear_read E) (fun _ h => pvec (integral.read (imat hE) (imat h))) hM

theorem price_write (hg : Price 0 g) (hE : Price 0 E)
    (hp : Price 0 (normalized E P)) (ht : Price p t) :
    Price p (write g E P t) :=
  price_scale (linear_write ..) (fun _ h => pmat (integral.write (P := fun _ => P)
    (imat hg) (imat hE) (ivec hp) (ivec h))) ht

theorem price_test (hP : Price 0 P) (hv : Price 0 v) (hM : Price p M) :
    Price p (test P v M) :=
  price_scale (lin_test ..) (fun _ h => pmat (integral.test (ivec hP) (ivec hv) (imat h))) hM

theorem price_virtualTop (hg : Price 0 g) (hP : Price 0 P) (hv : Price 0 v)
    (hM : Price p M) :
    Price p (virtualTop g P v M) :=
  price_scale (lin_virtualTop ..)
    (fun _ h => pmat (integral.virtualTop (imat hg) (ivec hP) (ivec hv) (imat h))) hM

theorem price_complement (hg : Price 0 g) (hP : Price 0 P) (hv : Price 0 v)
    (hM : Price p M) :
    Price p (complement g P v M) :=
  price_scale (lin_complement ..)
    (fun _ h => pmat (integral.complement (imat hg) (ivec hP) (ivec hv) (imat h))) hM
variable {d s : KC}

theorem price_off (hg : Price 0 g) (hE : Price 0 E)
    (hp : Price 0 (normalized E P)) (hd : Price q (d * sq u (normalized E P))⁻¹)
    (hM : Price p M) :
    Price (q + p) (off d g u E P M) :=
  hd.neg.smul (price_virtualTop hg hp (price_back hE) hM)

theorem price_compress (hd : Price q d⁻¹) (hg : Price 0 g) (hu : Price 0 u) (hE : Price 0 E)
    (hp : Price 0 (normalized E P)) (hM : Price p M) :
    Price (q + p) (compress d g u E P M) :=
  hd.neg.smul (price_complement hg (price_nullify hg hu hE hp) (price_back hE) hM)

theorem price_ears (hs : Price q s⁻¹) (hg : Price 0 g) (hE : Price 0 E)
    (hp : Price 0 (normalized E P)) (hM : Price p M) :
    Price (q + p) (ears s g E P M) := by
  intro i
  have h : Price p (pair (pol g E P i) M) := by
    apply Price.sum
    intro j _
    exact Price.sum fun k _ =>
      (((price_pol hg hE hp).apply i).entry j k |>.mul (hM.entry j k)).mono (zero_add _).ge
  rw [ears, div_eq_mul_inv]
  exact ((price_half.mul hs).mono (zero_add _).ge).mul h

theorem price_feed (hs : Price q s) (hg : Price 0 g) (hu : Price 0 u) (hE : Price 0 E)
    (hp : Price 0 (normalized E P)) (ht : Price p t) :
    Price (q + p) (feed s g u E P t) :=
  hs.smul (((hu.mul (price_write hg hE hp ht)).mul hu).mono (by simp))

end

open SW ZoomCalc
open scoped Matrix

section

variable {R S : Type} [Field R] [Field S]
variable (k : R →+* S)
variable (g u E : Mat R) (P : Vec R)

private theorem map_nullGram :
    Geo.Meridian.nullGram.map k = Geo.Meridian.nullGram := by
  have h : k (-1) = -1 := by rw [map_neg, map_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact map_zero k | exact map_one k | exact h

theorem Gram.map {g u E : Mat R} (G : Gram g u E) :
    Gram (g.map k) (u.map k) (E.map k) where
  symm := G.symm.map _
  inv := by rw [← Matrix.map_mul, G.inv, Matrix.map_one _ (map_zero k) (map_one k)]
  table := by
    change Eᵀ.map k * _ * _ = _
    rw [← Matrix.map_mul, ← Matrix.map_mul, G.table, map_nullGram]

theorem map_gain : k (gain E P) = gain (E.map k) (k ∘ P) := by
  simp only [gain, back, dotProduct, map_sum, map_mul]; rfl

theorem map_normalized :
    k ∘ normalized E P = normalized (E.map k) (k ∘ P) := by
  ext i
  simp only [normalized, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    map_gain]

theorem map_square : k (sq u P) = sq (u.map k) (k ∘ P) := by
  have e : k ∘ (u *ᵥ P) = u.map k *ᵥ k ∘ P := funext (k.map_mulVec u P)
  rw [SW.sq, k.map_dotProduct, e]; rfl

end

/-- Use the adapter in complex geometry. -/
theorem gram_frame [Geo.MeridianTheory] [Zoom] {g : Mat K} (hg : Geo.Meridian.Close g)
    (neg : Bool) :
    Gram (g.map KC.ofK) (g⁻¹.map KC.ofK) ((Geo.frame g neg).map KC.ofK) := by
  have k := Geo.MeridianTheory.isFrame hg neg
  have G : Gram g g⁻¹ (Geo.frame g neg) :=
    ⟨hg.symm, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr k.g_det), k.basis⟩
  exact G.map (algebraMap K KC)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pit

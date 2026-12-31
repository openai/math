module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Estimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Quadratic current of a wave band

Algebra, price estimates and axial averaging (`band_price`).

## Quadratic current

ADS `demit`: determining the compatible score up to a small error and
a stationary term; similarly for the jump score.

Algebra for reading off leading coefficients of the boundary expression
in the variation of the Lagrangian. Here we polarize it against the fast
part of the field. We only need the principal quadratic expression
(not even all of that: the term coming from varying volume drops out by
the TT relation). We calculate it on a pair of opposite waves with phase
variation. This is for gliders and E-waves alike.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped TensorRing.Gen

open EE
open scoped Matrix

variable {R ι : Type} [CommRing R] [Algebra ℚ R] [Fintype ι]

local notation "M" => Matrix ι ι R
local notation "Der" => ι → M

variable (j : ι)

/-- Polarize the leading contraction. -/
def cut (a b : M) (d : Der) : R :=
  -2 * ∑ x, ∑ y, (a x y * christ b d j x y - a j x * christ b d y x y)

theorem boundary_eq (μ : R) (u : M) (dg : Der) (h : M) (dh : Der) :
    boundary μ u dg h dh j =
      μ * (cut j u u dh + cut j u (linInv u h) dg) := by
  simp only [boundary, linChrist, cut, Pi.add_apply]
  tensor_ring over ℚ

theorem cut_left (b : M) (d : Der) : IsLinearMap R (cut j · b d) := by
  constructor
  · intro x y
    simp only [cut, Matrix.add_apply]
    tensor_ring over ℚ
  · intro r x
    simp only [cut, Matrix.smul_apply]
    tensor_ring over ℚ

theorem cut_mid (a : M) (d : Der) : IsLinearMap R (cut j a · d) := by
  constructor
  · intro x y
    simp only [cut, (christ_linear_left ..).map_add, Pi.add_apply]
    tensor_ring over ℚ
  · intro r x
    simp only [cut, (christ_linear_left ..).map_smul, Pi.smul_apply]
    tensor_ring over ℚ

theorem cut_right (a b : M) : IsLinearMap R (cut j a b) := by
  constructor
  · intro x y
    simp only [cut, (christ_linear ..).map_add, Pi.add_apply]
    tensor_ring over ℚ
  · intro r x
    simp only [cut, (christ_linear ..).map_smul, Pi.smul_apply]
    tensor_ring over ℚ

omit [Fintype ι] [Algebra ℚ R] in
def wave (k : ι → R) (h : M) : Der := fun l => k l • h

theorem cut_wave {a b h : M} (ha : a.IsSymm) (hb : b.IsSymm) (hh : h.IsSymm) (k : ι → R) :
    cut j a b (wave k h) =
      pair a h * (b *ᵥ k) j + pair b h * (a *ᵥ k) j -
      2 * (b *ᵥ (h *ᵥ (a *ᵥ k))) j := by
  simp only [cut, wave, christ, pair, Matrix.mulVec, dotProduct, Matrix.smul_apply, EE.half]
  tensor_ring over ℚ [ha.apply, hb.apply, hh.apply]

/-- The needed TT relations. -/
structure Lightlike (u : M) (k : ι → R) (h : M) : Prop where
  symm : h.IsSymm
  trace : pair u h = 0
  transverse : h *ᵥ (u *ᵥ k) = 0

namespace Lightlike
variable {u h h' : Matrix ι ι R} {k : ι → R} (p : Lightlike u k h)
include p

omit [Algebra ℚ R] in
theorem smul (c : R) : Lightlike u k (c • h) :=
  ⟨p.symm.smul _, by rw [pair_smul, p.trace, mul_zero],
    by rw [Matrix.smul_mulVec, p.transverse, smul_zero]⟩

theorem linear (hu : u.IsSymm) :
    cut j u u (wave k h) = 0 := by
  rw [cut_wave j hu hu p.symm, p.trace, p.transverse]
  simp

theorem pair_term (hu : u.IsSymm) (p' : Lightlike u k h') :
    cut j (linInv u h) u (wave k h') =
      -(pair h (raise u h')) * (u *ᵥ k) j := by
  have s : (linInv u h).IsSymm := by
    simp only [Matrix.IsSymm, linInv, raise, Matrix.transpose_neg, Matrix.transpose_mul,
      hu.eq, p.symm.eq, Matrix.mul_assoc]
  have t : linInv u h *ᵥ k = 0 := by
    rw [linInv, raise, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, p.transverse, Matrix.mulVec_zero, neg_zero]
  rw [cut_wave j s hu p'.symm, t, Matrix.mulVec_zero, Matrix.mulVec_zero,
    Pi.zero_apply, mul_zero, mul_zero, add_zero, sub_zero, linInv, neg_pair, pair_raise hu]

end Lightlike

local notation "Jet" => (M × (ι → M))

/-- Principal current from wave and its variation. -/
def cross (u : M) (p q : Jet) : R :=
  cut j (linInv u p.1) u q.2 + cut j u (linInv u p.1) q.2 + cut j u (linInv u q.1) p.2

theorem cross_left (u : M) (q : Jet) : IsLinearMap R (cross j u · q) := by
  constructor
  · intro x y
    simp only [cross, Prod.fst_add, Prod.snd_add, (linInv_linear ..).map_add,
      (cut_left ..).map_add, (cut_mid ..).map_add, (cut_right ..).map_add]
    ring
  · intro r x
    simp only [cross, Prod.smul_fst, Prod.smul_snd, (linInv_linear ..).map_smul,
      (cut_left ..).map_smul, (cut_mid ..).map_smul, (cut_right ..).map_smul,
      smul_add]

theorem cross_right (u : M) (p : Jet) : IsLinearMap R (cross j u p) := by
  constructor
  · intro x y
    simp only [cross, Prod.fst_add, Prod.snd_add, (linInv_linear ..).map_add,
      (cut_mid ..).map_add, (cut_right ..).map_add]
    ring
  · intro r x
    simp only [cross, Prod.smul_fst, Prod.smul_snd, (linInv_linear ..).map_smul,
      (cut_mid ..).map_smul, (cut_right ..).map_smul, smul_add]

/-- A plane first jet; `I` will be ± the imaginary unit. -/
def pulse (k : ι → R) (I : R) (h : M) : Jet := (h, I • wave k h)

theorem pulse_pair {k : ι → R} {I : R} {u h h' : M}
    (hu : u.IsSymm) (p : Lightlike u k h) (p' : Lightlike u k h') (s : I^2 = -1)
    (r : R) :
    cross j u (pulse k (-I) h') ((I * r) • pulse k I h) +
      cross j u (pulse k I h) ((-(I * r)) • pulse k (-I) h') =
    2 * r * pair h' (raise u h) * (u *ᵥ k) j := by
  rw [(cross_right ..).map_smul, (cross_right ..).map_smul]
  simp only [cross, pulse, (cut_right ..).map_smul,
    p'.pair_term j hu p, p.pair_term j hu p', smul_eq_mul]
  rw [pair_raise hu h, pair_comm _ h']
  calc
    _ = -I^2 * (2 * r * pair h' (raise u h) * (u *ᵥ k) j) := by ring
    _ = _ := by rw [s, neg_neg, one_mul]

/-! ### Recovering the principal expression

Exact expansion around background `(b, d₀, ν)` (inverse metric, scaled
metric derivative, volume) when the fast variation has amplitude unit `a`.
Metric, derivative vary by `a • p`, volume by `a*m`; `q` is the
infinitesimal rotation divided by `a`. Subtract off boundary with background
inserted. For leading terms we will then be able to put background and actual
metric equal, `d₀` zero, and get a `cross` term (and a term vanishing by TT).
-/

def residual (μ m : R) (u b : M) (d₀ : Der) (p q : Jet) : R :=
  let z := -(u * p.1 * b)
  let y := linInv u q.1
  m * (cut j b b q.2 + cut j b (linInv b q.1) d₀) +
    μ * (cut j z u q.2 + cut j b z q.2 + cut j u y p.2 +
      cut j z y d₀ + cut j b (-(z*q.1*u + b*q.1*z)) d₀)

theorem residual_limit (μ m : R) (u : M) (p q : Jet)
    (h : cut j u u q.2 = 0) :
    residual j μ m u u 0 p q = μ * cross j u p q := by
  simp only [residual, h, (cut_right ..).map_zero, add_zero, mul_zero, zero_add]
  rfl

private theorem cut_sub (x y z w : M) (a : R) {u v : M}
    (hu : x - y = a • u) (hv : z - w = a • v) (d : Der) :
    cut j x z d = cut j y w d + a * (cut j u z d + cut j y v d) := by
  rw [mul_add]
  simp only [← smul_eq_mul]
  rw [← (cut_left ..).map_smul, ← (cut_mid j y _).map_smul, ← hu, ← hv,
    (cut_left j z d).map_sub, (cut_mid j y d).map_sub]
  ring

private theorem residual_exact {μ ν m a : R} {u b : M} (d₀ : Der) (p q : Jet)
    (hu : u - b = a • -(u * p.1 * b))
    (hm : μ - ν = a * m) :
    boundary μ u (d₀ + a • p.2) q.1 q.2 j - boundary ν b d₀ q.1 q.2 j =
      a * residual j μ m u b d₀ p q := by
  let z := -(u * p.1 * b)
  have hv : linInv u q.1 - linInv b q.1 = a • -(z*q.1*u + b*q.1*z) := by
    rw [smul_neg, smul_add, ← smul_mul_assoc, ← smul_mul_assoc,
      ← mul_smul_comm a (b * q.1), ← hu]
    rw [sub_mul, sub_mul, mul_sub, sub_add_sub_cancel]
    exact (neg_sub' _ _).symm
  rw [boundary_eq, boundary_eq, (cut_right ..).map_add, (cut_right ..).map_smul,
    cut_sub j _ _ _ _ _ hu hv d₀, cut_sub j _ _ _ _ _ hu hu, smul_eq_mul]
  rw [← (sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp hm))]
  unfold residual
  ring

private theorem boundary_scale {ε a : R} {h : M} {dh : Der} {q : Jet}
    (hh : h = a • q.1) (hk : ε • dh = a • q.2)
    (μ : R) (u : M) (d : Der) :
    ε * boundary μ u d h dh j =
      a * boundary μ u (ε • d) q.1 q.2 j := by
  rw [boundary_eq, boundary_eq, hh, (linInv_linear ..).map_smul,
    (cut_mid ..).map_smul, (cut_right ..).map_smul, mul_left_comm, mul_add]
  rw [show ε * cut j u u dh = a * cut j u u q.2 from by
    simp only [← smul_eq_mul, ← (cut_right ..).map_smul, hk]]
  simp only [smul_eq_mul]
  ring

theorem expansion [DecidableEq ι] {ε a μ ν m : R} {g g₀ h : M} {dg dg₀ dh : Der}
    {p q : Jet} (ig : IsUnit g.det) (ig₀ : IsUnit g₀.det)
    (hg : g - g₀ = a • p.1) (hd : ε • (dg - dg₀) = a • p.2)
    (hm : μ - ν = a * m) (hh : h = a • q.1) (hk : ε • dh = a • q.2) :
    ε * (boundary μ g⁻¹ dg h dh j - boundary ν g₀⁻¹ dg₀ h dh j) =
      a^2 * residual j μ m g⁻¹ g₀⁻¹ (ε • dg₀) p q := by
  have hu : g⁻¹ - g₀⁻¹ = a • -(g⁻¹ * p.1 * g₀⁻¹) := by
    rw [smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← hg, mul_sub, sub_mul]
    rw [Matrix.nonsing_inv_mul _ ig, one_mul, mul_assoc,
      Matrix.mul_nonsing_inv _ ig₀, mul_one, neg_sub]
  rw [smul_sub] at hd
  rw [mul_sub, boundary_scale j hh hk, boundary_scale j hh hk,
    ← mul_sub, sub_eq_iff_eq_add'.mp hd, residual_exact j _ _ _ hu hm,
    ← mul_assoc, sq]

end

/-!
## Estimating the quadratic current

ADS `demit`, return balances. To read a leading quadratic boundary expression,
we will use a small amplitude unit at the scale of the primary glider launch
(or the E trace). We subtract terms linear in the infinitesimal rotation;
in use, such terms will average to negligible size. We then work relative to
the **squared** amplitude unit. Thus we can afford, for example, to have carrier
gradients only to modest accuracy, relative to the frequency scale.

Here are pointwise estimates used in the averaging argument.
-/

section

open ZoomCalc Logic

variable [Zoom]

abbrev Jet := KM × (Fin 4 → KM)

/-- Jet of fast wave over the background, scaled by amplitude and wavelength. -/
def scale (ε a : KC) (p : Jet) : Jet :=
  a⁻¹ • (p.1, ε • p.2)

abbrev vol (g : KM) := KC.sqrt (-g.det)

def boundary (g h : Jet) :=
  EE.boundary (vol g.1) g.1⁻¹ g.2 h.1 h.2

private theorem rel_cut (P : EE.Rel KC KC) (j : Fin 4)
    {x y x' y' : KM} {d d' : Fin 4 → KM} {a b c : ℕ}
    (hx : P.mat a x x') (hy : P.mat b y y')
    (hd : ∀ i, P.mat c (d i) (d' i)) :
    P.r (a + (b + c)) (cut j x y d) (cut j x' y' d') := by
  rw [← zero_add (a + _)]
  apply P.mul (P.neg P.two)
  have t := P.christ hy hd
  exact P.sum fun _ => P.sum fun _ => P.sub (P.mul (hx ..) (t ..)) (P.mul (hx ..) (t ..))

private theorem rel_residual (P : EE.Rel KC KC) (j : Fin 4)
    {μ μ' m m' : KC} {u u' b b' : KM} {d d' : Fin 4 → KM}
    {p p' q q' : Jet}
    (hμ : P.r 1 μ μ') (hm : P.r 1 m m') (hu : P.mat 1 u u') (hb : P.mat 1 b b')
    (hd : ∀ i, P.mat 1 (d i) (d' i)) (hp : P.mat 1 p.1 p'.1)
    (hpd : ∀ i, P.mat 1 (p.2 i) (p'.2 i)) (hq : P.mat 1 q.1 q'.1)
    (hqd : ∀ i, P.mat 1 (q.2 i) (q'.2 i)) :
    P.r 8 (residual j μ m u b d p q) (residual j μ' m' u' b' d' p' q') := by
  have hz := P.neg_mat (P.mul_mat (P.mul_mat hu hp) hb)
  have hy := P.linInv hu hq
  have hzr := P.mul_mat (P.mul_mat hb hq) hz
  have ht := P.neg_mat (P.add_mat (P.mul_mat (P.mul_mat hz hq) hu) hzr)
  refine P.add (P.mul (q := 7) hm (P.add ?_ ?_))
    (P.mul (q := 7) hμ (P.add (P.add (P.add (P.add ?_ ?_) ?_) ?_) ?_))
  · exact P.mono (rel_cut P j hb hb hqd) (by decide)
  · exact P.mono (rel_cut P j hb (P.linInv hb hq) hd) (by decide)
  · exact P.mono (rel_cut P j hz hu hqd) (by decide)
  · exact P.mono (rel_cut P j hb hz hqd) (by decide)
  · exact P.mono (rel_cut P j hu hy hpd) (by decide)
  · exact rel_cut P j hz hy hd
  · exact rel_cut P j hb ht hd

variable {w d : ℝ} {x y : KM}

theorem price_inv (hx : Background w x) : Price (-4*w) x⁻¹ :=
  (hx.price.matrix_invZ hx.low_det).mono (by rw [Fintype.card_fin, Nat.cast_ofNat]; linarith)

theorem adjust (hw : 0 ≤ w) (hx : Background w x) (hy : Background w y)
    (h : Price d (x-y)) :
    PairPay d (-(10*w)) x⁻¹ y⁻¹ ∧ PairPay d (-(10*w)) (vol x) (vol y) := by
  have t : PairPay d (-w) x y := ⟨hx.price, hy.price, h.mono (by linarith)⟩
  refine ⟨⟨(price_inv hx).mono (by linarith), (price_inv hy).mono (by linarith), ?_⟩,
    (t.root hw hx hy).mono (by linarith)⟩
  have e : x⁻¹ - y⁻¹ = x⁻¹ * (y - x) * y⁻¹ := by
    rw [mul_sub, sub_mul, mul_assoc, Matrix.mul_nonsing_inv y hy.det_ne.isUnit, mul_one,
      Matrix.nonsing_inv_mul x hx.det_ne.isUnit, one_mul]
  rw [e]
  exact (((price_inv hx).mul h.sub_symm).mul (price_inv hy)).mono (by linarith)

private theorem vol_diff (hw : 0 ≤ w) (hx : Background w x) (hy : Background w y)
    {a : KC} (ha : a ≠ 0) {p : KM} (h : x-y = a • p) (hp : Price (-w) p) :
    Price (-(10*w)) ((vol x - vol y) / a) := by
  obtain ⟨r,hr⟩ := exists_exact ha
  have t : PairPay r (-w) x y :=
    ⟨hx.price, hy.price, by rw [h, add_comm]; exact hr.price.smul hp⟩
  exact ((t.root hw hx hy).diff.div hr.low).mono (by linarith)

variable {ε a : KC} {g b h p₀ q₀ : Jet} {r : KM}

/-- Leading approximation with price denominators `w` (small) and accuracy `d`.
`b` denotes the background used for the linear subtraction;
`r` is the metric at the reference point for the plane-wave calculation. -/
structure Principal (w d : ℝ) (ε a : KC) (g b h p₀ q₀ : Jet) (r : KM) : Prop where
  g_bg : Background w g.1
  b_bg : Background w b.1
  ref : Background w r
  gd : Price d (g.1 - r)
  bd : Price d (b.1 - r)
  slow : Price d (ε • b.2)
  wave : PairPay d (-w) (scale ε a (g-b)) p₀
  rotation : PairPay d (-w) (scale ε a h) q₀

private theorem scale_eq (ha : a ≠ 0) (p : Jet) :
    p.1 = a • (scale ε a p).1 ∧ ε • p.2 = a • (scale ε a p).2 :=
  ⟨(smul_inv_smul₀ ha _).symm, (smul_inv_smul₀ ha _).symm⟩

theorem principal_price (hw : 0 ≤ w) (hd : 0 ≤ d) (ha : a ≠ 0)
    (H : Principal w d ε a g b h p₀ q₀ r) (j : Fin 4)
    (hz : cut j r⁻¹ r⁻¹ q₀.2 = 0) :
    Price (d - 80*w)
      (ε / a^2 * (boundary g h j - boundary b h j) - vol r * cross j r⁻¹ p₀ q₀) := by
  let p := scale ε a (g-b)
  let q := scale ε a h
  let m := (vol g.1 - vol b.1) / a
  have em : vol g.1 - vol b.1 = a * m := (mul_div_cancel₀ _ ha).symm
  obtain ⟨eg,ed⟩ := scale_eq (ε := ε) ha (g-b)
  obtain ⟨eh,ek⟩ := scale_eq (ε := ε) ha h
  unfold boundary
  rw [div_mul_eq_mul_div,
    expansion j (p := p) (q := q) H.g_bg.det_ne.isUnit H.b_bg.det_ne.isUnit eg ed em eh ek,
    mul_div_cancel_left₀ _ (pow_ne_zero _ ha), ← residual_limit j _ m _ _ _ hz]
  have t : -(10*w) ≤ -w := by linarith
  have pm : Price (-(10*w)) m :=
    vol_diff hw H.g_bg H.b_bg ha eg H.wave.left.fst
  have ps : PairPay d (-(10*w)) (ε • b.2) 0 :=
    ⟨H.slow.mono (by linarith), Price.zero, by rw [sub_zero]; exact H.slow.mono (by linarith)⟩
  obtain ⟨ig,v⟩ := adjust hw H.g_bg H.ref H.gd
  obtain ⟨ib,-⟩ := adjust hw H.b_bg H.ref H.bd
  let P := PairPay.rel (show 0 ≤ 10*w by linarith) d
  have one {x y} (h : PairPay d (-(10*w)) x y) : P.r 1 x y :=
    h.mono (by rw [Nat.cast_one, one_mul])
  have mat {x y : KM} (h : PairPay d (-(10*w)) x y) : P.mat 1 x y :=
    fun _ _ => one (h.entry ..)
  have deriv {x y : Fin 4 → KM} (h : PairPay d (-(10*w)) x y) (i) : P.mat 1 (x i) (y i) :=
    mat ⟨h.left i, h.right i, h.diff i⟩
  have jet {x y : Jet} (h : PairPay d (-w) x y) :
      P.mat 1 x.1 y.1 ∧ ∀ i, P.mat 1 (x.2 i) (y.2 i) :=
    let k := h.mono t
    ⟨mat ⟨k.left.fst, k.right.fst, k.diff.fst⟩, deriv ⟨k.left.snd, k.right.snd, k.diff.snd⟩⟩
  have h : P.r 8 _ _ :=
    rel_residual P j (p := p) (q := q) (p' := p₀) (q' := q₀)
      (one v) (one (.refl pm)) (mat ig) (mat ib) (deriv ps)
      (jet H.wave).1 (jet H.wave).2 (jet H.rotation).1 (jet H.rotation).2
  exact (PairPay.diff h).mono (by rw [Nat.cast_ofNat]; linarith)

end

/-!
## Quadratic averaging

ADS `demit` balances. At a fixed pocket point evaluate with the passive
axial angle varying in a period. We consider a finite band of leading
plane-wave terms with distinct frequencies in that angle. This includes
the gliders local to a slot, or the E mode on an aperture. Estimate
the average of the principal boundary expression there.
-/

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-- Pair of opposite waves; the amplitudes here include launching
and the carrier phase offset at zero angle. -/
structure Term where
  k : Fin 4 → KC
  freq : K
  plus : KM
  minus : KM
  charge : KC

namespace Term
variable (t : Term)

abbrev p := pulse t.k KC.I t.plus
abbrev n := pulse t.k (-KC.I) t.minus

def jet (z : K) : Jet :=
  waveZ t.freq z • t.p + waveZ (-t.freq) z • t.n

def deltaJet (z : K) : Jet :=
  waveZ t.freq z • ((KC.I * t.charge) • t.p) +
    waveZ (-t.freq) z • ((-(KC.I * t.charge)) • t.n)

def flux (u : KM) (j : Fin 4) : KC :=
  2 * t.charge * EE.pair t.minus (EE.raise u t.plus) * (u *ᵥ t.k) j

end Term

variable {ι : Type}

/-- Leading band at the point; only a local finite inventory is needed. -/
structure Band (ι : Type) where
  keys : Finset ι
  term : ι → Term

namespace Band
variable (s : Band ι)

def jet (z : K) : Jet := ∑ i ∈ s.keys, (s.term i).jet z
def deltaJet (z : K) : Jet := ∑ i ∈ s.keys, (s.term i).deltaJet z

structure Ready (u : KM) : Prop where
  plus : ∀ i ∈ s.keys, Lightlike u (s.term i).k (s.term i).plus
  minus : ∀ i ∈ s.keys, Lightlike u (s.term i).k (s.term i).minus
  int : ∀ i ∈ s.keys, IntK (s.term i).freq
  unique : Set.InjOn (fun i => (s.term i).freq) s.keys
  apart : ∀ i ∈ s.keys, ∀ j ∈ s.keys, (s.term i).freq + (s.term j).freq ≠ 0

namespace Ready
variable {s} {u : KM} (h : s.Ready u)

private theorem sum_jet {f : Jet → KC} (hf : IsLinearMap KC f) (w : Finset ι) (g : ι → Jet) :
    f (∑ i ∈ w, g i) = ∑ i ∈ w, f (g i) :=
  map_sum (IsLinearMap.mk' f hf) g w

include h in
theorem quiet (hu : u.IsSymm) (z : K) (j) :
    cut j u u (s.deltaJet z).2 = 0 := by
  have hc := cut_right j u u
  have hm : IsLinearMap KC (fun x : Jet => cut j u u x.2) :=
    ⟨fun _ _ => hc.map_add _ _, fun _ _ => hc.map_smul _ _⟩
  unfold deltaJet
  refine (sum_jet hm _ _).trans (Finset.sum_eq_zero fun i hi => ?_)
  simp only [Term.deltaJet, Term.p, Term.n, pulse, Prod.snd_add, Prod.smul_snd,
    hc.map_add, hc.map_smul, (h.plus i hi).linear j hu, (h.minus i hi).linear j hu,
    smul_zero, add_zero]

open Classical

variable [FourierTheory]

private theorem two {k l : K} (hk : IntK k) (hl : IntK l) (j) (p q) :
    ∫ᶻ z, cross j u (waveZ k z • p) (waveZ l z • q) ∂unitZ =
      if k+l = 0 then cross j u p q else 0 := by
  simp_rw [(cross_left ..).map_smul, (cross_right ..).map_smul, smul_smul, ← waveZ_add_left,
    smul_eq_mul]
  rw [integralZ_mul_const_c, unitZ_waveZ (fun _ => hk.add hl)]
  split <;> simp

include h

private theorem terms (hu : u.IsSymm) {i k} (hi : i ∈ s.keys) (hk : k ∈ s.keys) (j) :
    ∫ᶻ z, cross j u ((s.term i).jet z) ((s.term k).deltaJet z) ∂unitZ =
      if i = k then (s.term i).flux u j else 0 := by
  simp_rw [Term.jet, Term.deltaJet, (cross_left ..).map_add,
    (cross_right ..).map_add, integralZ_add]
  have a := h.int i hi
  have b := h.int k hk
  have e : (s.term i).freq = (s.term k).freq ↔ i = k :=
    ⟨fun e => h.unique hi hk e, fun e => by rw [e]⟩
  rw [two a b, two a b.neg, two a.neg b, two a.neg b.neg, ← neg_add,
    ite_eq_right (h.apart i hi k hk), ite_eq_right (neg_ne_zero.mpr (h.apart i hi k hk)), zero_add, add_zero]
  simp only [add_neg_eq_zero, neg_add_eq_zero, e]
  split
  · subst k
    rw [add_comm]
    exact pulse_pair j hu (h.plus i hi) (h.minus i hi) KC.I_sq _
  · rw [add_zero]

/-- Leading average. -/
theorem mean (hu : u.IsSymm) (j) :
    ∫ᶻ z, cross j u (s.jet z) (s.deltaJet z) ∂unitZ = ∑ i ∈ s.keys, (s.term i).flux u j := by
  simp_rw [jet, deltaJet, sum_jet (cross_left ..), sum_jet (cross_right ..), integralZ_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi (fun k hk e => by
    rw [h.terms hu hi hk, ite_eq_right (Ne.symm e)]), h.terms hu hi hi, ite_eq_left rfl]

end Ready
end Band

/-! ### Linear term -/

def boundaryMap (b : Jet) (j : Fin 4) : Jet →ₗ[KC] KC where
  toFun h := boundary b h j
  map_add' _ _ := congrFun ((EE.boundary_linear ..).add ..) j
  map_smul' _ _ := congrFun ((EE.boundary_linear ..).smul ..) j

open Logic

theorem price_boundary {b h : Jet} {w d : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d)
    (bg : Background w b.1) (slow : Price (-w) b.2)
    (hh : Price d h) (j) : Price (d - 30*w) (boundary b h j) := by
  let P := PairPay.rel hw d
  have r {x} (hx : Price (-5*w) x) : P.r 5 x x :=
    (PairPay.refl hx).mono (by rw [Nat.cast_ofNat]; linarith)
  have e {x} (hx : Price d x) : P.r 5 x 0 := by
    refine ⟨hx.mono ?_, Price.zero, ?_⟩
    · rw [Nat.cast_ofNat]; linarith
    · rw [sub_zero]; exact hx.mono (by rw [Nat.cast_ofNat]; linarith)
  have t : P.r (6*5) (boundary b h j) (boundary b 0 j) :=
    P.boundary (r ((bg.price_root hw).mono (by linarith)))
      (fun _ _ => r (((price_inv bg) _ _).mono (by linarith)))
      (fun _ _ _ => r ((slow _ _ _).mono (by linarith)))
      (fun _ _ => e (hh.fst ..)) (fun _ _ _ => e (hh.snd ..)) j
  have k := PairPay.diff t
  rw [show boundary b 0 j = 0 from map_zero (boundaryMap b j), sub_zero] at k
  exact k.mono (by push_cast; linarith)

private theorem lift_cross (s : Band ι) (u : KM) (j) :
    Lifts (fun z => cross j u (s.jet z) (s.deltaJet z)) := by
  have w (k : K) : Lifts (waveZ k) := by
    let L : K →ₗ[K] K :=
      ⟨⟨pairZ k, pairZ_add_right _⟩, fun _ _ => pairZ_smul_right ..⟩
    exact (LiftsOn.id.linear L).wave
  have l : Lifts s.jet := LiftsOn.sum fun _ _ =>
    ((w _).csmul (.const _)).add ((w _).csmul (.const _))
  have r : Lifts s.deltaJet := LiftsOn.sum fun _ _ =>
    ((w _).csmul (.const _)).add ((w _).csmul (.const _))
  exact l.bilinear_c r (LinearMap.mk₂ KC (cross j u)
    (fun _ _ _ => (cross_left ..).map_add ..) (fun _ _ _ => (cross_left ..).map_smul ..)
    (fun _ _ _ => (cross_right ..).map_add ..) (fun _ _ _ => (cross_right ..).map_smul ..))

variable [FourierTheory]

private theorem price_mean {f : K → KC} {p : ℝ}
    (h : Lifts f) (hp : ∀ z, Price p (f z)) : Price p (∫ᶻ z, f z ∂unitZ) := by
  simpa only [fourierCoeffZ_apply, neg_zero, waveZ_zero_left, one_smul] using
    price_fourierCoeffZ (h.mono (Set.subset_univ _)) (fun z _ => hp z) 0

/-- Main quadratic estimate for a band. -/
theorem band_price {w d : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d)
    {ε a : KC} (ha : a ≠ 0)
    {g h : K → Jet} {b : Jet} {s : Band ι} {r : KM}
    (H : ∀ z, Principal w d ε a (g z) b (h z) (s.jet z) (s.deltaJet z) r)
    (hr : s.Ready r⁻¹)
    (slow : Price (-w) b.2)
    (zero : Price d ((ε/a^2) • ∫ᶻ z, h z ∂unitZ))
    (j : Fin 4)
    (lh : Lifts h)
    (lb : Lifts fun z => boundary (g z) (h z) j) :
    Price (d - 80*w)
      (ε/a^2 * (∫ᶻ z, boundary (g z) (h z) j ∂unitZ) -
        vol r * ∑ i ∈ s.keys, (s.term i).flux r⁻¹ j) := by
  have hu : (r⁻¹).IsSymm := (H 0).ref.symmetric.inv
  have lt : Lifts (fun z => boundary b (h z) j) :=
    lh.linear ((boundaryMap b j).restrictScalars K)
  have pm := price_mean
    ((LiftsOn.mul (.const _) (lb.sub lt)).sub (.mul (.const _) (lift_cross s r⁻¹ j)))
    (fun z => principal_price hw hd ha (H z) j (hr.quiet hu z j))
  rw [integralZ_sub, integralZ_const_mul_c, integralZ_sub, integralZ_const_mul_c,
    hr.mean hu] at pm
  have pe : Price (d - 30*w) (boundaryMap b j _) :=
    price_boundary hw hd (H 0).b_bg slow zero j
  rw [map_smul, map_integralZ_c, smul_eq_mul] at pe
  rw [mul_sub, sub_right_comm] at pm
  have pf := pm.add (pe.mono (by linarith))
  erw [sub_add_cancel] at pf
  exact pf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal

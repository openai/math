module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionFG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Coeff

/-!
# Calculus near the wall

* `Here t w P`: `P` holds everywhere near this wall point, on the
  wall. Use for `w ⬝ᵥ w = 1`. The point is `put t w` in the disk.
* `side x`: filter at `x` restricted to the physical interior
  (strictly positive `z`). `SymSide` and `MetricSide` are versions
  of the tensor and metric predicates imposing symmetry only from
  this side; they still require smoothness in a full neighborhood.
* `Order n f x`: `f` is smooth and divisible by `z^n` near `x`.
  We define it using the explicit quotient `strip`; we show how to
  deduce it from existence of any such smooth quotient, or from
  smoothness and `Vanish` near the wall point. Also vector and
  matrix versions `OrderV` and `OrderM`.

Assumptions besides the local calculus (`Cal`): `Collar.Theory`
for collar calculus, `Factor F E` for smooth division. Some lemmas
have weaker assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG

set_option autoImplicit false

@[expose] public section

noncomputable section

open Collar Cal Ext Filter
open scoped Matrix

variable {F E ι κ : Type} {t y : F} {w : V3 F} {x : V4 F}
variable [Field F] [Streets F]

def Here (t : F) (w : V3 F) (P : F → V3 F → Prop) : Prop :=
  ∀ᶠ q in hoodWall t w, P q.1 q.2

def side [LT F] (x : V4 F) : Filter (V4 F) :=
  hood x ⊓ 𝓟 {q | 0 < z q}

variable {P Q : F → V3 F → Prop}

theorem Here.iff :
    Here t w P ↔ ∀ᶠ q in hoodJoint t w, q.2 ⬝ᵥ q.2 = 1 → P q.1 q.2 :=
  eventually_inf_principal

theorem Here.and (h : Here t w P) (k : Here t w Q) : Here t w (fun t w => P t w ∧ Q t w) :=
  Eventually.and h k

theorem Here.unit : Here t w (fun _ w => w ⬝ᵥ w = 1) :=
  Here.iff.mpr (.of_forall fun _ => id)

theorem Here.mono (h : Here t w P) (k : ∀ t w, w ⬝ᵥ w = 1 → P t w → Q t w) :
    Here t w Q :=
  Eventually.mono (Here.unit.and h) fun _ hk => k _ _ hk.1 hk.2

theorem Here.of_forall (h : ∀ t w, w ⬝ᵥ w = 1 → P t w) : Here t w P :=
  Here.iff.mpr (.of_forall fun _ => h _ _)

section

variable [LT F]

theorem eventually_side {p : V4 F → Prop} :
    (∀ᶠ q in side x, p q) ↔ (∀ᶠ q in hood x, 0 < z q → p q) :=
  eventually_inf_principal

theorem side_pos : ∀ᶠ q in side x, 0 < z q :=
  eventually_side.mpr (.of_forall fun _ => id)

theorem side_le : side x ≤ hood x :=
  inf_le_left

end

variable [Spots F F] [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem Here.self (h : Here t w P) (hw : w ⬝ᵥ w = 1) : P t w :=
  hoodJoint_self (Here.iff.mp h) hw

theorem Here.here (h : Here t w P) : Here t w (fun t w => Here t w P) :=
  Here.iff.mpr ((hoodJoint_hoodJoint (Here.iff.mp h)).mono fun _ hy _ => Here.iff.mpr hy)

theorem side_side {p : V4 F → Prop} (h : ∀ᶠ q in side x, p q) :
    ∀ᶠ y in hood x, ∀ᶠ q in side y, p q :=
  (hood_hood (eventually_side.mp h)).mono fun _ hz => eventually_side.mpr hz

/-! ## Collar helpers -/

section

variable [Fintype ι] [DecidableEq ι]

omit [Field F] [Streets F] [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem nice_put {a : (ι → F) → F} {b : (ι → F) → V3 F} {p}
    (ha : nice a p) (hb : niceV b p) :
    niceV (fun q => put (a q) (b q)) p := by
  intro i
  cases i using Fin.cases
  · exact ha
  · simp only [put_succ]
    exact hb _

theorem nice_tail : niceV tail x :=
  fun i => nice_proj i.succ

theorem tendsto_put : Tendsto (fun v => put v.1 v.2) (hoodJoint t w) (hood (put t w)) :=
  tendsto_map'_iff.mpr (tendsto_hood (nice_put (nice_proj none)
    (b := rest) (fun i => nice_proj (some i))))

end

section

omit [Streets F] [Spots F F] [City F]

theorem rad_zero : rad (0 : F) = 1 := by simp [rad]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem co_zero : co (0 : F) = 1 := by simp [co]

theorem pt_zero : pt 0 t w = put t w := by rw [pt, rad_zero, one_smul]

theorem z_eq_zero : z x = 0 ↔ tail x ⬝ᵥ tail x = 1 := by
  have : 0 ≤ tail x ⬝ᵥ tail x :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [z, factor, sub_eq_zero, div_eq_one_iff_eq (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem z_put (hw : w ⬝ᵥ w = 1) : z (put t w) = 0 := by
  rwa [z_eq_zero, tail_put]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem wall_ne (hw : w ⬝ᵥ w = 1) : w ≠ 0 :=
  fun h => zero_ne_one (α := F) (by rwa [h, zero_dotProduct] at hw)

theorem zero_abs : |(0 : F)| < 2 := by simp

end

theorem Here.disk :
    Here t w P ↔ ∀ᶠ q in hood (put t w), z q = 0 → P (q 0) (tail q) := by
  rw [Here.iff]
  constructor
  · intro h
    have e := tendsto_hoodJoint (p := put t w) (nice_proj 0) nice_tail
    rw [tail_put, put_zero] at e
    exact (e.eventually h).mono fun _ hq hz => hq (z_eq_zero.mp hz)
  · intro h
    exact (tendsto_put.eventually h).mono fun _ hq hw =>
      by simpa only [tail_put, put_zero] using hq (z_put hw)

variable [Laws F F]

theorem abs_eventually (hy : |y| < 2) :
    ∀ᶠ r in hoodAt y, |r| < 2 := by
  have h := abs_lt.mp hy
  have h₁ := (niceAt.id.sub (niceAt.const _)).eventually_pos (sub_pos.mpr h.1)
  have h₂ := ((niceAt.const _).sub niceAt.id).eventually_pos (sub_pos.mpr h.2)
  exact (h₁.and h₂).mono fun _ e => abs_lt.mpr ⟨sub_pos.mp e.1, sub_pos.mp e.2⟩

theorem nice_rad (hy : |y| < 2) : niceAt rad y :=
  ((niceAt.const 2).sub niceAt.id).div ((niceAt.const 2).add niceAt.id)
    (ne_of_gt (by linarith only [(abs_lt.mp hy).1]))

theorem nice_co : niceAt co y :=
  (niceAt.const 1).add ((niceAt.id.pow 2).div (niceAt.const 4) (by norm_num))

theorem nice_pt [Fintype ι] [DecidableEq ι]
    {b c : (ι → F) → F} {v : (ι → F) → V3 F} {p : ι → F}
    (hb : nice b p) (hy : |b p| < 2) (hc : nice c p) (hv : niceV v p) :
    niceV (fun q => pt (b q) (c q) (v q)) p :=
  nice_put hc (hv.smul ((nice_rad hy).comp_spatial hb))

theorem niceAt_pt (hy : |y| < 2) : niceAtV (fun r => pt r t w) y :=
  nice_pt (nice_proj ()) hy (nice_const t) (niceV.const w)

theorem tendsto_pt :
    Tendsto (fun r => pt r t w) (hoodAt 0) (hood (put t w)) := by
  rw [← pt_zero]
  exact (niceAt_pt zero_abs).tendsto

section

variable [Collar.Theory]

theorem yOf_zero (hw : w ⬝ᵥ w = 1) : yOf w = 0 := by
  simp [yOf, invRad, radius_unit hw]

theorem pt_tail : pt (yOf (tail x)) (x 0) (unit (tail x)) = x := by
  rw [pt, rad_yOf, radius_smul_unit, put_tail]

theorem co_mul_z (hx : tail x ≠ 0) :
    co (yOf (tail x)) * z x = yOf (tail x) := by
  simpa only [pt_tail] using z_pt (abs_yOf_lt hx) (dot_unit hx) (x 0)

theorem z_pt_eq (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) :
    z (pt y t w) = y * (co y)⁻¹ := by
  rw [← div_eq_mul_inv, eq_div_iff (co_pos y).ne', mul_comm, z_pt hy hw]

theorem z_pt_pos (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) :
    0 < z (pt y t w) ↔ 0 < y := by
  rw [z_pt_eq hy hw, mul_pos_iff_of_pos_right (inv_pos.mpr (co_pos _))]

theorem side_ray {p : V4 F → Prop} (hw : w ⬝ᵥ w = 1)
    (h : ∀ᶠ q in side (put t w), p q) :
    ∀ᶠ r in hoodAt 0, 0 < r → p (pt r t w) := by
  filter_upwards [abs_eventually zero_abs, tendsto_pt.eventually (eventually_side.mp h)]
    with r hr hq hpos
  exact hq ((z_pt_pos hr hw).mpr hpos)

theorem side_of_pos (hx : 0 < z x) : side x = hood x :=
  inf_eq_left.mpr (le_principal_iff.mpr ((nice_z x).eventually_pos hx))

theorem side_hood {p : V4 F → Prop} (h : ∀ᶠ q in side x, p q) :
    ∀ᶠ q in side x, ∀ᶠ y in hood q, p y :=
  ((side_side h).filter_mono side_le |>.and side_pos).mono fun _ hy => side_of_pos hy.2 ▸ hy.1

theorem side_frequently {p : V4 F → Prop} (hx : 0 ≤ z x)
    (h : ∀ᶠ q in side x, p q) : ∃ᶠ q in hood x, p q := by
  intro hf
  have e : ∀ᶠ _ in side x, False :=
    (h.and (hf.filter_mono side_le)).mono fun _ h => h.2 h.1
  rcases hx.eq_or_lt with hx | hx
  · rw [← put_tail x] at e
    exact frequently_pos (side_ray (z_eq_zero.mp hx.symm) e)
  · rw [side_of_pos hx] at e
    exact hood_self e

end

variable [Field E] [Algebra F E] [Spots F E]

/-! ## Symmetry from inside -/

structure SymSide (k : Disk F E) (x : V4 F) : Prop where
  nice : niceM k x
  symm : ∀ᶠ q in side x, (k q).IsSymm

structure MetricSide (k : Disk F E) (x : V4 F) : Prop extends SymSide k x where
  det_ne : (k x).det ≠ 0

section

variable {k : Disk F E}

omit [Spots F F] [IsStrictOrderedRing F] [City F] [Laws F F] [Algebra F E] [Field E] in
theorem SymSide.of_sym (hk : WAction.SymAt k x) : SymSide k x :=
  ⟨hk.nice, hk.symm.filter_mono side_le⟩

omit [Spots F F] [IsStrictOrderedRing F] [City F] [Laws F F] [Algebra F E] in
theorem MetricSide.of_metric (hk : EE.Spot.IsMetricAt k x) : MetricSide k x :=
  ⟨⟨hk.nice, hk.eventually_isSymm.filter_mono side_le⟩, hk.det_ne⟩

end

section

variable [Laws F E] {k : Disk F E}

omit [Laws F F] in
theorem SymSide.eventually (hk : SymSide k x) : ∀ᶠ q in hood x, SymSide k q :=
  (hk.nice.eventually.and (side_side hk.symm)).mono fun _ h => ⟨h.1, h.2⟩

omit [Laws F F] in
theorem MetricSide.eventually (hk : MetricSide k x) : ∀ᶠ q in hood x, MetricSide k q :=
  (hk.toSymSide.eventually.and (hk.nice.det.eventually_ne hk.det_ne)).mono fun _ h =>
    ⟨h.1, h.2⟩

variable [Collar.Theory]

theorem side_eq {f g : V4 F → E} (hf : nice f x) (hg : nice g x)
    (hx : 0 ≤ z x) (he : f =ᶠ[side x] g) : f x = g x :=
  hf.eq_of_frequently hg (side_frequently hx he)

theorem side_eqV {f g : V4 F → ι → E} (hf : niceV f x) (hg : niceV g x)
    (hx : 0 ≤ z x) (he : f =ᶠ[side x] g) : f x = g x :=
  funext fun i => side_eq (hf i) (hg i) hx (he.mono fun _ h => congrFun h i)

theorem side_eqM {f g : V4 F → Matrix ι κ E} (hf : niceM f x) (hg : niceM g x)
    (hx : 0 ≤ z x) (he : f =ᶠ[side x] g) : f x = g x :=
  Matrix.ext fun i j =>
    side_eq (hf i j) (hg i j) hx (he.mono fun _ h => congrArg (fun m => m i j) h)

theorem SymSide.isSymm (hk : SymSide k x) (hx : 0 ≤ z x) : (k x).IsSymm :=
  side_eqM hk.nice.transpose hk.nice hx hk.symm

theorem SymSide.interior (hk : SymSide k x) :
    ∀ᶠ q in side x, WAction.SymAt k q :=
  ((hk.nice.eventually.filter_mono side_le).and (side_hood hk.symm)).mono fun _ h =>
    ⟨h.1, h.2⟩

theorem MetricSide.interior (hk : MetricSide k x) :
    ∀ᶠ q in side x, EE.Spot.IsMetricAt k q :=
  (hk.toSymSide.interior.and (hk.eventually.filter_mono side_le)).mono fun _ h =>
    ⟨h.1.nice, h.1.symm, h.2.det_ne⟩

end

/-! ## Vanishing order and smooth division -/

/-- Smooth, of order at least n. -/
structure Order (n : ℕ) (f : V4 F → E) (x : V4 F) : Prop where
  strip : nice (strip n f) x
  eqn : f =ᶠ[hood x] fun q => z q ^ n • FG.strip n f q

def OrderV (n : ℕ) (f : V4 F → ι → E) (x : V4 F) : Prop :=
  ∀ i, Order n (fun y => f y i) x

def OrderM (n : ℕ) (f : V4 F → Matrix ι κ E) (x : V4 F) : Prop :=
  ∀ i j, Order n (fun y => f y i j) x

variable {f g : V4 F → E} {n m : ℕ}

section

omit [Spots F F] [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] [Streets F]

theorem strip_of_ne (hx : z x ≠ 0) :
    strip n f x = (z x ^ n)⁻¹ • f x := by
  rw [strip, ite_eq_right hx]

theorem strip_of_zero (hx : z x = 0) :
    strip n f x = rayCoef n f (x 0) (tail x) := by
  rw [strip, ite_eq_left hx]

end

omit [Spots F F] [City F] [Laws F F] [Streets F] in
theorem strip_put (hw : w ⬝ᵥ w = 1) :
    strip n f (put t w) = rayCoef n f t w := by
  rw [strip_of_zero (z_put hw), put_zero, tail_put]

omit [Spots F F] [City F] [Laws F F] [Streets F] [Algebra F E] in
theorem rayCoef_zero : rayCoef 0 f t w = f (put t w) := by
  rw [rayCoef, coeff_zero, pt_zero]

omit [Spots F F] [City F] [Laws F F] [Streets F] in
theorem strip_zero : strip 0 f = f := by
  funext q
  by_cases h : z q = 0
  · rw [strip_of_zero h, rayCoef_zero, put_tail]
  · rw [strip_of_ne h, pow_zero, inv_one, one_smul]

variable [Laws F E]

theorem nice_ray (hf : nice f (put t w)) :
    niceAt (fun y => f (pt y t w)) 0 := by
  apply Spots.nice.compAt _ (niceAt_pt zero_abs)
  rwa [pt_zero]

theorem nice_rayCoef (hf : nice f (put t w)) (n : ℕ) : niceJoint (rayCoef n f) t w := by
  rw [← pt_zero] at hf
  have h : niceJoint (fun y q => f (pt y (q none) (rest q))) 0 (stamp t w) :=
    Spots.nice.compJoint hf (nice_pt (nice_proj none) zero_abs
      (nice_proj (some none)) (fun i => nice_proj (some (some i))))
  exact h.nice_taylor n

theorem rayCoef_congr (hf : nice f (put t w)) (e : f =ᶠ[hood (put t w)] g) (n : ℕ) :
    rayCoef n f t w = rayCoef n g t w :=
  coeff_congr (nice_ray hf) (tendsto_pt.eventually e) n

theorem strip_congr (hf : nice f x) (e : f =ᶠ[hood x] g) (n : ℕ) :
    strip n f x = strip n g x := by
  by_cases hx : z x = 0
  · rw [strip_of_zero hx, strip_of_zero hx]
    rw [← put_tail x] at hf e
    exact rayCoef_congr hf e n
  · rw [strip_of_ne hx, strip_of_ne hx, hood_self e]

theorem strip_add (hf : nice f x) (hg : nice g x) (n : ℕ) :
    strip n (fun y => f y + g y) x = strip n f x + strip n g x := by
  by_cases hx : z x = 0
  · rw [strip_of_zero hx, strip_of_zero hx, strip_of_zero hx]
    rw [← put_tail x] at hf hg
    exact coeff_add (nice_ray hf) (nice_ray hg) n
  · rw [strip_of_ne hx, strip_of_ne hx, strip_of_ne hx, smul_add]

theorem strip_dot {u : F → V4 F → E} (hu : niceJoint u t x) (n : ℕ) :
    niceAt (fun s => strip n (u s) x) t ∧
      dot (fun s => strip n (u s) x) t = strip n (fun y => dot (fun s => u s y) t) x := by
  by_cases hx : z x = 0
  · have h0 : niceJoint u t (pt 0 (x 0) (tail x)) := by rwa [pt_zero, put_tail]
    have h : niceJoint (fun y q => u (q ()) (pt y (x 0) (tail x))) 0 (fun _ => t) :=
      niceJoint.comp h0 (nice_proj (some ())) (niceAt_pt zero_abs).toJoint
    simp only [strip_of_zero hx]
    exact ⟨h.nice_taylor n, (coeff_D h n ()).symm⟩
  · simp only [strip_of_ne hx]
    refine ⟨niceAt.smul (niceAt.const _) hu.time, ?_⟩
    rw [dot_smul (niceAt.const _) hu.time, dot_const, zero_smul, zero_add]

variable [Collar.Theory]

theorem rayCoef_side (hf : nice f (put t w)) (hg : nice g (put t w))
    (hw : w ⬝ᵥ w = 1) (e : f =ᶠ[side (put t w)] g) (n : ℕ) :
    rayCoef n f t w = rayCoef n g t w :=
  coeff_of_pos (nice_ray hf) (nice_ray hg) (side_ray hw e) n

theorem strip_side (hf : nice f x) (hg : nice g x)
    (hx : 0 ≤ z x) (e : f =ᶠ[side x] g) (n : ℕ) :
    strip n f x = strip n g x := by
  rcases hx.eq_or_lt with hx | hx
  · rw [strip_of_zero hx.symm, strip_of_zero hx.symm]
    rw [← put_tail x] at hf hg e
    exact rayCoef_side hf hg (z_eq_zero.mp hx.symm) e n
  · rw [side_of_pos hx] at e
    exact strip_congr hf e n

theorem rayCoef_factor (hw : w ⬝ᵥ w = 1) (hg : nice g (put t w))
    (he : f =ᶠ[hood (put t w)] fun q => z q ^ n • g q) :
    Vanish n f t w ∧ rayCoef n f t w = g (put t w) := by
  let b := fun y => (co y)⁻¹ ^ n • g (pt y t w)
  have hb : niceAt b 0 :=
    niceAt.smul ((nice_co.inv (co_pos _).ne').pow n) (nice_ray hg)
  have h : (fun y => y ^ n • b y) =ᶠ[hoodAt 0] fun y => f (pt y t w) := by
    filter_upwards [abs_eventually zero_abs, tendsto_pt.eventually he] with y hy hq
    rw [hq, z_pt_eq hy hw, mul_pow, mul_smul]
  have hh := coeff_congr (niceAt.smul (niceAt.id.pow n) hb) h
  constructor
  · intro j hj
    rw [rayCoef, ← hh, coeff_pow_smul hb, ite_eq_right (not_le.mpr hj)]
  · rw [rayCoef, ← hh, coeff_pow_smul hb, ite_eq_left le_rfl, Nat.sub_self, coeff_zero]
    unfold b
    rw [co_zero, inv_one, one_pow, one_smul, pt_zero]

theorem strip_factor (hg : nice g x)
    (he : f =ᶠ[hood x] fun q => z q ^ n • g q) :
    strip n f x = g x := by
  by_cases h : z x = 0
  · have hw := z_eq_zero.mp h
    rw [← put_tail x] at hg he ⊢
    rw [strip_put hw]
    exact (rayCoef_factor hw hg he).2
  · rw [strip_of_ne h, hood_self he, inv_smul_smul₀ (pow_ne_zero _ h)]

theorem strip_eventually (hg : nice g x)
    (he : f =ᶠ[hood x] fun q => z q ^ n • g q) :
    strip n f =ᶠ[hood x] g :=
  (hg.eventually.and (hood_hood he)).mono fun _ h => strip_factor h.1 h.2

/-! ### Divisibility with a parameter

To see that `strip` is jointly smooth, we pull the input back
along the family of rays indexed redundantly by all nearby disk
points (`move` below). There we can divide by a power of the radial
parameter, with all the other variables as parameters. Then we
compose back with the radial coordinate. Like `joint_factor` this
assumes vanishing in a *joint* neighborhood.
-/

omit [Collar.Theory] in
theorem near_tail (hx : tail x ≠ 0) :
    ∀ᶠ q in hood x, tail q ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact ((nice_tail i).eventually_ne hi).mono fun _ h he => h (congrFun he i)

private theorem joint_divisible [Factor F E] {u : F → V4 F → E}
    (hu : niceJoint u t x)
    (hv : ∀ᶠ q in hoodJoint t x, z q.2 = 0 → Vanish n (u q.1) (q.2 0) (tail q.2)) :
    ∃ g, niceJoint g t x ∧
      ∀ᶠ q in hoodJoint t x, u q.1 q.2 = z q.2 ^ n • g q.1 q.2 := by
  by_cases hx : z x = 0
  swap
  · refine ⟨fun s y => (z y ^ n)⁻¹ • u s y, ?_, ?_⟩
    · exact niceJoint.smul (((nice_z _).pow n).inv (pow_ne_zero _ hx)).toJoint hu
    · exact (hoodJoint_snd.eventually ((nice_z x).eventually_ne hx)).mono
        fun _ h => (smul_inv_smul₀ (pow_ne_zero _ h) _).symm
  have hw := z_eq_zero.mp hx
  have hn := wall_ne hw
  let p := stamp t x
  let move (y : F) (q : Option (Fin 4) → F) := pt y (rest q 0) (unit (tail (rest q)))
  have hm0 : move 0 p = x := by
    change pt 0 (x 0) (unit (tail x)) = _
    rw [unit_eq hw, pt_zero, put_tail]

  have ht : niceV (fun q => unit (tail (rest q))) p :=
    (nice_unit hn).comp (g := fun q => tail (rest q)) (x := p)
      (fun i => nice_proj (some i.succ))
  have hm : niceJointV move 0 p :=
    nice_pt (nice_proj none) zero_abs (nice_proj (some (some 0))) ht.toJoint
  have ht' := tendsto_hoodJoint (nice_proj none) hm.space
  rw [hm0] at ht'
  have hc : niceJoint (fun y q => u (q none) (move y q)) 0 p :=
    niceJoint.comp (by rwa [hm0]) (nice_proj (some none)) hm
  have hne : ∀ᶠ q in hood p, tail (rest q) ≠ 0 :=
    hoodJoint_snd.eventually (near_tail hn)
  have hf : ∀ᶠ q in hood p, Vanish n (u (q none)) (rest q 0) (unit (tail (rest q))) := by
    filter_upwards [ht'.eventually hv, hne] with q hq hne
    unfold move at hq
    rw [pt_zero, tail_put, put_zero] at hq
    exact hq (z_put (dot_unit hne))
  obtain ⟨b,hb,he⟩ := joint_factor (n := n) hc hf
  let s (q : Option (Fin 4) → F) := yOf (tail (rest q))
  have hs : nice s p :=
    (nice_yOf hn).comp (g := fun q => tail (rest q)) (x := p)
      (fun i => nice_proj (some i.succ))
  have hs0 : s p = 0 := yOf_zero hw
  rw [← hs0] at hb he
  let d (q : Option (Fin 4) → F) := co (s q) ^ n • b (s q) q
  have hd : nice d p := by
    have ht := (nice_co.comp_spatial hs).pow n
    exact Spots.nice.smul ht (hb.comp_spatial hs (b := id) (fun i => nice_proj i))
  refine ⟨fun t x => d (stamp t x), ?_, ?_⟩
  · exact hd.congr (.of_forall fun q => by rw [joint, stamp_rest])
  · rw [hoodJoint, eventually_map]
    filter_upwards [hne, (tendsto_hoodJoint hs (b := id) (fun i => nice_proj i)).eventually he]
      with q hn hq
    change u (q none) (pt (yOf _) _ _) = s q ^ n • b (s q) q at hq
    rw [id_eq, pt_tail] at hq
    rw [hq, stamp_rest]
    unfold d s
    rw [← mul_smul, ← mul_pow, mul_comm, co_mul_z hn]

theorem niceJoint_strip [Factor F E] {u : F → V4 F → E}
    (hu : niceJoint u t x)
    (hv : ∀ᶠ q in hoodJoint t x, z q.2 = 0 → Vanish n (u q.1) (q.2 0) (tail q.2)) :
    niceJoint (fun s => strip n (u s)) t x := by
  obtain ⟨g,hg,he⟩ := joint_divisible hu hv
  apply hg.congr
  filter_upwards [hg.eventually, hoodJoint_hoodJoint he] with q hq e
  exact (strip_factor hq.space (hoodJoint_space.eventually e)).symm

/-! ### Order criterion -/

theorem Order.of_factor (hg : nice g x)
    (he : f =ᶠ[hood x] fun q => z q ^ n • g q) : Order n f x :=
  ⟨hg.congr (strip_eventually hg he).symm, (he.and (strip_eventually hg he)).mono
    fun _ h => by beta_reduce at *; rw [h.2]; exact h.1⟩

theorem Order.nice (hf : Order n f x) : nice f x :=
  (Spots.nice.smul ((nice_z _).pow n) hf.strip).congr hf.eqn.symm

theorem Order.of_vanish [Factor F E] (hf : Cal.nice f x)
    (hv : ∀ᶠ q in hood x, z q = 0 → Vanish n f (q 0) (tail q)) : Order n f x := by
  obtain ⟨g,hg,he⟩ := joint_divisible (t := 0) hf.toJoint (hoodJoint_snd.eventually hv)
  exact Order.of_factor hg.space (hoodJoint_space.eventually he)

theorem Order.of_here [Factor F E] (hf : Cal.nice f (put t w))
    (hv : Here t w (Vanish n f)) : Order n f (put t w) :=
  Order.of_vanish hf (Here.disk.mp hv)

theorem Order.of_ne (hx : z x ≠ 0) (hf : Cal.nice f x) (n : ℕ) : Order n f x :=
  Order.of_factor (Spots.nice.smul (((nice_z x).pow n).inv (pow_ne_zero _ hx)) hf)
    (((nice_z x).eventually_ne hx).mono fun _ h => (smul_inv_smul₀ (pow_ne_zero _ h) _).symm)

omit [Laws F F] [Collar.Theory] in
theorem Order.eventually (hf : Order n f x) : ∀ᶠ q in hood x, Order n f q :=
  (hf.strip.eventually.and (hood_hood hf.eqn)).mono fun _ h => ⟨h.1,h.2⟩

theorem Order.vanish (hf : Order n f (put t w)) (hw : w ⬝ᵥ w = 1) : Vanish n f t w :=
  (rayCoef_factor hw hf.strip hf.eqn).1

theorem Order.here (hf : Order n f (put t w)) : Here t w (Vanish n f) :=
  Here.iff.mpr ((tendsto_put.eventually hf.eventually).mono fun _ h => h.vanish)

theorem Order.congr (hf : Order n f x) (e : f =ᶠ[hood x] g) : Order n g x :=
  Order.of_factor hf.strip (e.symm.trans hf.eqn)

theorem Order.congr_side [Factor F E] (hf : Order n f x) (hg : Cal.nice g x)
    (e : f =ᶠ[side x] g) : Order n g x := by
  refine Order.of_vanish hg ?_
  filter_upwards [hf.eventually, hg.eventually, side_side e] with q hf hg e hz
  have hw := z_eq_zero.mp hz
  rw [← put_tail q] at hf hg e
  intro j hj
  rw [← rayCoef_side hf.nice hg hw e j]
  exact hf.vanish hw j hj

/-! ### Order algebra -/

theorem Order.mono (hf : Order n f x) (h : m ≤ n) : Order m f x :=
  Order.of_factor (Spots.nice.smul ((nice_z x).pow (n-m)) hf.strip)
    (hf.eqn.mono fun _ hy => by
      beta_reduce at *; rw [hy, ← mul_smul, ← pow_add, Nat.add_sub_of_le h])

theorem Order.of_nice (hf : Cal.nice f x) : Order 0 f x :=
  Order.of_factor hf (.of_forall fun _ => by beta_reduce at *; rw [pow_zero, one_smul])

theorem Order.zero (n : ℕ) (x : V4 F) : Order n (fun _ => (0 : E)) x :=
  Order.of_factor (nice_const 0) (.of_forall fun _ => (smul_zero _).symm)

theorem Order.add (hf : Order n f x) (hg : Order n g x) :
    Order n (fun y => f y + g y) x :=
  Order.of_factor (hf.strip.add hg.strip)
    ((hf.eqn.and hg.eqn).mono fun _ h => by beta_reduce at *; rw [smul_add, h.1, h.2])

theorem Order.neg (hf : Order n f x) : Order n (fun y => -f y) x :=
  Order.of_factor hf.strip.neg
    (hf.eqn.mono fun _ h => by beta_reduce at *; rw [smul_neg, h])

theorem Order.sub (hf : Order n f x) (hg : Order n g x) :
    Order n (fun y => f y - g y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Order.sum {α : Type*} {s : Finset α} {f : V4 F → α → E}
    (hf : ∀ i, Order n (fun y => f y i) x) :
    Order n (fun y => ∑ i ∈ s, f y i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Order.zero (E := E) n x
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem Order.mul (hf : Order n f x) (hg : Order m g x) :
    Order (n+m) (fun y => f y * g y) x :=
  Order.of_factor (hf.strip.mul hg.strip)
    ((hf.eqn.and hg.eqn).mono fun _ h => by
      beta_reduce at *; rw [h.1, h.2, pow_add, smul_mul_smul_comm])

theorem Order.mul_nice (hf : Order n f x) (hg : Cal.nice g x) :
    Order n (fun y => f y * g y) x :=
  hf.mul (Order.of_nice hg)

theorem Order.nice_mul (hf : Cal.nice f x) (hg : Order n g x) :
    Order n (fun y => f y * g y) x := by
  simpa only [zero_add] using (Order.of_nice hf).mul hg

theorem Order.smul_base {a : V4 F → F} (hf : Order n f x) (ha : Cal.nice a x) :
    Order n (fun y => a y • f y) x :=
  Order.of_factor (Spots.nice.smul ha hf.strip)
    (hf.eqn.mono fun _ h => by beta_reduce at *; rw [h, smul_comm])

theorem Order.mul_powZ (hf : Order n f x) (m : ℕ) :
    Order (m+n) (fun y => z y ^ m • f y) x :=
  Order.of_factor hf.strip (hf.eqn.mono fun _ h => by beta_reduce at *; rw [h, pow_add, mul_smul])

theorem Order.strip_lower (hf : Order (m+n) f x) :
    Order n (FG.strip m f) x := by
  refine Order.of_factor hf.strip (strip_eventually
    (Spots.nice.smul ((nice_z x).pow n) hf.strip) ?_)
  filter_upwards [hf.eqn] with q hq
  rw [hq, pow_add, mul_smul]

theorem Order.diff (hf : Order (n+1) f x) (i : Fin 4) : Order n (D i f) x := by
  have hz := nice_z x
  refine Order.of_factor ((Spots.nice.smul ((nice_const (↑(n+1) : F)).mul (hz.diff i))
    hf.strip).add (Spots.nice.smul hz (hf.strip.diff i))) ?_
  filter_upwards [hf.eventually] with q hq
  have hz := nice_z q
  rw [D_congr hq.nice hq.eqn, D_smul (hz.pow _) hq.strip, D_pow hz,
    Nat.add_sub_cancel, pow_succ, mul_comm _ ((z q) ^ n), mul_assoc, smul_add,
    mul_smul, mul_smul (z q ^ n)]

theorem Order.weight_diff (hf : Order n f x) (i : Fin 4) :
    Order n (fun y => z y • D i f y) x := by
  cases n with
  | zero => exact Order.of_nice (Spots.nice.smul (nice_z x) (hf.nice.diff i))
  | succ n =>
    simpa only [pow_one, Nat.add_comm 1] using (hf.diff i).mul_powZ 1

omit [Laws F F] [Laws F E] [Collar.Theory] in
theorem Order.eq_zero (hf : Order n f x) (hx : z x = 0) (hn : 0 < n) : f x = 0 := by
  rw [hood_self hf.eqn]
  beta_reduce
  rw [hx, zero_pow hn.ne', zero_smul]

section

variable {f g : V4 F → ι → E}
variable {u : F → V4 F → ι → E}

/-! Pointwise array versions of the scalar lemmas. -/

section
omit [Laws F E] [Collar.Theory]
omit [Laws F F] [LinearOrder F] [IsStrictOrderedRing F] [City F] [Spots F F]

omit [Streets F] [Algebra F E] in
theorem vanishV_iff :
    VanishV n f t w ↔ ∀ i, Vanish n (fun y => f y i) t w := by
  constructor
  · intro h i r hr
    exact congrArg (fun b : ι → E => b i) (h r hr)
  · intro h r hr
    ext i
    exact h i r hr

omit [Streets F] in
theorem stripV_of_ne (hx : z x ≠ 0) :
    stripV n f x = (z x ^ n)⁻¹ • f x := by
  ext i
  exact strip_of_ne hx

omit [Streets F] in
theorem stripV_of_zero (hx : z x = 0) :
    stripV n f x = rayCoefV n f (x 0) (tail x) := by
  ext i
  exact strip_of_zero hx

theorem OrderV.strip (hf : OrderV n f x) : niceV (stripV n f) x :=
  fun i => (hf i).strip

theorem OrderV.eqn [Finite ι] (hf : OrderV n f x) :
    f =ᶠ[hood x] fun q => z q ^ n • stripV n f q := by
  simp only [EventuallyEq, funext_iff, eventually_all]
  exact fun i => (hf i).eqn

end

omit [Laws F E] [Laws F F] [Collar.Theory] in
theorem OrderV.eq_zero (hf : OrderV n f x) (hx : z x = 0) (hn : 0 < n) : f x = 0 := by
  ext i
  exact (hf i).eq_zero hx hn

section
omit [Collar.Theory]

theorem nice_rayV (hf : niceV f (put t w)) :
    niceAtV (fun y => f (pt y t w)) 0 :=
  fun i => nice_ray (hf i)

theorem nice_rayCoefV (hf : niceV f (put t w)) (n : ℕ) :
    niceJointV (rayCoefV n f) t w :=
  fun i => nice_rayCoef (hf i) n

theorem stripV_add (hf : niceV f x) (hg : niceV g x) (n : ℕ) :
    stripV n (fun y => f y + g y) x = stripV n f x + stripV n g x := by
  ext i
  exact strip_add (hf i) (hg i) n

theorem niceAt_stripV (hu : niceJointV u t x) (n : ℕ) :
    niceAtV (fun s => stripV n (u s) x) t :=
  fun i => (strip_dot (hu i) n).1

theorem dotV_stripV (hu : niceJointV u t x) (n : ℕ) :
    dotV (fun s => stripV n (u s) x) t = stripV n (fun y => dotV (fun s => u s y) t) x := by
  ext i
  exact (strip_dot (hu i) n).2

omit [Laws F F] in
theorem OrderV.eventually [Finite ι] (hf : OrderV n f x) : ∀ᶠ q in hood x, OrderV n f q := by
  simp only [OrderV, eventually_all]
  exact fun i => (hf i).eventually

end

theorem niceJoint_stripV [Factor F E] (hu : niceJointV u t x)
    (hv : ∀ᶠ q in hoodJoint t x, z q.2 = 0 → VanishV n (u q.1) (q.2 0) (tail q.2)) :
    niceJointV (fun s => stripV n (u s)) t x :=
  fun i => niceJoint_strip (hu i) (hv.mono fun _ h hz => vanishV_iff.mp (h hz) i)

theorem stripV_factor (hg : niceV g x)
    (he : f =ᶠ[hood x] fun q => z q ^ n • g q) :
    stripV n f x = g x := by
  ext i
  exact strip_factor (hg i) (he.mono fun _ h => congrArg (fun b => b i) h)

theorem stripV_side (hf : niceV f x) (hg : niceV g x)
    (hx : 0 ≤ z x) (e : f =ᶠ[side x] g) (n : ℕ) :
    stripV n f x = stripV n g x := by
  ext i
  exact strip_side (hf i) (hg i) hx (e.mono fun _ h => congrArg (fun b => b i) h) n

namespace OrderV

theorem nice (hf : OrderV n f x) : niceV f x :=
  fun i => (hf i).nice

theorem vanish (hf : OrderV n f (put t w)) (hw : w ⬝ᵥ w = 1) : VanishV n f t w :=
  vanishV_iff.mpr fun i => (hf i).vanish hw

theorem here [Finite ι] (hf : OrderV n f (put t w)) : Here t w (VanishV n f) :=
  Here.iff.mpr ((tendsto_put.eventually hf.eventually).mono fun _ h => h.vanish)

theorem of_factor (hg : niceV g x)
    (he : f =ᶠ[hood x] fun q => z q ^ n • g q) : OrderV n f x :=
  fun i => Order.of_factor (hg i) (he.mono fun _ h => congrArg (fun b => b i) h)

theorem of_ne (hx : z x ≠ 0) (hf : niceV f x) (n : ℕ) : OrderV n f x :=
  fun i => Order.of_ne hx (hf i) n

theorem of_vanish [Factor F E] (hf : niceV f x)
    (hv : ∀ᶠ q in hood x, z q = 0 → VanishV n f (q 0) (tail q)) :
    OrderV n f x :=
  fun i => Order.of_vanish (hf i) (hv.mono fun _ h hz => vanishV_iff.mp (h hz) i)

theorem of_here [Factor F E] (hf : niceV f (put t w))
    (hv : Here t w (VanishV n f)) : OrderV n f (put t w) :=
  OrderV.of_vanish hf (Here.disk.mp hv)

theorem congr (hf : OrderV n f x) (e : f =ᶠ[hood x] g) : OrderV n g x :=
  fun i => (hf i).congr (e.mono fun _ h => congrArg (fun b => b i) h)

theorem congr_side [Factor F E] (hf : OrderV n f x) (hg : niceV g x)
    (e : f =ᶠ[side x] g) : OrderV n g x :=
  fun i => (hf i).congr_side (hg i) (e.mono fun _ h => congrArg (fun b => b i) h)

theorem mono (hf : OrderV n f x) (h : m ≤ n) : OrderV m f x :=
  fun i => (hf i).mono h

theorem of_nice (hf : niceV f x) : OrderV 0 f x :=
  fun i => Order.of_nice (hf i)

theorem add (hf : OrderV n f x) (hg : OrderV n g x) : OrderV n (fun y => f y + g y) x :=
  fun i => (hf i).add (hg i)

theorem sub (hf : OrderV n f x) (hg : OrderV n g x) : OrderV n (fun y => f y - g y) x :=
  fun i => (hf i).sub (hg i)

theorem smul {a : V4 F → E} (hf : OrderV n f x) (ha : Order m a x) :
    OrderV (m+n) (fun y => a y • f y) x :=
  fun i => ha.mul (hf i)

theorem smul_base {a : V4 F → F} (hf : OrderV n f x) (ha : Cal.nice a x) :
    OrderV n (fun y => a y • f y) x :=
  fun i => (hf i).smul_base ha

theorem mul_powZ (hf : OrderV n f x) (m : ℕ) :
    OrderV (m+n) (fun y => z y ^ m • f y) x :=
  fun i => (hf i).mul_powZ m

end OrderV

end

section

variable {f g : V4 F → Matrix ι κ E}
variable {u : F → V4 F → Matrix ι κ E}

/-! Pointwise array versions of the scalar lemmas. -/

section
omit [Laws F E] [Collar.Theory]
omit [Laws F F] [LinearOrder F] [IsStrictOrderedRing F] [City F] [Spots F F]

omit [Streets F] [Algebra F E] in
theorem vanishM_iff :
    VanishM n f t w ↔ ∀ i j, Vanish n (fun y => f y i j) t w := by
  constructor
  · intro h i j r hr
    exact congrArg (fun b : Matrix ι κ E => b i j) (h r hr)
  · intro h r hr
    ext i j
    exact h i j r hr

omit [Streets F] in
theorem stripM_of_ne (hx : z x ≠ 0) :
    stripM n f x = (z x ^ n)⁻¹ • f x := by
  ext i j
  exact strip_of_ne (f := fun y => f y i j) hx

omit [Streets F] in
theorem stripM_of_zero (hx : z x = 0) :
    stripM n f x = rayCoefM n f (x 0) (tail x) := by
  ext i j
  exact strip_of_zero (f := fun y => f y i j) hx

theorem OrderM.strip (hf : OrderM n f x) : niceM (stripM n f) x :=
  fun i j => (hf i j).strip

theorem OrderM.eqn [Finite ι] [Finite κ] (hf : OrderM n f x) :
    f =ᶠ[hood x] fun q => z q ^ n • stripM n f q := by
  have h : ∀ᶠ q in hood x, ∀ i j, f q i j = (z q ^ n • stripM n f q) i j := by
    simp only [eventually_all]
    exact fun i j => (hf i j).eqn
  exact h.mono fun _ h => Matrix.ext h

end

omit [Laws F E] [Laws F F] [Collar.Theory] in
theorem OrderM.eq_zero (hf : OrderM n f x) (hx : z x = 0) (hn : 0 < n) : f x = 0 := by
  ext i j
  exact (hf i j).eq_zero hx hn

section
omit [Collar.Theory]

theorem nice_rayM (hf : niceM f (put t w)) :
    niceAtM (fun y => f (pt y t w)) 0 :=
  fun i j => nice_ray (hf i j)

theorem nice_rayCoefM (hf : niceM f (put t w)) (n : ℕ) :
    niceJointM (rayCoefM n f) t w :=
  fun i j => nice_rayCoef (hf i j) n

theorem stripM_add (hf : niceM f x) (hg : niceM g x) (n : ℕ) :
    stripM n (fun y => f y + g y) x = stripM n f x + stripM n g x := by
  ext i j
  exact strip_add (hf i j) (hg i j) n

theorem niceAt_stripM (hu : niceJointM u t x) (n : ℕ) :
    niceAtM (fun s => stripM n (u s) x) t :=
  fun i j => (strip_dot (hu i j) n).1

theorem dotM_stripM (hu : niceJointM u t x) (n : ℕ) :
    dotM (fun s => stripM n (u s) x) t = stripM n (fun y => dotM (fun s => u s y) t) x := by
  ext i j
  exact (strip_dot (hu i j) n).2

omit [Laws F F] in
theorem OrderM.eventually [Finite ι] [Finite κ] (hf : OrderM n f x) :
    ∀ᶠ q in hood x, OrderM n f q := by
  simp only [OrderM, eventually_all]
  exact fun i j => (hf i j).eventually

end

theorem niceJoint_stripM [Factor F E] (hu : niceJointM u t x)
    (hv : ∀ᶠ q in hoodJoint t x, z q.2 = 0 → VanishM n (u q.1) (q.2 0) (tail q.2)) :
    niceJointM (fun s => stripM n (u s)) t x :=
  fun i j => niceJoint_strip (hu i j) (hv.mono fun _ h hz => vanishM_iff.mp (h hz) i j)

theorem stripM_factor (hg : niceM g x)
    (he : f =ᶠ[hood x] fun q => z q ^ n • g q) :
    stripM n f x = g x := by
  ext i j
  exact strip_factor (hg i j) (he.mono fun _ h => congrArg (fun b => b i j) h)

theorem stripM_side (hf : niceM f x) (hg : niceM g x)
    (hx : 0 ≤ z x) (e : f =ᶠ[side x] g) (n : ℕ) :
    stripM n f x = stripM n g x := by
  ext i j
  exact strip_side (hf i j) (hg i j) hx (e.mono fun _ h => congrArg (fun b => b i j) h) n

namespace OrderM

theorem nice (hf : OrderM n f x) : niceM f x :=
  fun i j => (hf i j).nice

theorem vanish (hf : OrderM n f (put t w)) (hw : w ⬝ᵥ w = 1) : VanishM n f t w :=
  vanishM_iff.mpr fun i j => (hf i j).vanish hw

theorem here [Finite ι] [Finite κ] (hf : OrderM n f (put t w)) : Here t w (VanishM n f) :=
  Here.iff.mpr ((tendsto_put.eventually hf.eventually).mono fun _ h => h.vanish)

theorem of_factor (hg : niceM g x)
    (he : f =ᶠ[hood x] fun q => z q ^ n • g q) : OrderM n f x :=
  fun i j => Order.of_factor (hg i j) (he.mono fun _ h => congrArg (fun b => b i j) h)

theorem of_ne (hx : z x ≠ 0) (hf : niceM f x) (n : ℕ) : OrderM n f x :=
  fun i j => Order.of_ne hx (hf i j) n

theorem of_vanish [Factor F E] (hf : niceM f x)
    (hv : ∀ᶠ q in hood x, z q = 0 → VanishM n f (q 0) (tail q)) :
    OrderM n f x :=
  fun i j => Order.of_vanish (hf i j) (hv.mono fun _ h hz => vanishM_iff.mp (h hz) i j)

theorem of_here [Factor F E] (hf : niceM f (put t w))
    (hv : Here t w (VanishM n f)) : OrderM n f (put t w) :=
  OrderM.of_vanish hf (Here.disk.mp hv)

theorem congr (hf : OrderM n f x) (e : f =ᶠ[hood x] g) : OrderM n g x :=
  fun i j => (hf i j).congr (e.mono fun _ h => congrArg (fun b => b i j) h)

theorem congr_side [Factor F E] (hf : OrderM n f x) (hg : niceM g x)
    (e : f =ᶠ[side x] g) : OrderM n g x :=
  fun i j => (hf i j).congr_side (hg i j) (e.mono fun _ h => congrArg (fun b => b i j) h)

theorem mono (hf : OrderM n f x) (h : m ≤ n) : OrderM m f x :=
  fun i j => (hf i j).mono h

theorem of_nice (hf : niceM f x) : OrderM 0 f x :=
  fun i j => Order.of_nice (hf i j)

theorem add (hf : OrderM n f x) (hg : OrderM n g x) : OrderM n (fun y => f y + g y) x :=
  fun i j => (hf i j).add (hg i j)

theorem sub (hf : OrderM n f x) (hg : OrderM n g x) : OrderM n (fun y => f y - g y) x :=
  fun i j => (hf i j).sub (hg i j)

theorem smul {a : V4 F → E} (hf : OrderM n f x) (ha : Order m a x) :
    OrderM (m+n) (fun y => a y • f y) x :=
  fun i j => ha.mul (hf i j)

theorem smul_base {a : V4 F → F} (hf : OrderM n f x) (ha : Cal.nice a x) :
    OrderM n (fun y => a y • f y) x :=
  fun i j => (hf i j).smul_base ha

theorem mul_powZ (hf : OrderM n f x) (m : ℕ) :
    OrderM (m+n) (fun y => z y ^ m • f y) x :=
  fun i j => (hf i j).mul_powZ m

end OrderM

end

section

variable [Fintype κ]

theorem OrderV.dotProduct {f g : V4 F → κ → E}
    (hf : OrderV n f x) (hg : OrderV m g x) :
    Order (n+m) (fun y => f y ⬝ᵥ g y) x :=
  Order.sum (fun i => (hf i).mul (hg i))

variable {A : V4 F → Matrix ι κ E}

theorem OrderM.mul {α : Type} {B : V4 F → Matrix κ α E}
    (hA : OrderM n A x) (hB : OrderM m B x) :
    OrderM (n+m) (fun y => A y * B y) x :=
  fun i j => Order.sum (fun k => (hA i k).mul (hB k j))

theorem OrderM.mul_nice {α : Type} {B : V4 F → Matrix κ α E}
    (hA : OrderM n A x) (hB : niceM B x) :
    OrderM n (fun y => A y * B y) x :=
  hA.mul (OrderM.of_nice hB)

theorem OrderM.nice_mul {α : Type} {B : V4 F → Matrix κ α E}
    (hA : niceM A x) (hB : OrderM n B x) :
    OrderM n (fun y => A y * B y) x := by
  simpa only [zero_add] using (OrderM.of_nice hA).mul hB

theorem OrderM.mulVec {g : V4 F → κ → E}
    (hA : OrderM n A x) (hg : OrderV m g x) :
    OrderV (n+m) (fun y => A y *ᵥ g y) x :=
  fun i => OrderV.dotProduct (hA i) hg

end

theorem OrderM.pair {A B : V4 F → M4 E}
    (hA : OrderM n A x) (hB : OrderM m B x) :
    Order (n+m) (fun y => EE.pair (A y) (B y)) x :=
  Order.sum (fun i => Order.sum (fun j => (hA i j).mul (hB i j)))

/-! ## Some low orders -/

theorem order_one [Factor F E] (hf : nice f x)
    (hv : ∀ᶠ q in hood x, z q = 0 → f q = 0) : Order 1 f x := by
  refine Order.of_vanish hf (hv.mono fun q hq hz j hj => ?_)
  rw [show j = 0 by omega, rayCoef_zero, put_tail, hq hz]

theorem orderM_one [Factor F E] {A : V4 F → Matrix ι κ E} (hf : niceM A x)
    (hv : ∀ᶠ q in hood x, z q = 0 → A q = 0) : OrderM 1 A x :=
  fun i j => order_one (hf i j) (hv.mono fun _ hq hz =>
    congrArg (fun b => b i j) (hq hz))

theorem OrderM.jet_zero {h : Disk F E} (hh : OrderM 3 h x) (hx : z x = 0) :
    WAction.jet h x = 0 := by
  refine Prod.ext (hh.eq_zero hx (by decide)) (Prod.ext ?_ ?_)
  · ext i j k
    exact ((hh j k).diff i).eq_zero hx (by decide)
  · ext i j k l
    exact (((hh k l).diff j).diff i).eq_zero hx (by decide)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG

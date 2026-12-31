module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Paper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Final
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Reading determinant tests along a glider

Pocket metric as a **function of pitch and angle** (`plate`). No depth
origin needed. Turning and sliding tests in these variables. In particular:

* The plate has good analytic widths on a naked glider. Specifically
  see the hypothesis `Rim` here, verified separately using belt
  coordinates.
* `Front`: having the tests at the marked angles on the naked
  main glider; `TrimPasses` contract.
* Comparison between two naked gliders. By going through
  the per-coordinate plate we don't need the depths, or
  even the placements at which the tests are aimed, to agree.
* From naked to final annulus: first slides on the naked one
  (still good analytic widths), then a much smaller change to
  metric and chart over a narrow band.

This is part of the station preparation, ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Glide Stage Matrix

lemma across {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {x y z : A} {r} (h : Price r (x-y)) (g : Price r (y-z)) : Price r (x-z) := by
  rw [← sub_add_sub_cancel x y]
  exact h.add g

lemma onward {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {x y z : A} {r} (h : y ∈ disc r x) (g : z ∈ disc r y) : z ∈ disc r x := by
  change High _ _
  rw [← sub_add_sub_cancel z y]
  exact High.add g h

section
variable [Zoom]

/-- From glider-coordinate to unboosted pocket metric. -/
def gauge (b : Spine K) : KMat 4 4 :=
  diagonal ![b.len * b.red, b.len/3, 1, 1]

def plate (b : Spine K) (z : K × K) : KMat 4 4 :=
  (gauge b)ᵀ * b.g ![0,0,z.1,z.2] * gauge b

variable {b : Ann K} {w : ℝ}

private lemma jac_pocket (b : Ann K) (u) :
    Glide.jac b.pocket u = b.a⁻¹ • gauge b.toSpine := by
  have eq : b.pocket = fun v =>
      ![0,0,b.pdag,0] + (b.a⁻¹ • gauge b.toSpine) *ᵥ v := by
    funext v i
    rw [gauge, smul_mulVec, Pi.add_apply, Pi.smul_apply,
      mulVec_diagonal, smul_eq_mul, Ann.pocket]
    fin_cases i <;> simp [Spine.pocketUnit, Ann.atDepth] <;> ring
  rw [eq]
  suffices ∀ c M, Glide.jac (fun v => c + M *ᵥ v) u = M from this _ _
  intro c M
  ext i j
  have h : HasDifZ (fun v => c + M *ᵥ v) u (Pi.single j 1)
      (0 + M *ᵥ Pi.single j 1) :=
    .add (.const c) (HasDifZ.id.linear M.toLin')
  rw [zero_add, mulVec_single_one] at h
  exact (h.apply i).difZ

private lemma stationary (a : b.Regular w) (q : KV 4) (h : q ∈ b.band) :
    b.g ![0,0,q 2,q 3] = b.g q := by
  rw [← a.g_slide h (-q 0) (-q 1)]
  congr 1
  ext i
  rw [slide, Pi.add_apply]
  fin_cases i <;> simp

lemma gPocket_plate (a : b.Regular w) {u} (h : u ∈ b.pocketBand) :
    b.gPocket u = plate b.toSpine (b.atDepth (u 2), u 3 / b.a) := by
  rw [Ann.gPocket, Glide.pull, jac_pocket, transpose_smul, smul_mul, smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul,
    sq, mul_assoc b.a b.a, mul_inv_cancel₀ a.a.pos.ne',
    mul_one, mul_inv_cancel₀ a.a.pos.ne', one_smul, ← stationary a (b.pocket u) h]
  rfl

lemma plate_good (a : b.Regular w) {z : K × K} (h : b.Wide z.1) :
    (plate b.toSpine z).IsSymm ∧
    ∀ i j, |plate b.toSpine z i j - keta 4 i j| ≤ 1 / 10000 := by
  let u := ![0,0,b.x z.1,z.2*b.a]
  have e : (b.atDepth (u 2), u 3 / b.a) = z :=
    Prod.ext (b.atDepth_x a.a.pos.ne' _) (mul_div_cancel_right₀ _ a.a.pos.ne')
  have m : u ∈ b.pocketBand := by rw [← e] at h; exact h
  rw [←e, ←gPocket_plate a m]
  exact ⟨a.pocket_symm m, a.close m⟩

lemma plate_turn (a : b.Regular w) {p} (h : b.Wide p) (t) {v} (hv : Turn v) :
    plate b.toSpine (p,t+v) = plate b.toSpine (p,t) := by
  have d : Deck ![0,0,0,v] :=
    ⟨rfl, show Turn 0 by rw [Turn, zero_div]; exact .zero, rfl, hv⟩
  have e : ![0,0,p,t+v] = ![0,0,p,t] + ![0,0,0,v] := by
    ext i; fin_cases i <;> simp
  simp only [plate, e, a.g_deck (q := ![0,0,p,t]) h d]

lemma central (a : b.Regular w) {p} (h : p ∈ disc 0 b.p₀) : b.Wide p := by
  unfold Spine.Wide
  zprice +sign [a.wide.inv, a.wide.pos, h]

variable {q : KV 4}

private lemma price_unit (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j
  rw [Pi.single_apply]
  split <;> zprice []

lemma price_eta {A : KMat 4 4}
    (h : ∀ i j, |A i j - keta 4 i j| ≤ 1 / 10000) : Price 0 A := by
  intro i j
  have hi := h i j
  rw [keta, diagonal_apply] at hi
  split_ifs at hi <;> zprice +sign [hi]

variable [ArcTheory]

private lemma jac_price (a : b.Regular w) (hq : q ∈ b.band) :
    Price (-w) (Glide.jac b.chart q) := by
  intro i j
  have f := (a.chart_reg.hol q hq).apply i
  let c := b.chart q i
  have g := (f.sub (.const c)).price_difZ_disc
    (fun y hy => (a.chart_reg.diff q hq y hy).price.apply i)
    (show q ∈ disc w q by zprice []) (price_unit j)
  rw [zero_add, zero_sub,
    (((f.atZ (.disc ..)).hasDifZ _).sub (.const c)).difZ, sub_zero] at g
  exact g

variable {c : Ann K} {r : ℝ}

/-- Cost assessed on overlap; asymmetrically, ask for the
Cartesian metric proximity on chart images for b. -/
structure Near (b c : Ann K) (r : ℝ) : Prop where
  chart {q : KV 4} : q ∈ b.band → q ∈ c.band → Price r (c.chart q - b.chart q)
  cart {q : KV 4} : q ∈ b.band → q ∈ c.band →
    Price r (c.gCart (b.chart q) - b.gCart (b.chart q))

private lemma Near.jac (h : Near b c r)
    (a : b.Regular w) (d : c.Regular w)
    (hq : q 2 ∈ disc 0 b.p₀) (gq : q 2 ∈ disc 0 c.p₀) :
    Price (r-w) (Glide.jac c.chart q - Glide.jac b.chart q) := by
  intro i j
  have f := (a.chart_reg.hol q (central a hq)).apply i
  have g := (d.chart_reg.hol q (central d gq)).apply i
  have e := (g.sub f).price_difZ_disc (p := r)
    (fun y hy => (h.chart (q := y)
      (central a (onward hq (((show High _ _ from hy).apply 2).mono a.width)))
      (central d (onward gq (((show High _ _ from hy).apply 2).mono a.width)))).apply i)
    (show q ∈ disc w q by zprice []) (price_unit j)
  rw [add_zero, (g.atZ (.disc ..)).difZ_sub (f.atZ (.disc ..))] at e
  exact e

private lemma Near.g (h : Near b c r)
    (a : b.Regular w) (d : c.Regular w) (len : c.len = b.len)
    (hq : q 2 ∈ disc 0 b.p₀) (gq : q 2 ∈ disc 0 c.p₀)
    (hr : w < r) :
    Price (r-6*w) (c.g q - b.g q) := by
  have qb : q ∈ b.band := central a hq
  have qc : q ∈ c.band := central d gq
  have eb := a.cart_reg.val _ (a.toCharted.into qb) (b.chart q) (by zprice [])
  have ec := d.cart_reg.val _ (d.toCharted.into qc) (c.chart q) (by zprice [])
  have δ := (d.cart_reg.hol _ (d.toCharted.into qc)).price_sub_disc
    (d.cart_reg.val _ (d.toCharted.into qc))
    (by zprice []) (by zprice [h.chart qb qc, hr]) (h.chart qb qc)
  have Δ : Price (r-2*w) (c.gCart (c.chart q) - b.gCart (b.chart q)) := by
    exact across (δ.mono (by price [])) ((h.cart qb qc).mono (by price [a.width]))
  rw [Spine.g, Spine.g, Glide.pull, Glide.pull, len, ← smul_sub, ← inv_pow]
  have id (A B M N : KMat 4 4) :
      Aᵀ*M*A - Bᵀ*N*B = (A-B)ᵀ*M*A + Bᵀ*(M-N)*A + Bᵀ*N*(A-B) := by
    rw [transpose_sub, sub_mul, sub_mul, mul_sub Bᵀ, sub_mul, mul_sub,
      sub_add_sub_cancel, sub_add_sub_cancel]
  rw [id]
  zprice [Δ, a.len.inv, a.width, h.jac a d hq gq, eb, ec, jac_price a qb, jac_price d qc]

lemma Near.estimate (h : Near b c r)
    (a : b.Regular w) (d : c.Regular w) (len : c.len = b.len)
    {z : K × K} (hz : z.1 ∈ disc 0 b.p₀) (gz : z.1 ∈ disc 0 c.p₀)
    (hr : w < r) :
    Price (r-6*w) (plate c.toSpine z - plate b.toSpine z) := by
  have eq : gauge c.toSpine = gauge b.toSpine := by
    rw [gauge, gauge, len, a.red, d.red]
  have p : Price 0 (gauge b.toSpine) := by
    have pl : Price 0 b.len := by zprice +sign [a.len_small, a.len.pos]
    intro i j
    rw [gauge, a.red, diagonal_apply]
    split
    · fin_cases i <;> simp <;> zprice [pl]
    · exact .zero
  rw [plate, plate, eq, ← sub_mul, ← mul_sub]
  zprice [p, h.g a d len (q := ![0,0,z.1,z.2]) hz gz hr]

end

/-! ## Applications in a block -/

variable [Request] [Design] [Block]

def lattice : Lane → K
  | .main => 1
  | .disk _ => Round.mzZ

def shift (b : Spine K) (z : K × K) (v : KV 4) : K × K :=
  (z.1 + v 2 / b.a, z.2 + v 3 / b.a)

/-- Test setting at pitch/angle z in a naked glider.
No dependence on markings or depth origin. -/
def shot (l : Lane) (b : Spine K) (z : K × K) : Film K where
  g v := plate b (shift b z v)
  lam := 0
  freq := lattice l * (b.pocketUnit / 3)

def depthVal : Lane → ℝ
  | .main => 1.9 * hVal
  | .disk _ => 0

section
variable [Loop]

/-- Fixed scales, at either naked or final glider. -/
structure Sized (l : Lane) (b : Spine K) : Prop where
  depth : b.a = mon (depthVal l)
  len : b.len = (Belt.base l).len
  length : ExactPrice DVal b.len

variable {l : Lane} {b : Spine K}

lemma sized_of_position [Ridge] (h : b.Position (.base l)) (hb : b.len ≠ 0) : Sized l b := by
  refine ⟨?_, h.len, ?_⟩
  · rw [h.depth]
    cases l
    · rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right (by intro h; cases h)]
      exact mon_zero.symm
  · have e : b.len = mon DVal * K.real (Loop.L l) := h.len
    rw [e] at hb ⊢
    zprice [hb]

lemma Sized.a (h : Sized l b) : ExactPrice (depthVal l) b.a := by
  rw [h.depth]; exact .mon _

lemma Sized.unit (h : Sized l b) :
    ExactPrice (DVal - depthVal l) b.pocketUnit := by
  unfold Spine.pocketUnit; exact h.length.div h.a

lemma Sized.same {c : Spine K} (h : Sized l b) (g : Sized l c) :
    b.pocketUnit = c.pocketUnit := by
  rw [Spine.pocketUnit, Spine.pocketUnit, h.len, g.len, h.depth, g.depth]

lemma Sized.freq (h : Sized l b) :
    Price (-(s 402 : ℝ)) (lattice l * (b.pocketUnit / 3)) ∧
    Low (-(s 399 : ℝ)) (lattice l * (b.pocketUnit / 3)) := by
  have u := h.unit
  cases l <;> rw [depthVal] at u <;> rw [lattice] <;>
    zprice [u, Round.mz_exact]

lemma Sized.shift {w r : ℝ} (h : Sized l b)
    (hw : r + depthVal l ≤ w) (z) :
    Set.MapsTo (shift b z) (disc w 0) (disc r z) := by
  intro v hv
  have hv' : High w v := by zprice [hv]
  change High r _
  have hi (i : Fin 4) : High r (v i / b.a) := by
    zprice [hv'.apply i, hw, h.a]
  change High r ((z + (v 2 / b.a, v 3 / b.a)) - z)
  rw [add_sub_cancel_left]
  zprice [hi 2, hi 3]

end

lemma depth_small (l) : s 284 + depthVal l ≤ (s 450 : ℝ) := by
  cases l <;> rw [depthVal] <;> price []

lemma hol_shift (b : Spine K) (z) {U} : Hol (shift b z) U := by
  unfold shift
  simp only [div_eq_mul_inv]
  exact .pair (.add (.const _) (.mul (.apply .id _) (.const _)))
    (.add (.const _) (.mul (.apply .id _) (.const _)))

section
variable [Loop] {l : Lane} {b c : Ann K} {z y : K × K}

/-- Inputs on the naked glider. -/
structure Rim (l : Lane) (b : Ann K) : Prop where
  regular : b.Regular (s 410)
  sized : Sized l b.toSpine
  hol {z : K × K} : z.1 ∈ disc 0 b.p₀ → Hol (plate b.toSpine) (disc (s 284) z)

omit [Loop] in
lemma first {w : ℝ} {p : K} (hz : z.1 ∈ disc 0 p)
    (hy : y ∈ disc w z) (hw : 0 ≤ w) : y.1 ∈ disc 0 p :=
  onward hz (((show High _ _ from hy).fst).mono hw)

namespace Rim

lemma cheap (a : Rim l b) (hz : z.1 ∈ disc 0 b.p₀) :
    ∀ y ∈ disc (s 284) z, Price 0 (plate b.toSpine y) :=
  fun _ hy => price_eta (plate_good a.regular (central a.regular
    (onward hz (((show High _ _ from hy).fst).mono (by price []))))).2

lemma clear (a : Rim l b) (hz : z.1 ∈ disc 0 b.p₀)
    {w : ℝ} (hw : s 284 + depthVal l ≤ w) :
    (shot l b.toSpine z).Clear w := by
  have eq : (shot l b.toSpine z).g 0 = plate b.toSpine z := by simp [shot, shift]
  have good := plate_good (z := z) a.regular (central a.regular hz)
  refine ⟨Film.level_of_near (by rw [eq]; exact good.1)
    (by rw [eq, mink_keta]; exact good.2), ?_,
    (a.hol hz).comp (hol_shift ..) (a.sized.shift hw z),
    fun _ hv => a.cheap hz _ (a.sized.shift hw z hv), .zero⟩
  cases l <;> rw [depthVal] at hw <;> price [hw]

lemma broad (a : Rim l b) (hz : z.1 ∈ disc 0 b.p₀) :
    (shot l b.toSpine z).Broad :=
  ⟨a.clear hz (depth_small l), a.sized.freq.1, a.sized.freq.2.mono (by price [])⟩

lemma turn (a : Rim l b) (hz : z.1 ∈ disc 0 b.p₀)
    {u} (hu : Turn u) (r : ℝ) :
    Film.Drift (shot l b.toSpine z) (shot l b.toSpine (z.1,z.2+u)) (s 450) r := by
  refine ⟨(a.broad hz).toClear, (a.broad (z := (z.1,z.2+u)) hz).toClear, ?_, by simp [shot], rfl,
    (a.broad hz).price.mono (by price [])⟩
  intro v hv
  have h := a.sized.shift (depth_small l) z hv
  have hz' := central a.regular (first hz h (by price []))
  unfold shift at hz'
  simp only [shot, shift]
  rw [add_right_comm z.2, plate_turn a.regular hz' _ hu, sub_self]
  exact .zero

omit [Loop] in
private lemma shift_sub (z y : K × K) (b : Spine K) (v) :
    shift b y v - shift b z v = y-z :=
  Prod.ext (add_sub_add_right_eq_sub _ _ _) (add_sub_add_right_eq_sub _ _ _)

lemma slide [ArcTheory] (a : Rim l b) (hz : z.1 ∈ disc 0 b.p₀)
    {r} (hy : Price r (y-z)) (hr : s 284 < r) :
    Film.Drift (shot l b.toSpine z) (shot l b.toSpine y) (s 450) (r - s 284) := by
  have d : y ∈ disc (s 284) z := hy.high hr
  refine ⟨(a.broad hz).toClear, (a.broad (first hz d (by price []))).toClear,
    ?_, by simp [shot], rfl, (a.broad hz).price.mono (by price [])⟩
  intro v hv
  have dx := a.sized.shift (depth_small l)
  have g : Price r (shift b.toSpine y v - shift b.toSpine z v) := by
    rwa [shift_sub]
  exact ((a.hol hz).price_sub_disc (a.cheap hz)
    (onward d (dx _ hv)) (dx _ hv) g).mono (by rw [zero_add])

lemma compare [ArcTheory] (a : Rim l b) (d : Rim l c)
    (hz : z.1 ∈ disc 0 b.p₀) (gz : z.1 ∈ disc 0 c.p₀)
    {r} (h : Near b c r) (hr : s 410 < r) :
    Film.Drift (shot l b.toSpine z) (shot l c.toSpine z)
      (s 450) (r - 6 * s 410) := by
  refine ⟨(a.broad hz).toClear, (d.broad gz).toClear,
    ?_, by simp [shot], ?_, (a.broad hz).price.mono (by price [])⟩
  · intro v hv
    have s : shift c.toSpine z v = shift b.toSpine z v := by
      rw [shift, shift, a.sized.depth, d.sized.depth]
    simp only [shot, s]
    have m := a.sized.shift (depth_small l) z hv
    exact h.estimate a.regular d.regular (d.sized.len.trans a.sized.len.symm)
      (first hz m (by price [])) (first gz m (by price [])) hr
  · simp only [shot, d.sized.same a.sized]

end Rim

/-- Center in pocket units to pitch/angle. -/
def point (b : Ann K) (u : KV 4) : K × K :=
  (b.atDepth (u 2), u 3 / b.a)

omit [Loop] in
lemma point_add (b : Ann K) (u v) :
    point b (u + v) = shift b.toSpine (point b u) v := by
  simp only [point, shift, Ann.atDepth, Pi.add_apply, add_div, add_assoc]

def take (l : Lane) (c : Ann K) (u) := pocket c (lambda .base) (lattice l) u

lemma take_price (h : Sized l c.toSpine) (u) :
    Price (s 799) (take l c u).lam := by
  change Price _ (c.pocketUnit ^ 2 * (-3 * (mon (s 800)) ^ 2))
  have g := h.unit
  cases l <;> rw [depthVal] at g <;> zprice [g]

lemma take_clear {w : ℝ} (a : c.Regular w) (h : Sized l c.toSpine)
    (hw : s 450 ≤ w) {u} (hu : (point c u).1 ∈ disc 0 c.p₀) :
    (take l c u).Clear w := by
  have m : u ∈ c.pocketBand := central a hu
  refine ⟨level_pocket a m, a.width, (a.pocket_reg.hol _ m).comp
    (.add (.const _) .id) (fun _ hv => ?_), ?_,
    (take_price h _).mono (by price [a.width])⟩
  · simp only [disc, Set.mem_ofPred, add_sub_cancel_left, sub_zero] at hv ⊢
    exact hv
  · intro v hv
    have z : (point c (u+v)).1 ∈ disc 0 c.p₀ := by
      rw [point_add]
      exact first hu (h.shift ((depth_small l).trans hw) _ hv) (by price [])
    exact price_eta (a.close (central a z))

lemma Rim.final [ArcTheory] (a : Rim l b)
    {w} (d : c.Regular w) (h : Sized l c.toSpine)
    (hw : s 450 ≤ w) {u}
    (ub : (point c u).1 ∈ disc 0 b.p₀) (uc : (point c u).1 ∈ disc 0 c.p₀)
    {r} (near : Near b c r) (hr : w < r) (bound : r ≤ s 799) :
    Film.Drift (shot l b.toSpine (point c u)) (take l c u) w (r - 6*w) := by
  refine ⟨(a.broad ub).toClear.mono hw, take_clear d h hw uc, ?_, ?_, ?_,
    (a.broad ub).price.mono (by price [hw])⟩
  · intro v hv
    have e := a.sized.shift ((depth_small l).trans hw) (point c u) hv
    have eq : point c (u + v) = shift b.toSpine (point c u) v := by
      rw [point_add, shift, shift, h.depth, a.sized.depth]
    have ucv := first uc e (by price [])
    have m : (point c (u+v)).1 ∈ disc 0 c.p₀ := by rwa [eq]
    change Price _ (c.gPocket (u+v) - _)
    rw [gPocket_plate d (central d m)]
    change Price _ (plate _ (point c (u+v)) - _)
    rw [eq]
    exact near.estimate (a.regular.mono (by price [hw])) d
      (h.len.trans a.sized.len.symm) (first ub e (by price [])) ucv hr
  · simp only [shot, sub_zero]
    exact (take_price h _).mono (by price [bound, hw])
  · simp only [take, pocket, shot, h.same a.sized]

/-! ## Offsets -/

open D.E.Touch D.Geo Filter

lemma Rim.scan (a : Rim l b) {p : K} (hp : p ∈ disc 0 b.p₀)
    (t) {v} (hv : v ∈ disc (s 450) 0) :
    Hol (fun u => (shot l b.toSpine (p, t+u)).g v) (disc (s 299) 0) := by
  have f : Hol (fun u => shift b.toSpine (p, t+u) v) (disc (s 299) 0) :=
    .pair (.const (p + v 2 / b.a)) (.add (.add (.const t) .id) (.const _))
  apply (a.hol (z := (p,t)) hp).comp f
  intro u hu
  apply onward _ (a.sized.shift (depth_small _) (p,t+u) hv)
  change High _ _
  rw [Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
  zprice [hu]

abbrev Card (R : Type) := Paper R (s 210)

structure Thin (P : Card K) : Prop where
  light : P.Light (s 450)
  ratio : High 0 (P.ratio - 1)

def half [Zoom] (j : Fin 2) : K := ![0, K.pi] j

variable [Battery]

def PassAt (b : Spine K) (p t : K) (P : Card K) (w : ℝ) : Prop :=
  ((shot .main b (p,t)).record P).Safe w

structure Both (b : Spine K) (p u : K) (P : Fin 2 → Card K) : Prop where
  thin (j) : Thin (P j)
  pos (j) : PassAt b p (half j + u) (P j) (s 577)
  neg (j) : PassAt b p (half j - u) (P j) (s 577)

def Front (b : Ann K) : Prop :=
  b.offL = b.offR ∧ ∃ P, Both b.toSpine b.p₀ b.offR P

class TrimPasses [Forecast] [Ridge] [Gold] [Tuned] [MainBase] : Prop where
  front : Front MainBase.ann

variable [ArcTheory] [OrthoTheory] [Badge]

lemma Rim.probe (a : Rim .main b) {p} (hp : p ∈ disc 0 b.p₀)
    {P t} (h : Thin P) (pass : PassAt b.toSpine p t P (s 576))
    (z : ℝ → K) {k : K} (size : Price (s 399) k)
    (near : ∀ i, Price (s 520) (z i - k))
    (sep : ∀ i j, i ≠ j → Low (s 520) (z i - z j)) :
    ∀ᶠ i in cofinite, PassAt b.toSpine p (t + z i) P (s 577) := by
  refine Film.turn (fun u => shot .main b.toSpine (p,t+u))
    (fun _ _ => a.broad hp) (fun _ => a.scan hp t)
    (.const _) (.const _) h.light ?_ z size near sep
  rw [add_zero]
  exact pass

lemma Rim.offset (a : Rim .main b) {p} (hp : p ∈ disc 0 b.p₀)
    {P : Fin 2 → Card K} (h : ∀ j, Thin (P j))
    (pass : ∀ j, PassAt b.toSpine p (half j) (P j) (s 576))
    {c : ℝ} (hc : 0 < c) :
    ∃ u, Window c u ∧ Both b.toSpine p u P := by
  let m : K := (K.real c / 4) * unitOff .base
  have vm : ExactPrice (0.95*hVal) m ∧ 0 < m := by
    change ExactPrice _ (_ * mon _) ∧ 0 < _ * mon _
    zprice +sign [hc]
  let z (i : ℝ) := 3*m + mon (s 520) * K.real i
  have near (i) : Price (s 520) (z i - 3*m) := by
    dsimp only [z]
    rw [add_sub_cancel_left]
    zprice []
  have sep (i j) (e : i ≠ j) : Low (s 520) (z i - z j) := by
    dsimp only [z]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← map_sub]
    zprice [sub_ne_zero.mpr e]
  have small : Price (s 399) (3*m) := by zprice [vm]
  have pos := eventually_all.mpr fun j => a.probe hp (h j) (pass j) z small near sep
  have neg := eventually_all.mpr fun j =>
    a.probe hp (h j) (pass j) (fun i => -z i) small.neg
      (fun i => by rw [neg_sub_neg]; zprice [near i])
      (fun i j e => by rw [neg_sub_neg]; zprice [sep i j e])
  obtain ⟨i, pos, neg⟩ := (pos.and neg).exists
  refine ⟨z i, ?_, h, pos, fun j => by rw [sub_eq_add_neg]; exact neg j⟩
  have g : |z i - 3*m| ≤ m := by zprice +sign [near i, vm]
  have l : K.real c / 2 * unitOff .base = 2*m := by unfold m; ring
  have u : K.real c * unitOff .base = 4*m := by unfold m; ring
  obtain ⟨d,e⟩ := abs_le.mp g
  rw [Window, l, u]
  exact ⟨by linear_combination d, by linear_combination e⟩

end

/-! ## Finalization -/

open D.E.Touch D.Geo Ultra

def side : Fin 4 → Fin 2 := ![0,1,1,0]

def safeVal : Lane → ℝ
  | .main => s 577
  | .disk _ => 0

def pitchVal : Lane → ℝ
  | .main => s 578
  | .disk _ => s 470

def backup : Lane → ℝ
  | .main => s 590
  | .disk _ => s 565

lemma safe_lt (l : Lane) : safeVal l < annWidth l := by
  cases l <;> rw [safeVal, annWidth] <;> price []

lemma fee_room (l : Lane) : s 451 < annWidth l := by
  cases l <;> rw [annWidth] <;> price []

/-- Where we'll test at finalization. -/
structure RequestAt (l : Lane) (c : Ann K) (u : KV 4) (j : Fin 2) : Prop where
  depth : Price (annWidth l) (u 2)
  angle : l = .main →
    ∃ i v, side i = j ∧ Turn v ∧
      Price (s 578) (u 3 / c.a - (c.center i + v))

def Promise [Battery] (l : Lane) (c : Ann K) : Prop :=
  ∃ P : Fin 2 → Card K, (∀ j, Thin (P j)) ∧
    ∀ u j, RequestAt l c u j →
      u ∈ c.pocketBand ∧
      ((take l c u).record (P j)).Safe (safeVal l)

private lemma costs (l : Lane) :
    s 450 ≤ annWidth l ∧ 0 ≤ safeVal l ∧
    safeVal l + s 500 + (s 210 + 1)*annWidth l ≤ backup l - 6 * annWidth l ∧
    annWidth l < backup l ∧ backup l ≤ s 799 := by
  cases l <;> rw [safeVal, annWidth, backup] <;> price []

private lemma pitch_pos (l : Lane) : 0 < pitchVal l := by
  cases l <;> rw [pitchVal] <;> price []

private lemma strength [Forecast] [Forecast.Ready] (l : Lane) :
    backup l ≤ charge l 1.59 ∧ backup l ≤ charge l 1.6 := by
  unfold charge firstF Menu.ratio
  rw [firstMenu_v (by decide), firstMenu_v (by decide)]
  cases l <;> rw [backup, Lane.startWt] <;> price []

private lemma turn_circle : Turn (2*K.pi) := by
  rw [Turn, div_self (by zprice [])]
  exact .one

variable [Loop]

structure Finish (l : Lane) (b c : Ann K) : Prop where
  naked : Rim l b
  regular : c.Regular (annWidth l)
  sized : Sized l c.toSpine
  quiet : c.quiet = Glide.quiet .base l
  p₀ : c.p₀ = b.p₀
  offR : c.offR = b.offR
  offL : c.offL = b.offL
  near : Near b c (backup l)

namespace Finish

variable {l : Lane} {b c : Ann K} {u : KV 4} {j : Fin 2}

lemma of_echo [Forecast] [Forecast.Ready] [Ridge] [Fleet] [Cap] [FleetPadding]
    {r : Hy (Ann ℝ)} {z : Spot K}
    (h : Rim l (Fleet.naked l).ann) (e : Echoed (.base l) c r (annWidth l))
    (a : Related l c z) : Finish l (Fleet.naked l).ann c :=
  ⟨h, e.regular, sized_of_position e.position e.regular.len.pos.ne',
    e.quiet, a.p₀, a.offR, a.offL,
    fun hb hc => (a.compare.chart hc hb).mono (strength l).1,
    fun hb _ => (a.close (FleetPadding.pad l (h.regular.toCharted.into hb))).mono (strength l).2⟩

lemma pitch (h : Finish l b c) (g : RequestAt l c u j) :
    Price (pitchVal l) (c.atDepth (u 2) - b.p₀) := by
  rw [Ann.atDepth, add_sub_right_comm, ←h.p₀]
  apply Price.add
  · have d := h.regular.pdag
    rw [h.quiet] at d
    cases l <;> rw [pitchVal]
    · change _ ≤ mon (s 580) / 8 at d
      zprice +sign [d]
    · change _ ≤ mon (s 475) / 8 at d
      zprice +sign [d]
  · exact (g.depth.div h.sized.a.low).mono
      (by cases l <;> rw [pitchVal, annWidth, depthVal] <;> price [])

lemma inside (h : Finish l b c) (g : RequestAt l c u j) :
    (point c u).1 ∈ disc 0 b.p₀ := (h.pitch g).high (pitch_pos l)

variable [Battery] [Badge] [ArcTheory] [OrthoTheory]

private lemma deliver (h : Finish l b c) (g : RequestAt l c u j)
    {P} (t : Thin P) (pass : ((shot l b.toSpine (point c u)).record P).Safe (safeVal l)) :
    u ∈ c.pocketBand ∧ ((take l c u).record P).Safe (safeVal l) := by
  have cb := h.inside g
  have cc : (point c u).1 ∈ disc 0 c.p₀ := by rwa [h.p₀]
  obtain ⟨w,v,q,r,r'⟩ := costs l
  exact ⟨central h.regular cc,
    (h.naked.final h.regular h.sized w cb cc h.near r r').safe v q (t.light.mono w) pass⟩

lemma disk {i} (h : Finish (.disk i) b c) : Promise (.disk i) c := by
  have t : Thin Paper.blank :=
    ⟨Paper.light_blank, by simp [Paper.blank]⟩
  refine ⟨_, fun _ => t, fun _ _ g => h.deliver g t ?_⟩
  exact Film.sparse
    (h.naked.clear (h.inside g) (by rw [depthVal]; price []))
    Paper.light_blank h.naked.sized.freq.1 h.naked.sized.freq.2

private lemma turn (h : Finish .main b c)
    {t P} (thin : Thin P) (pass : PassAt b.toSpine b.p₀ t P (s 577))
    {v} (hv : Turn v) :
    PassAt b.toSpine b.p₀ (t+v) P (s 577) :=
  (h.naked.turn (z := (b.p₀,t)) (by dsimp; zprice []) hv (s 580)).safe
    (by price []) (by price []) thin.light pass

lemma main (h : Finish .main b c) (f : Front b) : Promise .main c := by
  obtain ⟨off, P, both⟩ := f
  refine ⟨P, both.thin, fun u j g => h.deliver g (both.thin j) ?_⟩
  obtain ⟨i,v,rfl,hv,near⟩ := g.angle rfl
  have at_center (i) : PassAt b.toSpine b.p₀ (c.center i) (P (side i)) (s 577) := by
    rw [Ann.center, h.offR, h.offL, off]
    fin_cases i
    · have e := both.pos 0
      rw [show half 0 = 0 from rfl, zero_add] at e
      exact e
    · exact both.neg 1
    · exact both.pos 1
    · have e := h.turn (both.thin _) (both.neg 0) turn_circle
      rw [show half 0 = 0 from rfl, sub_add_eq_add_sub, zero_add] at e
      exact e
  have slide := h.naked.slide (z := (b.p₀,c.center i + v))
    (y := point c u) (r := s 578) (by dsimp; zprice [])
    ⟨h.pitch g, near⟩ (by price [])
  rw [safeVal]
  exact slide.safe (by price []) (by price []) (both.thin _).light
    (h.turn (both.thin _) (at_center i) hv)

end Finish

/-- Naked rim regularity from the glider kits. -/
class Stock [Forecast] [Ridge] [Fleet] : Prop where
  rim (l) : Rim l (Fleet.naked l).ann

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

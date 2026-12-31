module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz.Context.Exterior
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemDComm

/-! # Exterior calculus for AP -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz.Context

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

/-! ## Exterior first jets

The extra odd variable ε records a single exterior derivative:
a function is encoded as `f + ε df`. Thus the encoding respects
products. All algebra takes place over our quotient; `.d` projects
to the ε-coefficient. -/

open scoped Normalize

open Adj Filter Topology
variable (o : Context)

/-- A 1-form in the quotient. -/
def vec (u : Pt → Row) : o.G :=
  o.val (fun p => u p 0) * o.ξ 0 +
  o.val (fun p => u p 1) * o.ξ 1 +
  o.val (fun p => u p 2) * o.ξ 2 +
  o.val (fun p => u p 3) * o.ξ 3

instance (u) : Parity (o.vec u) true := by unfold vec; infer_instance

section
variable {u v : Pt → Row} {f : Pt → ℂ}
variable (hu : o.Reg 0 u) (hv : o.Reg 0 v)
include hu hv in
theorem vec_add : o.vec (fun p i => u p i + v p i) = o.vec u + o.vec v := by
  simp (disch := sy_reg) only [vec, val_add]
  super_ring

include hu in
theorem vec_neg : o.vec (fun p i => -u p i) = -o.vec u := by
  simp (disch := sy_reg) only [vec, val_neg]
  super_ring

include hu in
theorem vec_mul (hf : o.Reg 0 f) :
    o.vec (fun p i => f p * u p i) = o.val f * o.vec u := by
  simp (disch := sy_reg) only [vec, val_mul]
  super_ring

include hu in
theorem vec_mul' (hf : o.Reg 0 f) :
    o.vec (fun p i => u p i * f p) = o.vec u * o.val f := by
  simp_rw [mul_comm (u _ _)]
  rw [o.vec_mul hu hf]
  super_ring

include hu hv in
theorem vec_congr (h : ∀ p, o.P p → u p = v p) : o.vec u = o.vec v := by
  have eqn i : o.val (fun p => u p i) = o.val (fun p => v p i) :=
    o.val_congr (by sy_reg) (by sy_reg) (fun p hp => congrFun (h p hp) i)
  simp only [vec, eqn]

include hu in
theorem vec_conj : o.vec (fun p => rc (u p)) = o.real.bar (o.vec u) := by
  simp (disch := sy_reg) only [vec, rc, val_conj, map_add, map_mul, bar_ξ,
    flip, quad_0, quad_1, quad_2, quad_3]
  rw [add_right_comm (_ * _) (_ * _)]
end

abbrev J := Adj o.G

def θ (i : Fin 4) : o.J := inc _ (o.ξ i)

def jc : ℂ →+* o.J := (inc _).comp o.const

def jet (f : Pt → ℂ) : o.J := ⟨o.val f, o.vec (D o.e f)⟩

instance (i) : Parity (o.θ i) true := by unfold θ; infer_instance
instance (z) : Parity (o.jc z) false :=
  show Parity (inc _ (o.const z)) false from inferInstance
instance (f) : Parity (o.jet f) false := Adj.parity
  (show Parity (o.val f) false from inferInstance)
  (show Parity (o.vec (D o.e f)) true from inferInstance)

theorem v_θ (i) : (o.θ i).v = o.ξ i := rfl
theorem d_θ (i) : (o.θ i).d = 0 := rfl
theorem v_jc (z) : (o.jc z).v = o.const z := rfl
theorem d_jc (z) : (o.jc z).d = 0 := rfl
theorem v_jet (f) : (o.jet f).v = o.val f := rfl
theorem d_jet (f) : (o.jet f).d = o.vec (D o.e f) := rfl

theorem bar_θ (i) : o.real.adj.bar (o.θ i) = o.θ (flip i) := by
  rw [θ, θ, RealForm.adj_inc, bar_ξ]

theorem jet_const (z) : o.jet (fun _ => z) = o.jc z := by
  apply Adj.ext
  · exact o.val_const z
  · simp [d_jet, d_jc, vec, D_const, val_const]

section

variable {f g : Pt → ℂ}

theorem jet_congr (hf : o.Reg 1 f) (hg : o.Reg 1 g)
    (h : ∀ p, o.P p → f =ᶠ[𝓝 p] g) : o.jet f = o.jet g := by
  apply Adj.ext
  · exact o.val_congr hf.low hg.low (fun p hp => (h p hp).eq_of_nhds)
  · rw [d_jet, d_jet]
    exact o.vec_congr (by sy_reg) (by sy_reg) (fun p hp => D_congr (h p hp))

theorem Reg.diff {o : Context} {f : Pt → ℂ} (hf : o.Reg 1 f) {p} (hp : o.P p) :
    DifferentiableAt ℝ f p := (hf hp).differentiableAt (by decide)

theorem jet_add (hf : o.Reg 1 f) (hg : o.Reg 1 g) :
    o.jet (fun p => f p + g p) = o.jet f + o.jet g := by
  apply Adj.ext
  · exact o.val_add hf.low hg.low
  · rw [d_add, d_jet, d_jet, d_jet, ← vec_add _ (by sy_reg) (by sy_reg)]
    exact o.vec_congr (by sy_reg) (by sy_reg)
      (fun _ hp => funext (D_add (hf.diff hp) (hg.diff hp)))

theorem jet_neg (hf : o.Reg 1 f) : o.jet (fun p => -f p) = -o.jet f := by
  apply Adj.ext
  · exact o.val_neg hf.low
  · rw [d_neg, d_jet, d_jet, ← vec_neg _ (by sy_reg)]
    exact congrArg _ (funext (fun _ => funext D_neg))

theorem jet_sub (hf : o.Reg 1 f) (hg : o.Reg 1 g) :
    o.jet (fun p => f p - g p) = o.jet f - o.jet g := by
  simp only [sub_eq_add_neg]
  rw [jet_add _ hf (by sy_reg), jet_neg _ hg]

theorem jet_mul (hf : o.Reg 1 f) (hg : o.Reg 1 g) :
    o.jet (fun p => f p * g p) = o.jet f * o.jet g := by
  apply Adj.ext
  · exact o.val_mul hf.low hg.low
  · rw [d_mul, d_jet, d_jet, d_jet, v_jet, v_jet, Parity.even,
      ← vec_mul' _ (by sy_reg) hg.low, ← vec_mul _ (by sy_reg) hf.low,
      ← vec_add _ (by sy_reg) (by sy_reg)]
    exact o.vec_congr (by sy_reg) (by sy_reg)
      (fun _ hp => funext (D_mul (hf.diff hp) (hg.diff hp)))

theorem jet_conj (hf : o.Reg 1 f) :
    o.jet (fun p => conj (f p)) = o.real.adj.bar (o.jet f) := by
  apply Adj.ext
  · exact o.val_conj hf.low
  · rw [RealForm.d_adj, d_jet, d_jet, ← vec_conj _ (by sy_reg)]
    exact o.vec_congr (by sy_reg) (by sy_reg)
      (fun _ hp => funext (D_conj (hf.diff hp)))

end

/-! ## Exterior forms up to degree two -/

/-- A 1-form, including exterior derivative. -/
def row (u : Pt → Row) : o.J :=
  o.jet (fun p => u p 0) * o.θ 0 +
  o.jet (fun p => u p 1) * o.θ 1 +
  o.jet (fun p => u p 2) * o.θ 2 +
  o.jet (fun p => u p 3) * o.θ 3

abbrev Mat := Fin 4 → Fin 4 → ℂ

/-- A 2-form (reading its upper triangle), including derivative. -/
def two (u : Pt → Mat) : o.J :=
  o.jet (fun p => u p 0 1) * o.θ 0 * o.θ 1 +
  o.jet (fun p => u p 0 2) * o.θ 0 * o.θ 2 +
  o.jet (fun p => u p 0 3) * o.θ 0 * o.θ 3 +
  o.jet (fun p => u p 1 2) * o.θ 1 * o.θ 2 +
  o.jet (fun p => u p 1 3) * o.θ 1 * o.θ 3 +
  o.jet (fun p => u p 2 3) * o.θ 2 * o.θ 3

instance (u) : Parity (o.row u) true := by unfold row; infer_instance
instance (u) : Parity (o.two u) false := by unfold two; infer_instance

theorem v_row (u) : (o.row u).v = o.vec u := rfl

section
variable {u v : Pt → Row} {f : Pt → ℂ}

theorem row_add (hu : o.Reg 1 u) (hv : o.Reg 1 v) :
    o.row (fun p i => u p i + v p i) = o.row u + o.row v := by
  simp (disch := sy_reg) only [row, jet_add]
  super_ring

theorem row_neg (hu : o.Reg 1 u) :
    o.row (fun p i => -u p i) = -o.row u := by
  simp (disch := sy_reg) only [row, jet_neg]
  super_ring

theorem row_sub (hu : o.Reg 1 u) (hv : o.Reg 1 v) :
    o.row (fun p i => u p i - v p i) = o.row u - o.row v := by
  simp only [sub_eq_add_neg]
  rw [row_add _ hu (by sy_reg), row_neg _ hv]

theorem row_mul (hf : o.Reg 1 f) (hu : o.Reg 1 u) :
    o.row (fun p i => f p * u p i) = o.jet f * o.row u := by
  simp (disch := sy_reg) only [row, jet_mul]
  super_ring
end

section
variable {u v : Pt → Mat} {f : Pt → ℂ}

theorem two_add (hu : o.Reg 1 u) (hv : o.Reg 1 v) :
    o.two (fun p i j => u p i j + v p i j) = o.two u + o.two v := by
  simp (disch := sy_reg) only [two, jet_add]
  super_ring

theorem two_neg (hu : o.Reg 1 u) :
    o.two (fun p i j => -u p i j) = -o.two u := by
  simp (disch := sy_reg) only [two, jet_neg]
  super_ring

theorem two_sub (hu : o.Reg 1 u) (hv : o.Reg 1 v) :
    o.two (fun p i j => u p i j - v p i j) = o.two u - o.two v := by
  simp only [sub_eq_add_neg]
  rw [two_add _ hu (by sy_reg), two_neg _ hv]

theorem two_mul (hf : o.Reg 1 f) (hu : o.Reg 1 u) :
    o.two (fun p i j => f p * u p i j) = o.jet f * o.two u := by
  simp (disch := sy_reg) only [two, jet_mul]
  super_ring
end

section
variable {u v : Pt → Row}

theorem row_mul' (hu : o.Reg 1 u) {f : Pt → ℂ} (hf : o.Reg 1 f) :
    o.row (fun p i => u p i * f p) = o.row u * o.jet f := by
  simp_rw [mul_comm (u _ _)]
  rw [row_mul _ hf hu]
  super_ring

theorem row_conj (hu : o.Reg 1 u) :
    o.row (fun p => rc (u p)) = o.real.adj.bar (o.row u) := by
  simp (disch := sy_reg) only [row, rc, jet_conj, map_add, map_mul, bar_θ,
    flip, quad_0, quad_1, quad_2, quad_3]
  super_ring

theorem row_congr (hu : o.Reg 1 u) (hv : o.Reg 1 v)
    (h : ∀ p, o.P p → u =ᶠ[𝓝 p] v) : o.row u = o.row v := by
  have eqn i : o.jet (fun p => u p i) = o.jet (fun p => v p i) :=
    o.jet_congr (by sy_reg) (by sy_reg)
      (fun p hp => (h p hp).mono (fun _ e => congrFun e i))
  simp only [row, eqn]

theorem row_basis (i) : o.row (fun _ => basis i) = o.θ i := by
  cases i using quadCases <;> simp [row, jet_const, basis]

theorem two_wed (hu : o.Reg 1 u) (hv : o.Reg 1 v) :
    o.two (fun p => wed (u p) (v p)) = o.row u * o.row v := by
  simp (disch := sy_reg) only [two, row, wed, jet_sub, jet_mul]
  super_ring

theorem two_conj {m : Pt → Mat} (hm : o.Reg 1 m)
    (hs : ∀ p i j, m p i j = -m p j i) :
    o.two (fun p i j => conj (m p (flip i) (flip j))) = o.real.adj.bar (o.two m) := by
  simp (disch := sy_reg) only [two, jet_conj, map_add, map_mul, bar_θ,
    flip, quad_0, quad_1, quad_2, quad_3]
  rw [show (fun p => m p 2 1) = _ from funext (fun p => hs p 2 1), jet_neg _ (by sy_reg),
    map_neg]
  super_ring

theorem v_two_small {m : Pt → Mat}
    (h : ∀ i j, o.Small (fun p => m p i j)) : (o.two m).v = 0 := by
  simp [two, v_jet, o.val_small (h _ _)]

theorem d_row (hu : o.Reg 1 u) : (o.row u).d = (o.two (curl o.e u)).v := by
  simp only [row, d_add, d_mul, d_θ, v_θ, d_jet, mul_zero, add_zero]
  simp (disch := sy_reg) only [vec, two, v_add, v_mul, v_jet, curl, v_θ, val_sub]
  super_ring

/-- Convenient to compute the second exterior derivative column by column. -/
theorem two_curl (hu : o.Reg 2 u) :
    o.two (curl o.e u) =
      o.row (D o.e (fun p => u p 0)) * o.θ 0 +
      o.row (D o.e (fun p => u p 1)) * o.θ 1 +
      o.row (D o.e (fun p => u p 2)) * o.θ 2 +
      o.row (D o.e (fun p => u p 3)) * o.θ 3 := by
  simp (disch := sy_reg) only [two, curl, jet_sub, row]
  super_ring

theorem v_two_congr {m n : Pt → Mat}
    (hm : o.Reg 0 m) (hn : o.Reg 0 n) (h : ∀ p, o.P p → m p = n p) :
    (o.two m).v = (o.two n).v := by
  have eqn i j : o.val (fun p => m p i j) = o.val (fun p => n p i j) :=
    o.val_congr (by sy_reg) (by sy_reg) (fun p hp => congrFun (congrFun (h p hp) i) j)
  simp only [two, v_add, v_mul, v_jet, eqn]

end

/-! ## Extract the coefficients of exterior derivatives -/

section

/-- Coefficient of the exterior derivative of a 2-form. -/
def cyc (m : Pt → Mat) (i j k : Fin 4) (p : Pt) :=
  D o.e (fun q => m q j k) p i +
  D o.e (fun q => m q k i) p j +
  D o.e (fun q => m q i j) p k

variable {m : Pt → Mat} (hm : o.Reg 1 m)
  (hs : ∀ p i j, m p i j = -m p j i)

theorem cyc_rot (i j k) : o.cyc m i j k = o.cyc m j k i := by
  funext p
  unfold cyc
  rw [add_assoc, add_comm]

include hs

private theorem cyc_swap (i j k p) : o.cyc m i j k p = -o.cyc m j i k p := by
  have eqn a b c : D o.e (fun q => m q a b) p c =
      -D o.e (fun q => m q b a) p c := by
    rw [← D_neg]
    exact congrArg (fun f => D o.e f p c) (funext (fun q => hs q a b))
  unfold cyc
  rw [eqn j k i, eqn k i j, eqn i j k, ← neg_add, ← neg_add, add_comm _ (D _ _ _ j)]

private theorem cyc_diag (i k) : o.Small (o.cyc m i i k) := by
  refine small_of_zero (fun p _ => ?_)
  exact neg_eq_self.mp (o.cyc_swap hs _ _ _ _).symm

include hm

theorem d_two :
    (o.two m).d =
      o.val (o.cyc m 0 1 2) * o.ξ 0 * o.ξ 1 * o.ξ 2 +
      o.val (o.cyc m 0 1 3) * o.ξ 0 * o.ξ 1 * o.ξ 3 +
      o.val (o.cyc m 0 2 3) * o.ξ 0 * o.ξ 2 * o.ξ 3 +
      o.val (o.cyc m 1 2 3) * o.ξ 1 * o.ξ 2 * o.ξ 3 := by
  have eqn i j k : o.val (o.cyc m i j k) =
      o.val (fun p => D o.e (fun q => m q j k) p i) +
      -o.val (fun p => D o.e (fun q => m q i k) p j) +
      o.val (fun p => D o.e (fun q => m q i j) p k) := by
    unfold cyc
    simp (disch := sy_reg) only [val_add]
    rw [show (fun q => m q k i) = _ from funext (fun q => hs q k i)]
    simp (disch := sy_reg) only [D_neg, val_neg]
  simp only [two, d_add, d_mul, d_θ, v_θ, mul_zero, add_zero, d_jet, vec, eqn]
  super_ring

private theorem sorted_small (h : (o.two m).d = 0)
    (i j k) (h1 : i < j) (h2 : j < k) : o.Small (o.cyc m i j k) := by
  refine o.small_of_vol (by unfold cyc; sy_reg) ?_
  have suff (x : o.G)
      (e : o.vol * o.val (o.cyc m i j k) = (o.two m).d * x) :
      o.vol * o.val (o.cyc m i j k) = 0 := by rw [e, h, zero_mul]
  have cases : ∀ i j k : Fin 4, i < j → j < k →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
      (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by decide
  rcases cases _ _ _ h1 h2 with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · apply suff (o.ξ 3); rw [d_two _ hm hs, vol]; super_ring
  · apply suff (-o.ξ 2); rw [d_two _ hm hs, vol]; super_ring
  · apply suff (o.ξ 1); rw [d_two _ hm hs, vol]; super_ring
  · apply suff (-o.ξ 0); rw [d_two _ hm hs, vol]; super_ring

theorem cyc_small (h : (o.two m).d = 0) (i j k) : o.Small (o.cyc m i j k) := by
  have sorted a b c (h1 : a ≤ b) (h2 : b ≤ c) : o.Small (o.cyc m a b c) := by
    rcases h1.eq_or_lt with rfl | h1
    · exact o.cyc_diag hs ..
    rcases h2.eq_or_lt with rfl | h2
    · rw [cyc_rot]; exact o.cyc_diag hs ..
    exact o.sorted_small hm hs h _ _ _ h1 h2
  have last a b c (h1 : a ≤ c) (h2 : b ≤ c) : o.Small (o.cyc m a b c) := by
    rcases le_total a b with h3 | h3
    · exact sorted _ _ _ h3 h2
    obtain ⟨C, hC⟩ := sorted _ _ _ h3 h1
    refine ⟨C, fun p hp => ?_⟩
    rw [o.cyc_swap hs a b, norm_neg]
    exact hC p hp
  rcases le_total i j with h1 | h1
  · rcases le_total j k with h2 | h2
    · exact sorted _ _ _ h1 h2
    · rw [← cyc_rot]; exact last _ _ _ h2 h1
  · rcases le_total i k with h2 | h2
    · exact last _ _ _ h2 (h1.trans h2)
    · rw [cyc_rot]; exact last _ _ _ h1 h2

end

/-! ## Exterior differentiation twice -/

/-- Half the spin-1 background curvature. -/
def H : o.J := o.jc ((o.e : ℂ) ^ 2 / 2) * (o.θ 1 * o.θ 2)

instance : Parity o.H false := by unfold H; infer_instance

theorem d_H : o.H.d = 0 := by simp [H, d_θ, d_jc]

theorem bar_H : o.real.adj.bar o.H = -o.H := by
  have hb z : o.real.adj.bar (o.jc z) = o.jc (conj z) := by
    simp [jc, bar_const]
  simp only [H, map_mul, hb, bar_θ, flip, quad_1, quad_2, map_div₀, map_pow,
    Complex.conj_ofReal, map_ofNat]
  super_ring

def SpinScalar (k : ℤ) (f : Pt → ℂ) : Prop :=
  ∀ ⦃p⦄, o.P p → ∀ z, z ≠ 0 → f (p.turn z) = rot z ^ k * f p

def SpinRow (k : ℤ) (u : Pt → Row) : Prop :=
  ∀ ⦃p⦄, o.P p → ∀ z, z ≠ 0 → u (p.turn z) = turn k z (u p)

/-- d² gives the spin curvature, here for a scalar. -/
theorem d_row_D (k : ℤ) {f : Pt → ℂ} (hf : o.Reg 2 f) (he : o.SpinScalar k f) :
    (o.row (D o.e f)).d = 2 * k * o.H.v * (o.jet f).v := by
  let c : ℂ := (o.e : ℂ) ^ 2 / 2
  have hc : (o.e : ℂ) ^ 2 = 2 * c := by unfold c; ring
  rw [o.d_row (by sy_reg)]
  have eqn : (o.two (curl o.e (D o.e f))).v =
      (o.two (fun p i j => (2 * c * k) * f p * wed (basis 1) (basis 2) i j)).v := by
    refine o.v_two_congr (by sy_reg) (by sy_reg) ?_
    intro p hp
    funext i j
    rw [D_comm k (hf hp) (he hp), hc]
  rw [eqn, two_mul _ (by sy_reg) (by sy_reg),
    two_wed _ (by sy_reg) (by sy_reg), row_basis, row_basis,
    jet_mul _ (by sy_reg) (by sy_reg), jet_const]
  simp only [map_mul, map_ofNat, map_intCast, H, v_mul, v_intCast, v_ofNat]
  dsimp only [c]
  super_ring

theorem d_two_curl (k : ℤ) {u : Pt → Row} (hu : o.Reg 2 u) (he : o.SpinRow k u) :
    (o.two (curl o.e u)).d = 2 * k * o.H.v * (o.row u).v := by
  have h i := o.d_row_D (k + wt i) (f := fun p => u p i) (by sy_reg)
    (fun _ hp z hz => congrFun (he hp z hz) i)
  rw [o.two_curl hu]
  simp only [d_add, d_mul, d_θ, mul_zero, add_zero, h]
  -- The direction-dependent extra weights drop out after wedging.
  simp only [H, row, v_mul, v_add, wt, quad_0, quad_1, quad_2, quad_3, Int.cast_add,
    Int.cast_neg, Int.cast_one, Int.cast_zero]
  super_ring

/-! ## The AP fields as exterior forms -/

-- Postfix bars on jets, respectively on values.

scoped postfix:max "ᴶ" => RealForm.bar (RealForm.adj (Context.real _))
scoped postfix:max "ᴳ" => RealForm.bar (Context.real _)

def a := o.row (fun p => (o.s p).a)
def b := o.row (fun p => (o.s p).b)
def c := o.row (fun p => (o.s p).c)
def y := o.row (fun p => AP.y (o.l p))
def t := o.row (fun p => (o.s p).t)
def q := o.row (fun p => (o.s p).q)
def ψ (j : ℕ) := o.jet (fun p => (o.s p).ψ j)
def w := o.jet (fun p => (p.w : ℂ))
def z := o.row (fun p => (o.s p).z p.w)
def k := o.row (fun p => (o.s p).k p.w)
def x := o.row (fun p => (o.s p).x p.w)
def r := o.w * o.c

def E₀ := o.y * o.z
def E₁ := o.y * o.x - o.z * o.zᴶ
def E₂ := o.zᴶ * o.x

def χ (j : ℕ) :=
  o.ψ j * o.E₀ + o.ψ (j + 1) * o.E₁ + o.ψ (j + 2) * o.E₂

def N (j : ℕ) := o.row (fun p => nab o.e o.s p j)
def T (j : ℕ) :=
  o.N j * o.E₀ + o.N (j + 1) * o.E₁ + o.N (j + 2) * o.E₂

def A (j : ℕ) := o.jet (fun p => AP.A o.e o.s p j)
def B (j : ℕ) := o.jet (fun p => AP.B o.e o.l o.s p j)
def F (n : Fin 6) := o.two (fun p i j => AP.F o.e o.l o.s p i j n)

instance : Parity o.a true := by unfold a; infer_instance
instance : Parity o.b true := by unfold b; infer_instance
instance : Parity o.c true := by unfold c; infer_instance
instance : Parity o.y true := by unfold y; infer_instance
instance : Parity o.t true := by unfold t; infer_instance
instance : Parity o.q true := by unfold q; infer_instance
instance (j) : Parity (o.ψ j) false := by unfold ψ; infer_instance
instance : Parity o.w false := by unfold w; infer_instance
instance : Parity o.z true := by unfold z; infer_instance
instance : Parity o.k true := by unfold k; infer_instance
instance : Parity o.x true := by unfold x; infer_instance
instance : Parity o.r true := by unfold r; infer_instance
instance : Parity o.E₀ false := by unfold E₀; infer_instance
instance : Parity o.E₁ false := by unfold E₁; infer_instance
instance : Parity o.E₂ false := by unfold E₂; infer_instance
instance (j) : Parity (o.χ j) false := by unfold χ; infer_instance
instance (j) : Parity (o.N j) true := by unfold N; infer_instance
instance (j) : Parity (o.T j) true := by unfold T; infer_instance
instance (j) : Parity (o.A j) false := by unfold A; infer_instance
instance (j) : Parity (o.B j) false := by unfold B; infer_instance
instance (j) : Parity (o.F j) false := by unfold F; infer_instance

theorem z_eq : o.z = -o.b + o.w * o.t := by
  unfold z b t w State.z
  simp (disch := sy_reg) only [row_add, row_neg, row_mul]

theorem k_eq : o.k = o.a + o.aᴶ + o.w * o.q := by
  unfold k a q w State.k
  simp (disch := sy_reg) only [row_add, row_conj, row_mul]

theorem x_eq : o.x = o.θ 3 + o.w * o.k := by
  unfold x k w State.x
  simp (disch := sy_reg) only [X_basis, row_add, row_basis, row_mul]

theorem bar_y : o.yᴶ = o.y := by
  unfold y
  rw [← row_conj _ (by sy_reg)]
  simp

theorem bar_q : o.qᴶ = o.q := by
  unfold q
  rw [← row_conj _ (by sy_reg)]
  simp

theorem bar_w : o.wᴶ = o.w := by
  unfold w
  rw [← jet_conj _ (by sy_reg)]
  simp

theorem bar_x : o.xᴶ = o.x := by
  unfold x
  rw [← row_conj _ (by sy_reg)]
  simp

theorem bar_k : o.kᴶ = o.k := by
  unfold k
  rw [← row_conj _ (by sy_reg)]
  simp

theorem d_w : o.w.d = (o.θ 3).v := by
  rw [w, d_jet, ← row_basis, v_row]
  rw [← X_basis, show D o.e (fun p => (p.w : ℂ)) = _ from funext (D_w o.e)]

theorem bar_θ_three : (o.θ 3)ᴶ = o.θ 3 := o.bar_θ 3

/-- Simplify projections and conjugations. In normal form a conjugation
of an undifferentiated field is inside the value projection. -/
scoped macro "project_forms" " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    simp (failIfUnchanged := false) only [
      v_zero, v_one, v_add, v_neg, v_sub, v_mul, v_natCast, v_ofNat,
      d_zero, d_one, d_add, d_neg, d_sub, d_mul, d_natCast, d_ofNat,
      map_zero, map_one, map_add, map_neg, map_sub, map_mul, map_natCast, map_ofNat,
      RealForm.bar_bar, RealForm.bar_σ, ← RealForm.v_adj, RealForm.d_adj,
      bar_w, bar_y, bar_x, bar_k, bar_q, bar_H, bar_θ_three,
      d_H, d_w, d_θ, mul_zero, zero_mul, add_zero, zero_add,
      $hs,*])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz.Context

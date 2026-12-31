module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Dilation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Sound

/-!
# Ordinary readings beneath a boosted secular window

For D10 the TT tests and complementary equations of a G wave have
to be interpreted in coordinates without its boost. Here are exact
relations to do so.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Axis SW SW.Rosen Lyre.Dilation
open scoped Matrix

variable [Zoom]

/-- Data at a point. `J`: coordinates to cart.
`unit`: unit of length for normalizing the metric in the coordinates. -/
structure Unboost where
  J : KM
  unit : KC
  α : KC
  Γ : Mat2 KC
  upper : Mat2 KC
  P : Mat2 KC
  vel : Vec2 KC

namespace Unboost

variable (b : Unboost)

/-- Model metric (ordinary Rosen form) and its inverse. -/
def m : KM := metric b.Γ
def u : KM := metric b.upper

def c := co b.Γ b.P 0

def h := pols b.c

def tilt := pols (co b.Γ b.P (b.α • b.vel))

/-- Complementary subspace on metrics. -/
def Off (y : KM) : Prop :=
  Slice e y ∧ readTT b.u b.h y = 0

/-- Metric in unboosted frame. -/
def Y (y : KM) : KM := b.unit⁻¹ ^ 2 • (b.Jᵀ * y * b.J)

/-- Density in unboosted frame. -/
def F (f : KM) : KM := b.J.det • (b.J⁻¹ * f * b.J⁻¹ᵀ)

/-- We have the polarizations at momentum `e`. -/
structure Pol (g r : KM) : Prop where
  setup : Setup g r e e
  null : sq r e = 0
  coframe : Coframe g r e e b.c

theorem Pol.frame [SW.Theory] {b : Unboost} {g r} (p : b.Pol g r) :
    Frame r e e b.h :=
  SW.Theory.frame_pols p.setup p.null p.coframe

/-- Relate a window at `z` and the unboosted coordinates.
Here `g` is nominal physical metric in cart coordinates. -/
structure Mark (w : Window) (z : K4) (g : KM) : Prop where
  good : w.Good
  sec : w.secular = true
  here : z ∈ w.S
  J : b.J.det ≠ 0
  unit : b.unit ≠ 0
  alpha : b.α ≠ 0
  jac : w.jac z = b.J * diag b.α
  scale : w.scale = (b.α * b.unit)⁻¹ ^ 2
  gauge : w.v z = SW.Rosen.gauge (-(w.b z))
  m : w.m z = b.m
  u : w.u z = b.u
  h : w.h z = pols (co b.Γ b.P b.vel)
  fine : w.fine z ≠ 0
  model : b.Pol b.m b.u
  physical : b.Pol (b.Y g) (b.Y g)⁻¹
  ray : (b.Y g)⁻¹ *ᵥ e = b.u *ᵥ e

theorem diag_det : (diag b.α).det = b.α ^ 4 := by
  rw [diag, Matrix.det_diagonal, Fin.prod_univ_four]
  change b.α ^ 2 * b.α * b.α * 1 = _
  ring

namespace Mark

variable {b : Unboost} {w : Window} {z : K4} {g : KM}

theorem metric (p : b.Mark w z g) (y : MF) :
    w.Y y z = ((w.e z)⁻¹ * b.α⁻¹ ^ 2) • push b.α (b.Y (y (w.chart z))) := by
  rw [Window.Y, Window.metric, p.jac, p.scale, Matrix.transpose_mul, diag_symm,
    mul_inv, mul_pow, Y, push, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
  simp only [mul_assoc]

theorem density (p : b.Mark w z g) (f : MF) :
    w.F f z = ((w.e z)⁻¹ * b.α ^ 4) • push b.α⁻¹ (b.F (f (w.chart z))) := by
  rw [Window.F, p.jac, Matrix.mul_inv_rev, inv_diag p.alpha, Matrix.det_mul, diag_det,
    Matrix.transpose_mul, diag_symm, F, push, mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_comm b.J.det]
  simp only [mul_assoc]

theorem test (p : b.Mark w z g) (f : MF) (j) :
    EE.pair (w.h z j) (w.F f z) =
      (w.e z)⁻¹ * b.α ^ 2 * EE.pair (b.tilt j) (b.F (f (w.chart z))) := by
  rw [p.density, p.h, pair_smul, ← pair_push, push_pols _ _ _ p.alpha, smul_pair, ← mul_assoc,
    mul_assoc (w.e z)⁻¹, inv_pow,
    show b.α ^ 4 = _ from pow_add b.α 2 2, mul_inv_cancel_right₀ (pow_ne_zero 2 p.alpha)]
  rfl

theorem slice_push (p : b.Mark w z g) (y : KM) :
    Slice (w.v z) (push b.α y) ↔ Slice e y := by
  rw [p.gauge, slice_gauge_iff (neg_ne_zero.mpr (p.good.b_ne p.sec _ p.here)),
    slice_push_iff p.alpha]

theorem read (p : b.Mark w z g) {y} (hy : Slice e y) :
    readTT (w.u z) (w.h z) (push b.α y) = b.α ^ 2 • readTT b.u b.h y := by
  have hu : b.u.IsSymm := by
    rw [← Matrix.inv_eq_right_inv p.model.setup.inv]
    exact p.model.setup.g_symm.inv
  rw [p.u, p.h]
  exact read_push _ _ _ _ hu hy _

theorem slice (p : b.Mark w z g) {y} (hy : Slice (w.v z) (w.Y y z)) :
    Slice e (b.Y (y (w.chart z))) := by
  have ne : (w.e z)⁻¹ * b.α⁻¹ ^ 2 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (p.good.e _ p.here)) (pow_ne_zero _ (inv_ne_zero p.alpha))
  rw [p.metric] at hy
  apply (p.slice_push _).mp
  rw [← inv_smul_smul₀ ne (push _ _)]
  exact hy.smul _

theorem label (p : b.Mark w z g) {y} (hy : Slice (w.v z) (w.Y y z)) :
    w.label y z = ((w.amp z)⁻¹ * (w.e z)⁻¹) • readTT b.u b.h (b.Y (y (w.chart z))) := by
  rw [Window.label, p.metric, (lin_readTT ..).map_smul, p.read (p.slice hy), inv_pow,
    mul_smul, inv_smul_smul₀ (pow_ne_zero _ p.alpha), smul_smul]

theorem off (p : b.Mark w z g) {y} (hy : Slice (w.v z) (w.Y y z)) (hl : w.label y z = 0) :
    b.Off (b.Y (y (w.chart z))) := by
  rw [p.label hy] at hl
  exact ⟨p.slice hy, (smul_eq_zero.mp hl).resolve_left (mul_ne_zero
    (inv_ne_zero (p.good.amp_ne p.sec _ p.here))
    (inv_ne_zero (p.good.e _ p.here)))⟩

theorem tested_off [SW.Theory] (p : b.Mark w z g) {f} (hp : w.principal f z = 0)
    {t} (ht : b.Off t) : EE.pair t (b.F (f (w.chart z))) = 0 := by
  rw [Window.principal, ite_eq_left p.sec] at hp
  have hf := (smul_eq_zero.mp hp).resolve_left (mul_ne_zero p.fine (inv_ne_zero
    (mul_ne_zero (pow_ne_zero _ p.good.n) (p.good.vol _ p.here))))
  have h := pair_zero (p.good.setup _ p.here) (p.good.null p.sec _ p.here)
    (p.good.frame p.sec _ p.here) hf ((p.slice_push _).mpr ht.1)
    (by rw [p.read ht.1, ht.2, smul_zero])
  rw [p.density, pair_smul, pair_push, push_push, mul_inv_cancel₀ p.alpha, push_one] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (inv_ne_zero (p.good.e _ p.here)) (pow_ne_zero _ p.alpha))

end Mark

/-! ## Solving the four complementary symbol equations in ordinary coordinates

With drift in the metric, the standard complementary inverse can have
different image. Project it to our complement and use the adjoint projection
on the input side.
-/

open EE

def project (y : KM) := y - writeTT b.h (readTT b.u b.h y)

def adjoint (f : KM) :=
  f - ∑ j, (half * pair (b.h j) f) • raise b.u (b.h j)

def inverse (g f : KM) := b.project (complement g e e (b.adjoint f))

theorem pair_adjoint (y f) : pair y (b.adjoint f) = pair (b.project y) f := by
  rw [adjoint, project, writeTT, (lin_pair y).map_sub,
    pair_symm (_ - _) f, (lin_pair f).map_sub, pair_symm f y,
    Fin.sum_univ_two, Fin.sum_univ_two, (lin_pair _).map_add, (lin_pair _).map_add]
  simp only [readTT, pair_smul, pair_symm]
  ring

private theorem pair_ext {y z : KM} (h : ∀ t, pair t y = pair t z) : y = z := by
  ext i j : 1
  simpa only [pair, Matrix.single, Matrix.of_apply, and_comm (a := i = _),
    ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h (Matrix.single i j 1)

variable [SW.Theory] {b : Unboost}

theorem projected_off (q : b.Pol b.m b.u) {y} (hy : Slice e y) :
    b.Off (b.project y) :=
  ⟨hy.sub (q.frame.tt_writeTT _).slice,
    by rw [project, (lin_readTT b.u b.h).map_sub, q.frame.read_write, sub_self]⟩

theorem project_sub_write (q : b.Pol b.m b.u) {y} (hy : b.Off y) (t) :
    b.project (y - writeTT b.h t) = y := by
  rw [project, (lin_readTT b.u b.h).map_sub, hy.2, q.frame.read_write,
    zero_sub, (lin_writeTT b.h).map_neg, sub_neg_eq_add, sub_add_cancel]

/-- Exact inversion on `Off`. Used with the physical symbol. -/
theorem solve (q : b.Pol b.m b.u) {g r} (p : b.Pol g r)
    {y f} (hy : b.Off y)
    (hf : ∀ t, b.Off t → pair t f = pair t (symbol g r e y)) :
    b.inverse g f = y := by
  let z := symbol g r e y
  have tt (j) : pair (b.h j) z = 0 :=
    SW.Theory.pair_tt_symbol p.setup p.null (p.frame.tt _) hy.1.1
  have hz : b.adjoint z = z := by simp [adjoint, tt]
  have h : complement g e e (b.adjoint f) = complement g e e z := by
    apply pair_ext
    intro t
    have ho : b.Off (b.project (complement g e e t)) :=
      projected_off q (SW.Theory.slice_complement p.setup.gauge ..)
    rw [← hz, ← SW.Theory.complement_pair p.setup p.null, b.pair_adjoint,
      ← SW.Theory.complement_pair p.setup p.null t, b.pair_adjoint]
    exact hf _ ho
  dsimp [z] at h
  rw [inverse, h, SW.Theory.complement_symbol p.setup p.null p.frame hy.1.1,
    SW.Theory.cut_slice _ hy.1, project_sub_write q hy]

end Unboost

variable [Request] [Design] [Forecast] [E.Size] {m : Menu}

/-- The actual data at a boosted point of a secular window. -/
def Skin.unboost (s : Skin m) (i : Mode m K) (z : K4) : Unboost :=
  let r := score i
  let a := s.boost r z
  let ι := algebraMap K KC
  { J := (s.b.jac r.anchor a).map ι
    unit := ι s.kit.unit
    α := ι s.b.alpha
    Γ := (s.kit.lower r a).map ι
    upper := (s.kit.upper r a).map ι
    P := (s.kit.frame r a).map ι
    vel := ι ∘ s.kit.vel r }

/-- Vanishing buzz entails vanishing TT reading. -/
theorem Skin.Issued.label_zero {s : Skin m} {i} (hs : s.Issued) (hi : s.plan.Has i)
    (hp : Kit.pure (score i) (whistle i))
    {z} (hz : z ∈ (s.window i).S) {y} (hy : s.kit.buzz i y ((s.window i).chart z) = 0) :
    (s.window i).label y z = 0 := by
  let w := s.window i
  let p := s.cell (score i) z
  have tap := (hs.responds i hi).tap hp _ hz y
  have hl : p.label (y (w.chart z)) = 0 := by
    have e : p.emit (p.label (y (w.chart z))) = 0 := tap.symm.trans hy
    have h : ∀ t, p.label (p.emit t) = t := hs.label_emit hi (pure_sec hp) hz
    rw [← h (p.label _), e, p.linear_label.map_zero]
  rw [show p = w.pixel z from (hs.responds i hi).pixel _ hz] at hl
  rw [Window.label, Window.Y, (lin_readTT ..).map_smul, smul_comm]
  exact smul_eq_zero_of_right _ hl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

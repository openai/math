module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ClearedAndSmoothPressureDayData
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.Length
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PlaneKinematics
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Set Filter Topology Matrix CrossMatrix
open scoped FastCol Matrix.Norms.Elementwise Quick

variable [Scale]

@[expose] public section

/-! ## Raw data and construction -/

/-- Raw trajectory data. -/
structure Stream where
  Y : FieldOn AsymptoticVector3
  F : FieldOn AsymptoticMatrix3
  A : FieldOn AsymptoticMatrix3

namespace Stream
variable (s : Stream)

def density (x : Event) := (s.F x).det

def B (x : Event) := (s.A x)ᵀ - s.A x

def left (x : Event) := (s.F x).col 0
def right (x : Event) := (s.F x).col 1
def N (x : Event) := s.left x ⨯₃ s.right x
def C (x : Event) := (s.N x ⬝ᵥ s.N x)⁻¹ • s.N x
def n (x : Event) := (clen (s.N x))⁻¹ • s.N x

/-- Adjusted, symmetric velocity gradient. -/
def adjusted (x : Event) :=
  s.A x + s.B x * Matrix.vecMulVec (s.n x) (s.n x)

structure OK (b : Board) : Prop where
  regY : RegularOn s.Y b.dom
  regF : RegularOn s.F b.dom
  regA : RegularOn s.A b.dom
  det : ∀ x ∈ b.dom, 0 < s.density x
  inj : ∀ t ∈ b.U, InjOn (slice s.Y t) b.Ω
  jac : ∀ x ∈ b.dom, jacobianWithin univ (slice s.Y x.1) x.2 = s.F x
  slope : ∀ x ∈ b.dom, dot s.F x = s.A x * s.F x
  trace : ∀ x ∈ b.dom, (s.A x).trace = 0
  cauchy : ∀ x ∈ b.dom,
    dot s.B x = -((s.A x)ᵀ * s.B x + s.B x * s.A x)
  flat : ∀ x ∈ b.dom, s.left x ⬝ᵥ (s.B x *ᵥ s.right x) = 0

/-- Start with the third column normal. -/
def W (x : Event) : AsymptoticMatrix3 := (s.F x).updateCol 2 (s.C x)

/-- Defect to fix: (adjusted - D) C. -/
def spin (x : Event) : AsymptoticVector3 :=
  (2 : 𝓡) • ((1 - vecMulVec (s.n x) (s.n x)) *ᵥ (s.adjusted x *ᵥ s.C x))

/-- Source for horizontal correction. -/
def steer (x : Event) : AsymptoticVector3 :=
  (s.W x).adjugate *ᵥ s.spin x

def correction (a : 𝓡) (x : Event) : AsymptoticVector3 :=
  s.W x *ᵥ integrate a s.steer x

def V (a : 𝓡) (x : Event) : AsymptoticMatrix3 :=
  (s.F x).updateCol 2 (s.C x + s.correction a x)

def build (a : 𝓡) : Vie := fun x =>
  ⟨s.Y x, s.F x, s.A x, ((s.V a x, s.adjusted x), s.N x, s.C x, s.n x)⟩

structure Rate (b : Box Event) (P : ℝ) : Prop where
  Y : Tab b s.Y P
  F : Tab b s.F P
  A : Tab b s.A P
  invertible : ∀ x ∈ b.U, x ∈ b.test → ‖(s.density x)⁻¹‖ ≤ P
  relative : Relative b s.F

structure Compare (b : Box Event) (r : Stream) (δ : ℝ) : Prop where
  Y : Tab b (r.Y - s.Y) δ
  left : Tab b (r.left - s.left) δ
  right : Tab b (r.right - s.right) δ
  density : Tab b (r.density - s.density) δ
  adjusted : Tab b (r.adjusted - s.adjusted) δ

end Stream

/-! ## Local calculus

Evolution of the normal and its dual through `Vie.Face`, which does not
use the third-column evolution; also `Vie.OK.G`, which does.
-/

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.CDAt.of_germ
    {x v : X} {f g : X → Y} {d : Y}
    (hf : HasRegularDerivAlongAt x v f d) (e : f =ᶠ[𝓝 x] g) :
    HasRegularDerivAlongAt x v g d :=
  ⟨hf.reg.congr e.symm, (cds_congr_nhds e.symm [v]).trans hf.eqn⟩

end

theorem area_dual (F : AsymptoticMatrix3) (x : AsymptoticVector3) :
    (F.col 0 ⨯₃ F.col 1) ⬝ᵥ (F *ᵥ x) = F.det * x 2 := by
  have e : F.adjugate 2 = F.col 0 ⨯₃ F.col 1 :=
    adjugate_eq_cross F 2
  rw [← e]
  exact congrFun (adj_mulVec F x) 2

/-- Cross product of first two columns tested against the third. -/
theorem area_det (F : AsymptoticMatrix3) :
    (F.col 0 ⨯₃ F.col 1) ⬝ᵥ F.col 2 = F.det := by
  simpa only [mulVec_single_one, Pi.single_eq_same, mul_one] using area_dual F (Pi.single 2 1)

theorem area_ne {F : AsymptoticMatrix3} (h : F.det ≠ 0) :
    F.col 0 ⨯₃ F.col 1 ≠ 0 :=
  fun e => h (by rw [← area_det, e, zero_dotProduct])

theorem dot_ne {N : AsymptoticVector3} (h : N ≠ 0) : N ⬝ᵥ N ≠ 0 :=
  (asymptoticVector_dot_self_pos h).ne'

theorem dual_dot {N : AsymptoticVector3} (h : N ≠ 0) :
    N ⬝ᵥ ((N ⬝ᵥ N)⁻¹ • N) = 1 := by
  rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀]
  exact dot_ne h

theorem unit_dot {N : AsymptoticVector3} (h : N ≠ 0) :
    ((clen N)⁻¹ • N) ⬝ᵥ ((clen N)⁻¹ • N) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_smul, ← sq, inv_pow, sq_clen]
  exact inv_mul_cancel₀ (dot_ne h)

namespace Lamp.OK
variable {l : Lamp}

theorem ne (h : l.OK) : l.N ≠ 0 := by
  rw [h.cross]
  exact area_ne (by rw [h.det]; exact one_ne_zero)

theorem NC (h : l.OK) : l.N ⬝ᵥ l.C = 1 := by
  rw [h.dual]; exact dual_dot h.ne

theorem n_dot (h : l.OK) : l.n ⬝ᵥ l.n = 1 := by
  rw [h.unit]; exact unit_dot h.ne

theorem normal_eq (h : l.OK) : l.normal = vecMulVec l.C l.N := by
  rw [normal, h.unit, h.dual, smul_vecMulVec, vecMulVec_smul, smul_smul, ← sq, inv_pow,
    sq_clen, smul_vecMulVec]

theorem normal_mul (h : l.OK) (x : AsymptoticVector3) :
    l.normal *ᵥ x = (l.N ⬝ᵥ x) • l.C := by
  rw [h.normal_eq, outer_mulVec]

theorem normal_N (h : l.OK) : l.normal *ᵥ l.N = l.N := by
  rw [h.normal_mul, h.dual, smul_inv_smul₀ (dot_ne h.ne)]

theorem proj_flat (h : l.OK) (x : AsymptoticVector3) : l.N ⬝ᵥ (l.proj *ᵥ x) = 0 := by
  rw [proj, sub_mulVec, one_mulVec, h.normal_mul, dotProduct_sub, dotProduct_smul, h.NC,
    smul_eq_mul, mul_one, sub_self]

theorem dual_V (h : l.OK) (x : AsymptoticVector3) : l.N ⬝ᵥ (l.V *ᵥ x) = x 2 := by
  rw [h.cross, area_dual, h.det, one_mul]

theorem contract_normal (h : l.OK) :
    contract l.Av l.normal = l.N ⬝ᵥ (l.Av *ᵥ l.C) := by
  rw [contract, h.normal_eq, h.sym, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

end Lamp.OK

theorem correction_trace (A : AsymptoticMatrix3) (n : AsymptoticVector3) :
    ((Aᵀ - A) * vecMulVec n n).trace = 0 := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, sub_mulVec, dotProduct_sub,
    dotProduct_mulVec n Aᵀ, vecMul_transpose, dotProduct_comm, sub_self]

namespace Spot.OK
variable {s : Spot}

theorem trace (h : s.OK) : s.A.trace = 0 := by
  have e := h.lamp.trace
  rwa [h.vacuum, trace_add, Lamp.normal, B, correction_trace, add_zero] at e

theorem Av_N (h : s.OK) : s.L.Av *ᵥ s.L.N = s.Aᵀ *ᵥ s.L.N := by
  rw [h.vacuum, add_mulVec, ← mulVec_mulVec, h.lamp.normal_N, B, sub_mulVec,
    add_sub_cancel]

theorem Av_flat (h : s.OK) {x : AsymptoticVector3} (hx : s.L.N ⬝ᵥ x = 0) :
    s.L.Av *ᵥ x = s.A *ᵥ x := by
  rw [h.vacuum, add_mulVec, ← mulVec_mulVec, h.lamp.normal_mul, hx, zero_smul,
    mulVec_zero, add_zero]

theorem col (h : s.OK) {i : Fin 3} (hi : i ≠ 2) :
    s.L.V.col i = s.F.col i := by
  have e := h.horiz (Pi.single i 1) (Pi.single_eq_of_ne hi.symm _)
  rwa [mulVec_single_one, mulVec_single_one] at e

theorem area (h : s.OK) :
    s.L.N = s.F.col 0 ⨯₃ s.F.col 1 := by
  rw [h.lamp.cross, h.col (by decide), h.col (by decide)]

theorem dual_F (h : s.OK) (x : AsymptoticVector3) : s.L.N ⬝ᵥ (s.F *ᵥ x) = s.F.det * x 2 := by
  rw [h.area, area_dual]

end Spot.OK

section

variable {x : Event} {F : FieldOn AsymptoticMatrix3} {A : AsymptoticMatrix3}

private theorem advect_cof (h : HasRegularDerivAlongAt x (1, 0) F (A * F x))
    (ht : A.trace = 0) (hn : (F x).det ≠ 0) :
    HasRegularDerivAlongAt x (1, 0) (fun y => (F y).adjugateᵀ) (-(Aᵀ * (F x).adjugateᵀ)) := by
  rw [← transpose_mul, ← transpose_neg]
  exact (h.adjugate_advect ht hn).transpose

end

namespace Vie

/-- Evolution needed for the normal pair. -/
structure Face (g : Vie) (x : Event) : Prop where
  spots : ∀ᶠ y in 𝓝 x, (g y).OK
  slope : HasRegularDerivAlongAt x (1, 0) g.F ((g x).A * (g x).F)

variable {g : Vie} {b : Board} {x : Event}

theorem OK.face (h : g.OK b) (hb : b.OK) (hx : x ∈ b.dom) :
    g.Face x :=
  let nh := hb.isOpen.mem_nhds hx
  ⟨eventually_of_mem nh h.spot, h.regF.regAt nh, h.slope x hx⟩

namespace Face

theorem spot (h : g.Face x) : (g x).OK := h.spots.self_of_nhds

theorem density (h : g.Face x) : HasRegularDerivAlongAt x (1, 0) g.density 0 :=
  h.slope.det_advect h.spot.trace

theorem N (h : g.Face x) :
    HasRegularDerivAlongAt x (1, 0) (fun y => (g y).L.N) (-((g x).L.Av *ᵥ (g x).L.N)) := by
  have d := (advect_cof h.slope h.spot.trace h.spot.det.ne').col 2
  have e : ∀ᶠ y in 𝓝 x, (g.F y).adjugateᵀ.col 2 = (g y).L.N :=
    h.spots.mono fun _ hy => (adjugate_eq_cross _ 2).trans hy.area.symm
  rw [h.spot.Av_N, ← e.self_of_nhds]
  exact Asymptotic.CDAt.of_germ d e

theorem C (h : g.Face x) :
    HasRegularDerivAlongAt x (1, 0) (fun y => (g y).L.C) (g x).L.dC := by
  have l := h.spot.lamp
  have d := (((h.N.dot h.N).inv (dot_ne l.ne)).smul h.N)
  refine (Asymptotic.CDAt.of_germ d (h.spots.mono fun _ hy => hy.lamp.dual.symm)).of_eq ?_
  rw [Lamp.dC, l.contract_normal, l.dual, mulVec_smul, dotProduct_smul, smul_eq_mul,
    smul_smul, smul_neg, ← sub_eq_add_neg]
  congr 2
  rw [dotProduct_comm, dotProduct_neg]
  ring

end Face

theorem OK.G (h : g.OK b) (hb : b.OK) (hx : x ∈ b.dom) :
    HasRegularDerivAlongAt x (1, 0) (fun y => (g y).L.G) (-((g x).L.Av * (g x).L.G)) := by
  have l := (h.spot x hx).lamp
  rw [← l.sym]
  apply advect_cof (F := g.V) ?_ l.trace (l.det ▸ one_ne_zero)
  exact ⟨(h.regL.regAt (hb.isOpen.mem_nhds hx)).fst.fst, h.frame x hx⟩

end Vie

end

/-! ## Correctness

On both horizontal columns the adjustment acts by zero.
We start with W (third column C), evolve C and correct its defect
by horizontal variation of constants using W itself.
-/

namespace Stream

theorem patch_sym {A : AsymptoticMatrix3} {u : AsymptoticVector3}
    (h : u ⬝ᵥ u = 1) (ha : u ⬝ᵥ axial A = 0) :
    let M := A + (Aᵀ - A) * vecMulVec u u
    Mᵀ = M := by
  apply (axial_eq_zero _).mp
  rw [mul_vecMulVec, axial_add, axial_vecMulVec, ← neg_sub A, neg_mulVec, ← cross_axial,
    cross_anticomm, cross_cross_eq_smul_sub_smul', ha, h, one_smul, zero_smul, zero_sub,
    add_neg_cancel]

theorem patch_flat (A : AsymptoticMatrix3) (u v : AsymptoticVector3) :
    (u ⨯₃ v) ⬝ᵥ axial A = u ⬝ᵥ ((Aᵀ - A) *ᵥ v) := by
  rw [dot_cross_axial, sub_mulVec, dotProduct_sub, dotProduct_mulVec _ Aᵀ, vecMul_transpose,
    dotProduct_comm]

theorem update_flat (F : AsymptoticMatrix3) (z w : AsymptoticVector3) (hw : Horizontal w) :
    F.updateCol 2 z *ᵥ w = F *ᵥ w := by
  ext
  simp only [mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 2
  · simp [hi, show w 2 = 0 from hw]
  · simp [hi]

theorem update_left (F : AsymptoticMatrix3) (z : AsymptoticVector3) {i} (h : i ≠ 2) :
    (F.updateCol 2 z).col i = F.col i := by ext; simp [h]

theorem update_right (F : AsymptoticMatrix3) (z : AsymptoticVector3) :
    (F.updateCol 2 z).col 2 = z := by ext; simp

theorem reg_update {S : Set Event} {F : FieldOn AsymptoticMatrix3} {z : FieldOn AsymptoticVector3}
    (hf : RegularOn F S) (hz : RegularOn z S) :
    RegularOn (fun x => (F x).updateCol 2 (z x)) S := by
  refine .of_entry fun i j => ?_
  by_cases hj : j = 2
  · simpa [hj] using hz.apply i
  · simpa [hj] using hf.entry i j

def slot (s : Stream) (z : FieldOn AsymptoticVector3) : Vie := fun x =>
  ⟨s.Y x, s.F x, s.A x, (((s.F x).updateCol 2 (z x), s.adjusted x), s.N x, s.C x, s.n x)⟩

namespace OK
variable {s : Stream} {b : Board} {x : Event}

theorem ne (h : s.OK b) (hx : x ∈ b.dom) : s.N x ≠ 0 :=
  area_ne (h.det x hx).ne'

theorem sym (h : s.OK b) (hx : x ∈ b.dom) :
    (s.adjusted x)ᵀ = s.adjusted x :=
  patch_sym (unit_dot (h.ne hx)) (by
    rw [n, smul_dotProduct, N, patch_flat, show (s.A x)ᵀ - s.A x = s.B x from rfl, h.flat x hx,
      smul_zero])

theorem spot (h : s.OK b) (hx : x ∈ b.dom)
    {z : FieldOn AsymptoticVector3} (hz : s.N x ⬝ᵥ z x = 1) : (s.slot z x).OK := by
  let M := (s.F x).updateCol 2 (z x)
  have e : s.N x = M.col 0 ⨯₃ M.col 1 := by
    unfold M
    rw [update_left _ _ (by decide), update_left _ _ (by decide)]
    rfl
  have d : M.det = 1 := by
    rw [← area_det, ← e, update_right]
    exact hz
  have t : (s.adjusted x).trace = 0 := by
    rw [adjusted, trace_add, B, correction_trace, add_zero, h.trace x hx]
  exact ⟨⟨d, e, rfl, rfl, h.sym hx, t⟩, h.det x hx, update_flat _ _, rfl⟩

theorem center (h : s.OK b) (hx : x ∈ b.dom) : (s.slot s.C x).OK :=
  h.spot hx (dual_dot (h.ne hx))

theorem steers (h : s.OK b) (hx : x ∈ b.dom) :
    s.W x *ᵥ s.steer x = s.spin x :=
  mulVec_adj_cancel (h.center hx).lamp.det (s.spin x)

theorem steer_horizontal (h : s.OK b) (hx : x ∈ b.dom) : Horizontal (s.steer x) := by
  let l := (h.center hx).lamp
  rw [Horizontal, ← l.dual_V (s.steer x)]
  change _ ⬝ᵥ (s.W x *ᵥ s.steer x) = 0
  rw [h.steers hx, spin, dotProduct_smul]
  exact (congrArg _ (l.proj_flat _)).trans (smul_zero _)

variable {a : 𝓡}

theorem regular (h : s.OK b) (hb : b.OK) (ha : a ∈ b.U) :
    RegularOn s.steer b.dom ∧ RegularOn (s.build a).L b.dom := by
  have hN : RegularOn s.N b.dom := (h.regF.col 0).cross (h.regF.col 1)
  have hC : RegularOn s.C b.dom :=
    ((hN.dot hN).inv fun _ hx => dot_ne (h.ne hx)).smul hN
  have hn : RegularOn s.n b.dom :=
    ((hN.clen fun _ => h.ne).inv fun _ hx => (clen_pos.mpr (h.ne hx)).ne').smul hN
  have norm := hn.vecMulVec hn
  have had : RegularOn s.adjusted b.dom :=
    h.regA.add ((h.regA.transpose.sub h.regA).matMul norm)
  have w : RegularOn s.W b.dom := reg_update h.regF hC
  have hs : RegularOn s.steer b.dom := w.adjugate.mulVec (.smul (.const _)
    (((RegularOn.const _).sub norm).mulVec (had.mulVec hC)))
  have hc : RegularOn (s.correction a) b.dom := w.mulVec (reg_integrate hb hs ha)
  have v : RegularOn (s.V a) b.dom := reg_update h.regF (hC.add hc)
  exact ⟨hs, (v.prod had).prod (hN.prod (hC.prod hn))⟩

variable (h : s.OK b) (hb : b.OK) (ha : a ∈ b.U)
include h hb ha

theorem turn (hx : x ∈ b.dom) : Horizontal (integrate a s.steer x) := by
  let p : AsymptoticVector3 →L[𝓡] 𝓡 := ContinuousLinearMap.proj 2
  change p (intervalIntegral a x.1 (fun t => s.steer (t, x.2))) = 0
  have sub := hb.interval.uIcc_subset ha hx.1
  rw [← intervalIntegral_clm ((reg_column (h.regular hb ha).1 hx.2).ni.mono sub)]
  refine (intervalIntegral_congr (g := fun _ => 0) ?_).trans (by simp)
  exact fun _ ht => h.steer_horizontal ⟨sub ht, hx.2⟩

theorem shifted (hx : x ∈ b.dom) :
    s.correction a x = s.F x *ᵥ integrate a s.steer x :=
  update_flat _ _ _ (h.turn hb ha hx)

theorem flat_shift (hx : x ∈ b.dom) :
    s.N x ⬝ᵥ s.correction a x = 0 :=
  ((h.center hx).lamp.dual_V _).trans (h.turn hb ha hx)

theorem new_spot (hx : x ∈ b.dom) : (s.build a x).OK :=
  h.spot hx (z := fun y => s.C y + s.correction a y)
    (by rw [dotProduct_add, h.flat_shift hb ha hx, add_zero]; exact dual_dot (h.ne hx))

theorem face (hx : x ∈ b.dom) : (s.build a).Face x :=
  ⟨eventually_of_mem (hb.isOpen.mem_nhds hx) (fun _ => h.new_spot hb ha),
   h.regF.regAt (hb.isOpen.mem_nhds hx), h.slope x hx⟩

theorem move (hx : x ∈ b.dom) :
    HasRegularDerivAlongAt x (1, 0) (s.correction a)
      (s.adjusted x *ᵥ s.correction a x + s.spin x) := by
  have df : HasRegularDerivAlongAt x (1, 0) s.F (s.A x * s.F x) := (h.face hb ha hx).slope
  have reg := (h.regular hb ha).1
  have dt : HasRegularDerivAlongAt x (1, 0) (integrate a s.steer) (s.steer x) :=
    ⟨(reg_integrate hb reg ha).regAt (hb.isOpen.mem_nhds hx), dot_integrate hb reg ha hx⟩
  have e : s.adjusted x *ᵥ s.correction a x = _ :=
    (h.center hx).Av_flat (h.flat_shift hb ha hx)
  have w : s.W x *ᵥ s.steer x = s.F x *ᵥ s.steer x :=
    update_flat _ _ _ (h.steer_horizontal hx)
  rw [e, h.shifted hb ha hx, mulVec_mulVec, ← h.steers hx, w]
  exact Asymptotic.CDAt.of_germ (df.mulVec dt) (eventually_of_mem (hb.isOpen.mem_nhds hx)
    fun _ hy => (h.shifted hb ha hy).symm)

omit h hb ha in
theorem cancel {l : Lamp} (hl : l.OK) (w : AsymptoticVector3) :
    l.dC + (l.Av *ᵥ w + (2 : 𝓡) • (l.proj *ᵥ (l.Av *ᵥ l.C))) =
      l.Av *ᵥ (l.C + w) := by
  rw [Lamp.dC, hl.contract_normal, Lamp.proj, sub_mulVec, one_mulVec, hl.normal_mul,
    mulVec_add, mul_smul, two_smul, two_smul]
  abel

theorem third (hx : x ∈ b.dom) :
    HasRegularDerivAlongAt x (1, 0) (fun y => s.C y + s.correction a y)
      (s.adjusted x *ᵥ (s.C x + s.correction a x)) :=
  ((h.face hb ha hx).C.add (h.move hb ha hx)).of_eq
    (cancel (h.new_spot hb ha hx).lamp _)

theorem column (hx : x ∈ b.dom) (j : Fin 3) :
    HasRegularDerivAlongAt x (1, 0) (fun y => (s.V a y).col j)
      (s.adjusted x *ᵥ (s.V a x).col j) := by
  unfold V
  by_cases hj : j = 2
  · simpa only [hj, update_right] using h.third hb ha hx

  simp only [update_left _ _ hj]
  have hz := (h.center hx).dual_F (Pi.single j 1)
  rw [mulVec_single_one, Pi.single_eq_of_ne (Ne.symm hj), mul_zero] at hz
  exact ((h.face hb ha hx).slope.col j).of_eq ((h.center hx).Av_flat hz).symm

theorem frame (hx : x ∈ b.dom) :
    dot (s.V a) x = s.adjusted x * s.V a x := by
  have hr : RegularAt (s.V a) x :=
    ((h.regular hb ha).2.regAt (hb.isOpen.mem_nhds hx)).fst.fst
  ext i j
  exact congrFun (((hr.cdat _).col j).eqn.symm.trans (h.column hb ha hx j).eqn) i

end OK

end Stream

/-!
## Vacuum frame bills

We price the constructed lamp for a *pair* of reconstruction
problems, obtaining the ordinary bill as a special case. Although
the data need not be close in the third column, we don't need that
column to evolve the vacuum frames. Proportional jets let us freely
take reciprocals of lengths.
-/

section

open PressureLaw.Stream

structure Ready (b : Box Event) (s : Stream) (P : ℝ) : Prop where
  grade : b.grade = 0
  one : 1 ≤ P
  ne : ∀ x ∈ b.U, s.density x ≠ 0
  rate : s.Rate b P

variable {b : Box Event} {s r : Stream} {P δ : ℝ}

theorem Ready.det (h : Ready b s P) : Proportional b s.density :=
  ⟨h.rate.F.reg.det, h.ne, fun x hx ht => relative_det (h.rate.relative x hx ht) (h.ne x hx)⟩

theorem Ready.area (h : Ready b s P) : Proportional b s.N :=
  ⟨(h.rate.F.reg.col 0).cross (h.rate.F.reg.col 1), fun _ hx => area_ne (h.ne _ hx),
   fun x hx ht => relative_area (h.rate.relative x hx ht) (h.ne x hx)⟩

theorem Ready.density (h : Ready b s P) : Tab b s.density (P ^ 3) := by
  simpa only [Fintype.card_fin] using! h.rate.F.det

theorem Ready.inverse (h : Ready b s P) : Tab b s.density⁻¹ P :=
  h.det.inv.tab h.grade (zero_le_one.trans h.one) h.rate.invertible

theorem Ready.short (h : Ready b s P) :
    Tab b (fun x => (clen (s.N x))⁻¹) (P ^ 2) := by
  refine h.area.length.inv.tab h.grade (sq_nonneg _) fun x hx ht => ?_
  have w : ‖s.density x‖ ≤ ‖s.N x‖ * ‖(s.F x).col 2‖ := by
    rw [Stream.density, ← area_det]
    exact norm_dotProduct_le _ _
  have d := h.rate.invertible x hx ht
  rw [norm_inv] at d
  rw [Pi.inv_apply, norm_inv, norm_clen]
  trop [d, h.one, w, norm_pos_iff.mpr (h.ne x hx), norm_nonneg (s.N x),
    (h.rate.F.col 2).norm hx ht, norm_nonneg ((s.F x).col 2)]

theorem join {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {f g : FieldOn Y}
    (hf : Tab b f P) (hg : Tab b g P) (hd : Tab b (g - f) δ) (hP : 1 ≤ P) :
    PairTab b f g δ P :=
  ⟨hf, hg, hd.mono (le_mul_of_one_le_right hd.nonneg hP), hd.nonneg⟩

theorem update {z w : FieldOn AsymptoticVector3} {B : ℝ}
    (hl : PairTab b s.left r.left δ P)
    (hr : PairTab b s.right r.right δ P)
    (h : PairTab b z w δ B) (hle : P ≤ B) :
    PairTab b (fun x => (s.F x).updateCol 2 (z x)) (fun x => (r.F x).updateCol 2 (w x))
      δ B := by
  refine .of_entry h.nonneg h.left.nonneg (fun i j => ?_)
  fin_cases j
  · simpa [left] using (hl.mono hle).apply i
  · simpa [right] using (hr.mono hle).apply i
  · simpa using h.apply i

theorem Ready.adjust (hs : Ready b s P) (hn : Tab b s.n (P ^ 8)) :
    Tab b s.adjusted (P ^ 17) :=
  (hs.rate.A.add ((hs.rate.A.transpose.sub hs.rate.A).matMul (hn.vecMulVec hn))).mono
    (by trop [hs.one])

theorem dual (s : Stream) :
    s.C = fun x => (clen (s.N x))⁻¹ • s.n x := by
  funext x
  rw [C, n, smul_smul, ← sq, inv_pow, sq_clen]

theorem normals (ho : IsOpen b.U) (hs : Ready b s P) (hr : Ready b r P)
    (p : PairTab b s.N r.N δ (P ^ 2)) :
    PairTab b s.n r.n δ (P ^ 8) ∧ PairTab b s.C r.C δ (P ^ 14) := by
  have len := p.length ho hs.grade hs.area hr.area
  have inv : PairTab b (fun x => (clen (s.N x))⁻¹) (fun x => (clen (r.N x))⁻¹) δ (P ^ 6) :=
    (len.inv ho hs.area.length.ne hr.area.length.ne hs.short hr.short).mono (by trop [hs.one])
  have hn : PairTab b s.n r.n δ (P ^ 8) := (inv.smul p).mono (by trop [hs.one])
  rw [dual, dual]
  exact ⟨hn, (inv.smul hn).mono (by trop [hs.one])⟩

theorem steering (hone : 1 ≤ P) (hn : PairTab b s.n r.n δ (P ^ 8))
    (hw : PairTab b s.W r.W δ (P ^ 14))
    (had : PairTab b s.adjusted r.adjusted δ (P ^ 17))
    (hc : PairTab b s.C r.C δ (P ^ 14)) :
    PairTab b s.steer r.steer δ (P ^ 75) := by
  have proj := (PairTab.const hw.nonneg 1).sub (hn.vecMulVec hn)
  refine (hw.adjugate.mulVec ((PairTab.const hw.nonneg _).smul
    (proj.mulVec (had.mulVec hc)))).mono ?_
  rw [norm_one]
  trop [hone, show ‖(2 : 𝓡)‖ = 1 by simp]

theorem lamp {b : Board} {d : Drum} {a : 𝓡}
    (hb : b.OK) (hd : d.OK b) (ha : a ∈ d.span)
    (hs : Ready (d.box b) s P) (hr : Ready (d.box b) r P)
    (cmp : s.Compare (d.box b) r δ) :
    PairTab (d.box b) (s.build a).L (r.build a).L δ (P ^ 100) := by
  have h₀ := join (hs.rate.F.col 0) (hr.rate.F.col 0) cmp.left hs.one
  have h₁ := join (hs.rate.F.col 1) (hr.rate.F.col 1) cmp.right hs.one
  have p : PairTab (d.box b) s.N r.N δ (P ^ 2) := by rw [sq]; exact h₀.cross h₁
  obtain ⟨hn, hc⟩ := normals hb.isOpen hs hr p
  have had := join (hs.adjust hn.left) (hr.adjust hn.right) cmp.adjusted
    (one_le_pow₀ hs.one)
  have hw : PairTab (d.box b) s.W r.W δ (P ^ 14) := update h₀ h₁ hc (by trop [hs.one])

  have hcorr := hw.mulVec ((steering hs.one hn hw had hc).integrate hb hd ha)
  have hv : PairTab (d.box b) (s.V a) (r.V a) δ (P ^ 89) :=
    update h₀ h₁ ((hc.add hcorr).mono (by trop [hs.one])) (by trop [hs.one])
  exact ((hv.prod had).prod (p.prod (hc.prod hn))).mono (by trop [hs.one])

theorem selfCompare : s.Compare b s 0 := by
  constructor <;> rw [sub_self] <;> exact Tab.zero

end

/-! ## API -/

namespace Build

variable {s r : Stream} {b : Board} {d : Drum} {a : 𝓡} {P Q δ q : ℝ}

/-- The vacuum frame works. -/
public theorem ok (hb : b.OK) (h : s.OK b) (ha : a ∈ b.U) : (s.build a).OK b :=
  ⟨h.regY, h.regF, h.regA, (h.regular hb ha).2, fun _ => h.new_spot hb ha,
    h.inj, h.jac, h.slope, fun _ => h.frame hb ha, h.cauchy⟩

/-- Its bill is polynomial. -/
public theorem rate (hb : b.OK) (hd : d.OK b) (hz : d.grade = 0) (hs : s.OK b)
    (ha : a ∈ d.span) (hone : 1 ≤ P) (rate : s.Rate (d.box b) P) (hQ : P ^ 100 ≤ Q) :
    (s.build a).Rate (d.box b) Q := by
  have h : Ready (d.box b) s P :=
    ⟨hz, hone, fun x hx => (hs.det x hx).ne', rate⟩
  have le : P ≤ Q := by trop [hone, hQ]
  exact ⟨rate.Y.mono le, rate.F.mono le, rate.A.mono le,
    h.density.mono (by trop [hone, hQ]), h.inverse.mono le,
    (lamp hb hd ha h h selfCompare).left.mono hQ, rate.relative⟩

/-- Frame comparison is also polynomial. -/
public theorem companion (hb : b.OK) (hd : d.OK b) (hz : d.grade = 0)
    (hs : s.OK b) (hr : r.OK b) (ha : a ∈ d.span) (hone : 1 ≤ P)
    (rate : s.Rate (d.box b) P) (rate' : r.Rate (d.box b) P)
    (cmp : s.Compare (d.box b) r δ) (hq : P ^ 100 * δ ≤ q) :
    (s.build a).Companion (d.box b) (r.build a) q := by
  have h : Ready (d.box b) s P :=
    ⟨hz, hone, fun x hx => (hs.det x hx).ne', rate⟩
  have h' : Ready (d.box b) r P :=
    ⟨hz, hone, fun x hx => (hr.det x hx).ne', rate'⟩
  have le : δ ≤ q := by trop [hone, hq, cmp.Y.nonneg]
  exact ⟨cmp.Y.mono le, cmp.density.mono le,
    (cmp.density.diff_inv hb.isOpen h'.ne h.ne h'.inverse h.inverse).mono
      (by trop [hone, hq, cmp.Y.nonneg]),
    (lamp hb hd ha h h' cmp).diff.mono ((mul_comm ..).trans_le hq)⟩

end Build

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes

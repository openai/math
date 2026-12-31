module

public import OAI.Analysis.AsymptoticField.GaugeSpace.FirstVariation
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra

/-!
# Cells over dual numbers

Paper III RD / RF. Single-layer algebraic identities **and estimates**
can be applied to first variations (also through changes of variables)
by working over the dual-number ring. In particular we obtain quantitative
Taylor estimates without explicit Hessians.

We extend
* the differential-integral structure (`Cell.dual`);
* the gauge on the ring (`Good.dual`; on the variations it can be
  a different gauge, and we can shift it arbitrarily, as in
  `ModuleGood.shift`).

We also recognize the explicit frozen linearizations as variations
(`var_fRes`, `var_fStress`, `var_fChild`).
-/

open OAI.LinearAlgebra.CrossProduct

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace GaugeSpace
open FirstVariation DifferentialLayer Matrix

variable {A : Type}

/-! ## Basic algebra -/

namespace FirstVariation

variable [CommRing A] (M : Mat3 (Tgt A))

@[simp] theorem base_det : base M.det = (base M).det := baseHom.map_det M

@[simp] theorem base_adjugate : base M.adjugate = (base M).adjugate :=
  baseHom.map_adjugate M

@[simp] theorem base_trace : base M.trace = (base M).trace := by simp [trace]

@[simp] theorem var_trace : var M.trace = (var M).trace := by simp [trace]

theorem var_adjugate : var M.adjugate = ladj (base M) (var M) := by
  ext i j
  simp [ladj_entry, adjugate_entry]

/-- Grading derivation. -/
def grading : Der (Tgt A) where
  toLinearMap := AddMonoidHom.toIntLinearMap
    { toFun := fun x => both 0 (var x)
      map_zero' := by simp
      map_add' := fun _ _ => stereo_ext (by simp) (by simp) }
  map_one_eq_zero' := by simp
  leibniz' x y := by
    apply stereo_ext
    · simp
    · simp [add_comm, mul_comm]

@[simp] theorem base_grading (x : Tgt A) : base (grading x) = 0 := rfl
@[simp] theorem var_grading (x : Tgt A) : var (grading x) = var x := rfl

theorem var_det (M : Mat3 (Tgt A)) :
    var M.det = trace ((base M).adjugate * var M) := by
  rw [← var_grading, der_det, var_trace, var_matMul, base_adjugate]
  change trace (_ * 0 + (base M).adjugate * var M) = _
  rw [mul_zero, zero_add]

end FirstVariation

/-! ## Extending the cell structure -/

namespace DifferentialLayer

variable [CommRing A]

/-- Lift an additive map diagonally to dual numbers. -/
def dualAdd (f : A →+ A) : Tgt A →+ Tgt A where
  toFun x := both (f (base x)) (f (var x))
  map_zero' := stereo_ext (map_zero f) (map_zero f)
  map_add' x y := stereo_ext (map_add f (base x) (base y)) (map_add f (var x) (var y))

@[simp] theorem base_dualAdd (f : A →+ A) (x) :
    base (dualAdd f x) = f (base x) := rfl
@[simp] theorem var_dualAdd (f : A →+ A) (x) :
    var (dualAdd f x) = f (var x) := rfl

def dualDer (D : Der A) : Der (Tgt A) where
  toLinearMap := (dualAdd D.toLinearMap.toAddMonoidHom).toIntLinearMap
  map_one_eq_zero' := stereo_ext D.map_one_eq_zero (map_zero D)
  leibniz' x y := by
    apply stereo_ext
    · exact D.leibniz (base x) (base y)
    · simp [Derivation.leibniz]
      abel

@[simp] theorem base_dualDer (D : Der A) (x) :
    base (dualDer D x) = D (base x) := rfl
@[simp] theorem var_dualDer (D : Der A) (x) :
    var (dualDer D x) = D (var x) := rfl

def dualRing (f : A →+* A) : Tgt A →+* Tgt A where
  __ := dualAdd f.toAddMonoidHom
  map_one' := stereo_ext (map_one f) (map_zero f)
  map_mul' x y := stereo_ext (map_mul f (base x) (base y)) (by simp)

@[simp] theorem base_dualRing (f : A →+* A) (x) :
    base (dualRing f x) = f (base x) := rfl

@[simp] theorem var_dualRing (f : A →+* A) (x) :
    var (dualRing f x) = f (var x) := rfl

/-- A layer's calculus extended to dual numbers. -/
def Cell.dual (c : Cell A) : Cell (Tgt A) where
  d i := dualDer (c.d i)
  b i := dualDer (c.b i)
  dt := dualDer c.dt
  avg := dualAdd c.avg
  prim := dualAdd c.prim
  init := dualRing c.init

namespace Cell

variable (c : Cell A)

@[simp] theorem base_dual_avg (x) : base (c.dual.avg x) = c.avg (base x) := rfl
@[simp] theorem var_dual_avg (x) : var (c.dual.avg x) = c.avg (var x) := rfl

@[simp] theorem base_dual_prim (x) : base (c.dual.prim x) = c.prim (base x) := rfl
@[simp] theorem var_dual_prim (x) : var (c.dual.prim x) = c.prim (var x) := rfl

@[simp] theorem base_dual_init (x) : base (c.dual.init x) = c.init (base x) := rfl
@[simp] theorem var_dual_init (x) : var (c.dual.init x) = c.init (var x) := rfl

@[simp] theorem base_dual_dt (x) : base (c.dual.dt x) = c.dt (base x) := rfl
@[simp] theorem var_dual_dt (x) : var (c.dual.dt x) = c.dt (var x) := rfl

@[simp] theorem base_dual_d (i) (x) : base (c.dual.d i x) = c.d i (base x) := rfl
@[simp] theorem var_dual_d (i) (x) : var (c.dual.d i x) = c.d i (var x) := rfl

@[simp] theorem base_dual_b (i) (x) : base (c.dual.b i x) = c.b i (base x) := rfl
@[simp] theorem var_dual_b (i) (x) : var (c.dual.b i x) = c.b i (var x) := rfl

@[simp] theorem base_dual_osc (x) : base (c.dual.osc x) = c.osc (base x) := rfl
@[simp] theorem var_dual_osc (x) : var (c.dual.osc x) = c.osc (var x) := rfl

theorem Laws.dual {c : Cell A} (h : c.Laws) : c.dual.Laws where
  avg_one := stereo_ext h.avg_one (map_zero c.avg)
  avg_mul_avg x y := by
    apply stereo_ext <;> simp [h.avg_mul_avg]
  dd i j x := stereo_ext (h.dd i j (base x)) (h.dd i j (var x))
  bb i j x := stereo_ext (h.bb i j (base x)) (h.bb i j (var x))
  d_avg i x := stereo_ext (h.d_avg i (base x)) (h.d_avg i (var x))
  b_avg i x := stereo_ext (h.b_avg i (base x)) (h.b_avg i (var x))
  avg_b i x := stereo_ext (h.avg_b i (base x)) (h.avg_b i (var x))
  dt_prim x := stereo_ext (h.dt_prim (base x)) (h.dt_prim (var x))
  prim_dt x := stereo_ext (h.prim_dt (base x)) (h.prim_dt (var x))
  dt_d i x := stereo_ext (h.dt_d i (base x)) (h.dt_d i (var x))
  dt_b i x := stereo_ext (h.dt_b i (base x)) (h.dt_b i (var x))
  dt_avg x := stereo_ext (h.dt_avg (base x)) (h.dt_avg (var x))
  prim_d i x := stereo_ext (h.prim_d i (base x)) (h.prim_d i (var x))
  prim_b i x := stereo_ext (h.prim_b i (base x)) (h.prim_b i (var x))
  prim_avg x := stereo_ext (h.prim_avg (base x)) (h.prim_avg (var x))

end Cell
end DifferentialLayer

/-! ## Extending gauges -/

namespace Gauge

section
variable [AddCommGroup A]

/-- Product gauge for dual numbers. -/
def dual (g h : Gauge A) : Gauge (Tgt A) :=
  g.prod h

variable {g h : Gauge A} {r : ℝ}

theorem dual_iff {x : Tgt A} :
    (g.dual h).B x r ↔ g.B (base x) r ∧ h.B (var x) r := Iff.rfl

theorem dual_vec {x : Vec (Tgt A)} :
    (g.dual h).vec.B x r ↔ g.vec.B (base x) r ∧ h.vec.B (var x) r :=
  forall_and

theorem dual_mat3 {x : Mat3 (Tgt A)} :
    (g.dual h).mat3.B x r ↔ g.mat3.B (base x) r ∧ h.mat3.B (var x) r :=
  (forall_congr' fun _ => dual_vec).trans forall_and

theorem dual_defo {x : Defo (Tgt A)} :
    (g.dual h).defo.B x r ↔ g.defo.B (base x) r ∧ h.defo.B (var x) r :=
  (and_congr dual_mat3 dual_mat3).trans and_and_and_comm

theorem dual_state {x : State (Tgt A)} :
    (g.dual h).state.B x r ↔ g.state.B (base x) r ∧ h.state.B (var x) r :=
  (and_congr dual_vec dual_iff).trans and_and_and_comm

private theorem shift_cost {f : A → A} (hf : h.Cost h f r) (s : ℝ) :
    (h.shift s).Cost (h.shift s) f r := by
  intro x p hx
  exact (hf hx).mono (add_right_comm p s r).le

end

section
variable [CommRing A] {g h : Gauge A}

theorem Product.shift (H : Product g h h) (s : ℝ) :
    Product g (h.shift s) (h.shift s) where
  mul _ _ r q hx hy := (H.mul hx hy).mono (add_assoc r q s).ge

theorem Product.dual (G : Product g g g) (H : Product g h h) :
    Product (g.dual h) (g.dual h) (g.dual h) where
  mul x y r q hx hy := by
    rw [dual_iff, base_mul, var_mul]
    exact ⟨G.mul hx.1 hy.1, (H.symm.mul hx.2 hy.1).add (H.mul hx.1 hy.2)⟩

end

variable [NormedCommRing A] [IsUltrametricDist A] {g h : Gauge A}

theorem NormLike.dual (G : g.NormLike) (H : h.NormLike) : (g.dual h).NormLike := by
  obtain ⟨C, gl, gr⟩ := G
  obtain ⟨D, hl, hr⟩ := H
  have hn (x : Tgt A) p :
      (norm (Tgt A)).B x p ↔ (norm A).B (base x) p ∧ (norm A).B (var x) p := max_le_iff
  have c := le_max_left C D
  have d := le_max_right C D
  refine ⟨max C D, ?_, ?_⟩
  · intro x r hx
    rw [hn] at hx
    exact ⟨gl.mono c hx.1, hl.mono d hx.2⟩
  · intro x r hx
    exact (hn x _).2 ⟨gr.mono c hx.1, hr.mono d hx.2⟩

end Gauge

namespace DifferentialLayer.Cell

open Gauge

section
variable [CommRing A] {c : Cell A} {g : Gauge A} {p : ℝ}

theorem FastHom.dual (fast : c.FastHom g p) (s) :
    c.dual.FastHom (g.dual (g.shift s)) p := by
  obtain ⟨R, cost, avg, comm, eq⟩ := fast
  refine ⟨dualAdd ∘ R,
    fun i _ _ h => ⟨cost i h.1, shift_cost (cost i) s h.2⟩,
    fun i x => stereo_ext (avg i (base x)) (avg i (var x)),
    fun i j x => stereo_ext (comm i j (base x)) (comm i j (var x)), ?_⟩
  intro x
  apply stereo_ext <;> simp [eq]

end

variable [NormedCommRing A] [IsUltrametricDist A]

variable {c : Cell A} {g h : Gauge A} {p gap : ℝ}

theorem ModuleGood.shift (H : c.ModuleGood g h p gap) (s : ℝ) :
    c.ModuleGood g (h.shift s) p gap where
  product := H.product.shift s
  bound_avg := shift_cost H.bound_avg _
  bound_prim := shift_cost H.bound_prim _
  bound_init := shift_cost H.bound_init _
  bound_d i := shift_cost (H.bound_d i) _
  small i := shift_cost (H.small i) _
  equiv := by
    obtain ⟨C, l, r⟩ := H.equiv
    refine ⟨C + |s|, fun x p h => (l h).mono ?_, fun x p h => (r h).mono ?_⟩
    · linarith only [neg_le_abs s]
    · linarith only [le_abs_self s]

variable [Algebra ℚ A]

theorem Good.dual (G : c.Good g p gap) (H : c.ModuleGood g h p gap) :
    c.dual.Good (g.dual h) p gap where
  toLaws := G.toLaws.dual
  nn := G.nn
  pos := G.pos
  mul := (G.product.dual H.product).mul
  rat x := ⟨G.rat x, h.zero⟩
  equiv := G.equiv.dual H.equiv
  bound_avg _ _ x := ⟨G.bound_avg x.1, H.bound_avg x.2⟩
  bound_prim _ _ x := ⟨G.bound_prim x.1, H.bound_prim x.2⟩
  bound_init _ _ x := ⟨G.bound_init x.1, H.bound_init x.2⟩
  bound_d i _ _ x := ⟨G.bound_d i x.1, H.bound_d i x.2⟩
  small i _ _ x := ⟨G.small i x.1, H.small i x.2⟩
  cont_dt := (G.cont_dt.comp continuous_base).prodMk (G.cont_dt.comp continuous_var)

end DifferentialLayer.Cell

/-! ## Identifying the linearization -/

namespace DifferentialLayer

variable [CommRing A]

theorem var_force (D : Vec (Der A)) (M S : Mat3 (Tgt A)) (hS : base S = 0) :
    var (force (dualDer ∘ D) M S) = force D (base M) (var S) := by
  have s (i j) : base (S i j) = 0 := by rw [← base_matrix, hS]; rfl
  have adj (i j) : base (M.adjugate i j) = (base M).adjugate i j := by
    rw [← base_matrix, base_adjugate]
  have db : base (div (dualDer ∘ D) M S) = 0 := by
    ext
    simp [div, s, adj]
  have dv : var (div (dualDer ∘ D) M S) = div D (base M) (var S) := by
    ext
    simp [div, s, adj]
  simp [force, db, dv]

namespace Cell

variable (c : Cell A)
variable (F : Defo (Tgt A)) (S : Mat3 (Tgt A)) (v : Vec (Tgt A))

@[local simp] theorem frozen_dual : c.dual.frozen = c.frozen.dual := rfl

@[local simp] theorem base_parent :
    base (c.dual.parent F) = c.parent (base F) := rfl
@[local simp] theorem var_parent :
    var (c.dual.parent F) = c.parent (var F) := rfl

@[local simp] theorem base_h : base (c.dual.h v) = c.h (base v) := rfl
@[local simp] theorem var_h : var (c.dual.h v) = c.h (var v) := rfl

@[local simp] theorem base_jacobian_d :
    base (jacobian c.dual.d v) = jacobian c.d (base v) := rfl
@[local simp] theorem var_jacobian_d :
    var (jacobian c.dual.d v) = jacobian c.d (var v) := rfl

@[local simp] theorem base_jacobian_b :
    base (jacobian c.dual.b v) = jacobian c.b (base v) := rfl
@[local simp] theorem var_jacobian_b :
    var (jacobian c.dual.b v) = jacobian c.b (var v) := rfl

@[local simp] theorem base_km :
    base (c.dual.km v) = c.km (base v) := by simp [km]
@[local simp] theorem var_km :
    var (c.dual.km v) = jacobian c.d (c.h (var v)) := by simp [km]

@[local simp] theorem var_detRate :
    var (c.dual.detRate v) = c.linDetRate (base v) (var v) := by
  simp [detRate, linDetRate, var_adjugate]

@[local simp] theorem base_fChild :
    base (c.dual.fChild F v) = c.fChild (base F) (base v) := by simp [fChild]

theorem var_fChild :
    var (c.dual.fChild F v) = c.linChild (base F) (base v) (var F) (var v) := by
  simp only [fChild, linChild, var_pair, var_add, var_matMul, var_fst, var_parent,
    base_fst, base_parent, var_snd, base_snd, frozen_dual,
      var_km, base_km, var_jacobian_b, base_jacobian_b]
  refine Prod.ext rfl (add_add_add_comm ..)

@[local simp] theorem base_fSlip :
    base (c.dual.fSlip F v) = c.fSlip (base F) (base v) := by simp [fSlip]
@[local simp] theorem var_fSlip :
    var (c.dual.fSlip F v) =
      c.fSlip (var F) (base v) + c.fSlip (base F) (var v) := by simp [fSlip]

theorem var_fStress :
    var (c.dual.fStress F S v) =
      c.linStress (base F) (base v) (var F) (var S) (var v) := by
  have map (M : Mat3 (Tgt A)) :
      var (M.map c.dual.avg) = (var M).map c.avg := rfl
  rw [fStress, linStress, map, var_add, var_vecMulVec, odot, add_comm (vecMulVec (var _) _),
    base_fSlip, var_fSlip]

@[local simp] theorem base_gram : base (gram F) = gram (base F) := by simp [gram]

@[local simp] theorem var_gram : var (gram F) = linGram (base F) (var F) := by
  simp [gram, linGram]

@[local simp] theorem base_beta : base (beta F) = beta (base F) := by simp [beta]

@[local simp] theorem var_beta : var (beta F) = linBeta (base F) (var F) := by
  simp [beta, linBeta_eq]

@[local simp] theorem var_pack (u w : Vec (Tgt A)) (a b : Tgt A) :
    var (c.dual.pack u w a b) = c.pack (var u) (var w) (var a) (var b) := rfl

variable [Algebra ℚ A]

@[local simp] theorem var_fc (G B : Mat3 (Tgt A)) :
    var (c.dual.fc G B v) =
      c.linFc (base G) (base B) (base v) (var G) (var B) (var v) := by
  simp [linFc, fc, fcLin, fcQuad, mulVec_add, smul_add, -mulVec_mulVec]
  abel

theorem var_fRes (m : Vec (Tgt A)) (X : State (Tgt A)) (hS : base S = 0) :
    var (c.dual.fRes F S m X) =
      c.lin (base F) (base X).1 (var F) (var S) (var m) (var X) := by
  have avg (u : Vec (Tgt A)) : var (c.dual.avg ∘ u) = c.avg ∘ var u := rfl
  have prim (u : Vec (Tgt A)) : var (c.dual.prim ∘ u) = c.prim ∘ var u := rfl
  have force (M) : var (force c.dual.b M S) = force c.b (base M) (var S) :=
    var_force _ M S hS
  simp [fRes, lin, avg, prim, force]

end Cell
end DifferentialLayer
end GaugeSpace

end

end OAI.Analysis.AsymptoticField

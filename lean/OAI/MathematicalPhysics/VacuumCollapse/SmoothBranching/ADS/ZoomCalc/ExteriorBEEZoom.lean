module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.C2
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt

/-!
# Transfer of curvature

This lets us work in parallel with real and zoomed fields in the reflecting
construction. For example, `DrawsAt.spot_ricci` says that if we have an ordinary
field (in the ultrafilter) modeling a zoomed metric, then computing the
real Ricci tensor will model the zoomed Ricci tensor. It uses the general
derivative transfer theory. Only local hypotheses: the model property and
tameness on a neighborhood, and nondegeneracy of the zoomed metric at the
point. We also give the real-coordinate bridge to the manifold conventions.

Conventions:

* `DrawsAt.*_ee` for the pointwise polynomials, e.g. on families.
* `DrawsAt.spot_*` for `Spot` on zoom side and `Spot` on real side.
* `DrawsAt.*_coord` for `Spot` on zoom side and `Coord` on real side.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

noncomputable section

open Ext Ext.EE Ultra Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

@[reducible] local instance (priority := 1000) fastScalarEE (S : Type)
    [NormedField S] [NormedAlgebra ℝ S] : NormedSpace ℝ S := by infer_instance

variable [Zoom] {ι : Type} [Fintype ι]

section Fields
variable {B S : Type} [Field B] [CharZero B] [Module K B]
  [Prices B] [Arcs B] [Cart B]
  [NormedField S] [CharZero S] [NormedAlgebra ℝ S]
  [Reps B S] [RepsCart B S] [RepsOne B S] [RepsMul B S] [RepsInv B S]

omit [RepsMul B S] in
protected theorem Reads.ee_half : Reads (EE.half : B) EE.half := by
  simp only [EE.half, eq_ratCast, Rat.cast_inv, Rat.cast_ofNat]
  exact (ofNat 2).inv (by norm_num)

def readEERel (B S : Type) [Field B] [CharZero B] [Module K B]
    [Prices B] [Arcs B] [Cart B]
    [NormedField S] [CharZero S] [NormedAlgebra ℝ S]
    [Reps B S] [RepsCart B S] [RepsOne B S] [RepsMul B S] [RepsInv B S] :
    EE.Rel B (UIdx → S) where
  r _ b g := Reads b (g inferInstance)
  mono h _ := h
  add h k := h.add k
  neg h := h.neg
  mul h k := h.mul k
  zero := .zero
  one := .one
  half := .ee_half

namespace DrawsAt

section Pointwise
variable {A R : Type} [Sub A] [Prices A] [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]
  {a : A}

def drawRel (B S : Type) [Field B] [CharZero B] [Module K B]
    [Prices B] [Arcs B] [Cart B]
    [NormedField S] [CharZero S] [NormedAlgebra ℝ S]
    [Reps B S] [RepsCart B S] [RepsOne B S] [RepsMul B S] [RepsInv B S]
    (a : A) : EE.Rel (A → B) (UIdx × R → S) where
  r _ f g := DrawsAt f (fun x => g (inferInstance,x)) a
  mono h _ := h
  add h k := h.add k
  neg h := h.neg
  mul h k := h.mul k
  zero := .zero
  one := .one
  half := .const .ee_half

private def pack {X : Type} (g : Hy (R → X)) : UIdx × R → X :=
  fun x => @g x.1 x.2

private theorem finish {f : A → B} {g : UIdx × R → S}
    (h : (drawRel B S a).r 0 f g)
    {f' : A → B} (e : ∀ x, (EE.Rel.eval x).r 0 f (f' x)) :
    DrawsAt f' (fun x => g (inferInstance,x)) a := by
  rw [← show f = f' from funext e]
  exact h

private theorem r0 {f : A → B} {g : Hy (R → S)}
    (h : DrawsAt f g a) : (drawRel B S a).r 0 f (pack g) := h

private theorem rM {f : A → Matrix ι ι B} {g : Hy (R → Matrix ι ι S)}
    (h : DrawsAt f g a) :
    (drawRel B S a).mat_pi 0 (Matrix.of fun i j x => f x i j) (pack g) :=
  h.entry

private theorem rDM {f : A → ι → Matrix ι ι B} {g : Hy (R → ι → Matrix ι ι S)}
    (h : DrawsAt f g a) (i) :
    (drawRel B S a).mat_pi 0 (Matrix.of fun j k x => f x i j k) (fun x => pack g x i) :=
  (h.apply i).entry

private theorem rDDM {f : A → ι → ι → Matrix ι ι B} {g : Hy (R → ι → ι → Matrix ι ι S)}
    (h : DrawsAt f g a) (i j) :
    (drawRel B S a).mat_pi 0 (Matrix.of fun k l x => f x i j k l) (fun x => pack g x i j) :=
  ((h.apply i).apply j).entry

private theorem r1 {f : A → ι → B} {g : Hy (R → ι → S)}
    (h : DrawsAt f g a) :
    (drawRel B S a).vec_pi 0 (fun i x => f x i) (pack g) :=
  h.apply

private theorem r2 {f : A → ι → ι → B} {g : Hy (R → ι → ι → S)}
    (h : DrawsAt f g a) (i) :
    (drawRel B S a).vec_pi 0 (fun j x => f x i j) (fun x => pack g x i) :=
  (h.apply i).apply

private theorem r3 {f : A → ι → ι → ι → B} {g : Hy (R → ι → ι → ι → S)}
    (h : DrawsAt f g a) (i j k) :
    (drawRel B S a).r 0 (fun x => f x i j k) (fun x => pack g x i j k) :=
  ((h.apply i).apply j).apply k

variable {Λ μ : A → B} {ΛR μR : Hy (R → S)}
variable {g u h : A → Matrix ι ι B} {gR uR hR : Hy (R → Matrix ι ι S)}
variable {dg dh : A → ι → Matrix ι ι B} {dgR dhR : Hy (R → ι → Matrix ι ι S)}
variable {ddg ddh : A → ι → ι → Matrix ι ι B} {ddgR ddhR : Hy (R → ι → ι → Matrix ι ι S)}
variable {v : A → ι → B} {vR : Hy (R → ι → S)}
variable {dv : A → ι → ι → B} {dvR : Hy (R → ι → ι → S)}
variable {Γ : A → ι → ι → ι → B} {ΓR : Hy (R → ι → ι → ι → S)}

theorem density_ee (hΛ : DrawsAt Λ ΛR a) (hμ : DrawsAt μ μR a) (hg : DrawsAt g gR a)
    (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a) :
    DrawsAt (fun x => EE.density (Λ x) (μ x) (g x) (u x) (dg x) (ddg x))
      (fun x => EE.density (ΛR x) (μR x) (gR x) (uR x) (dgR x) (ddgR x)) a := by
  refine matrix fun i j => finish
    ((drawRel B S a).density_pi hΛ.r0 hμ.r0 hg.rM hu.rM hdg.rDM hddg.rDDM i j) fun x => ?_
  apply (EE.Rel.eval x).density (p := 0) <;> (repeat' intro) <;> rfl

theorem christ_ee (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a) :
    DrawsAt (fun x => EE.christ (u x) (dg x))
      (fun x => EE.christ (uR x) (dgR x)) a := by
  refine pi fun i => pi fun j => pi fun k => finish
    ((drawRel B S a).christ_pi hu.rM hdg.rDM i j k) fun x => ?_
  apply (EE.Rel.eval x).christ (p := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem dChrist_ee (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a) :
    DrawsAt (fun x => EE.dChrist (u x) (dg x) (ddg x))
      (fun x => EE.dChrist (uR x) (dgR x) (ddgR x)) a := by
  refine pi fun i => pi fun j => pi fun k => pi fun l => finish
    ((drawRel B S a).dChrist_pi hu.rM hdg.rDM hddg.rDDM i j k l) fun x => ?_
  apply (EE.Rel.eval x).dChrist (p := 0) <;> (repeat' intro) <;> rfl

theorem riemannUp_ee (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a) :
    DrawsAt (fun x => EE.riemannUp (u x) (dg x) (ddg x))
      (fun x => EE.riemannUp (uR x) (dgR x) (ddgR x)) a := by
  refine pi fun i => pi fun j => pi fun k => pi fun l => finish
    ((drawRel B S a).riemannUp_pi hu.rM hdg.rDM hddg.rDDM i j k l) fun x => ?_
  apply (EE.Rel.eval x).riemannUp (p := 0) <;> (repeat' intro) <;> rfl

theorem riemann_ee (hg : DrawsAt g gR a) (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a)
    (hddg : DrawsAt ddg ddgR a) :
    DrawsAt (fun x => EE.riemann (g x) (u x) (dg x) (ddg x))
      (fun x => EE.riemann (gR x) (uR x) (dgR x) (ddgR x)) a := by
  refine pi fun i => pi fun j => pi fun k => pi fun l => finish
    ((drawRel B S a).riemann_pi hg.rM hu.rM hdg.rDM hddg.rDDM i j k l) fun x => ?_
  apply (EE.Rel.eval x).riemann (p := 0) <;> (repeat' intro) <;> rfl

theorem ricci_ee (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a) :
    DrawsAt (fun x => EE.ricci (u x) (dg x) (ddg x))
      (fun x => EE.ricci (uR x) (dgR x) (ddgR x)) a := by
  refine matrix fun i j => finish
    ((drawRel B S a).ricci_pi hu.rM hdg.rDM hddg.rDDM i j) fun x => ?_
  apply (EE.Rel.eval x).ricci (p := 0) <;> (repeat' intro) <;> rfl

theorem scalar_ee (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a) :
    DrawsAt (fun x => EE.scalar (u x) (dg x) (ddg x))
      (fun x => EE.scalar (uR x) (dgR x) (ddgR x)) a := by
  refine finish ((drawRel B S a).scalar_pi hu.rM hdg.rDM hddg.rDDM) fun x => ?_
  apply (EE.Rel.eval x).scalar (p := 0) <;> (repeat' intro) <;> rfl

theorem einstein_ee (hΛ : DrawsAt Λ ΛR a) (hg : DrawsAt g gR a) (hu : DrawsAt u uR a)
    (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a) :
    DrawsAt (fun x => EE.einstein (Λ x) (g x) (u x) (dg x) (ddg x))
      (fun x => EE.einstein (ΛR x) (gR x) (uR x) (dgR x) (ddgR x)) a := by
  refine matrix fun i j => finish
    ((drawRel B S a).einstein_pi hΛ.r0 hg.rM hu.rM hdg.rDM hddg.rDDM i j) fun x => ?_
  apply (EE.Rel.eval x).einstein (p := 0) <;> (repeat' intro) <;> rfl

theorem lagr_ee (hΛ : DrawsAt Λ ΛR a) (hμ : DrawsAt μ μR a) (hu : DrawsAt u uR a)
    (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a) :
    DrawsAt (fun x => EE.lagr (Λ x) (μ x) (u x) (dg x) (ddg x))
      (fun x => EE.lagr (ΛR x) (μR x) (uR x) (dgR x) (ddgR x)) a := by
  refine finish ((drawRel B S a).lagr_pi hΛ.r0 hμ.r0 hu.rM hdg.rDM hddg.rDDM) fun x => ?_
  apply (EE.Rel.eval x).lagr (p := 0) <;> (repeat' intro) <;> rfl

theorem linChrist_ee (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a) (hh : DrawsAt h hR a)
    (hdh : DrawsAt dh dhR a) :
    DrawsAt (fun x => EE.linChrist (u x) (dg x) (h x) (dh x))
      (fun x => EE.linChrist (uR x) (dgR x) (hR x) (dhR x)) a := by
  refine pi fun i => pi fun j => pi fun k => finish
    ((drawRel B S a).linChrist_pi hu.rM hdg.rDM hh.rM hdh.rDM i j k) fun x => ?_
  apply (EE.Rel.eval x).linChrist (p := 0) <;> (repeat' intro) <;> rfl

theorem linDChrist_ee (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a)
    (hh : DrawsAt h hR a) (hdh : DrawsAt dh dhR a) (hddh : DrawsAt ddh ddhR a) :
    DrawsAt (fun x => EE.linDChrist (u x) (dg x) (ddg x) (h x) (dh x) (ddh x))
      (fun x => EE.linDChrist (uR x) (dgR x) (ddgR x) (hR x) (dhR x) (ddhR x)) a := by
  refine pi fun i => pi fun j => pi fun k => pi fun l => finish
    ((drawRel B S a).linDChrist_pi
      hu.rM hdg.rDM hddg.rDDM hh.rM hdh.rDM hddh.rDDM i j k l) fun x => ?_
  apply (EE.Rel.eval x).linDChrist (p := 0) <;> (repeat' intro) <;> rfl

theorem linRiemannUp_ee (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a)
    (hddg : DrawsAt ddg ddgR a) (hh : DrawsAt h hR a) (hdh : DrawsAt dh dhR a)
    (hddh : DrawsAt ddh ddhR a) :
    DrawsAt (fun x => EE.linRiemannUp (u x) (dg x) (ddg x) (h x) (dh x) (ddh x))
      (fun x => EE.linRiemannUp (uR x) (dgR x) (ddgR x) (hR x) (dhR x) (ddhR x)) a := by
  refine pi fun i => pi fun j => pi fun k => pi fun l => finish
    ((drawRel B S a).linRiemannUp_pi
      hu.rM hdg.rDM hddg.rDDM hh.rM hdh.rDM hddh.rDDM i j k l) fun x => ?_
  apply (EE.Rel.eval x).linRiemannUp (p := 0) <;> (repeat' intro) <;> rfl

theorem linRicci_ee (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a)
    (hh : DrawsAt h hR a) (hdh : DrawsAt dh dhR a) (hddh : DrawsAt ddh ddhR a) :
    DrawsAt (fun x => EE.linRicci (u x) (dg x) (ddg x) (h x) (dh x) (ddh x))
      (fun x => EE.linRicci (uR x) (dgR x) (ddgR x) (hR x) (dhR x) (ddhR x)) a := by
  refine matrix fun i j => finish
    ((drawRel B S a).linRicci_pi hu.rM hdg.rDM hddg.rDDM hh.rM hdh.rDM hddh.rDDM i j) fun x => ?_
  apply (EE.Rel.eval x).linRicci (p := 0) <;> (repeat' intro) <;> rfl

theorem linScalar_ee (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a)
    (hh : DrawsAt h hR a) (hdh : DrawsAt dh dhR a) (hddh : DrawsAt ddh ddhR a) :
    DrawsAt (fun x => EE.linScalar (u x) (dg x) (ddg x) (h x) (dh x) (ddh x))
      (fun x => EE.linScalar (uR x) (dgR x) (ddgR x) (hR x) (dhR x) (ddhR x)) a := by
  refine finish
    ((drawRel B S a).linScalar_pi hu.rM hdg.rDM hddg.rDDM hh.rM hdh.rDM hddh.rDDM) fun x => ?_
  apply (EE.Rel.eval x).linScalar (p := 0) <;> (repeat' intro) <;> rfl

theorem linEinstein_ee (hΛ : DrawsAt Λ ΛR a) (hg : DrawsAt g gR a) (hu : DrawsAt u uR a)
    (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a) (hh : DrawsAt h hR a)
    (hdh : DrawsAt dh dhR a) (hddh : DrawsAt ddh ddhR a) :
    DrawsAt (fun x => EE.linEinstein (Λ x) (g x) (u x) (dg x) (ddg x) (h x) (dh x) (ddh x))
      (fun x => EE.linEinstein (ΛR x) (gR x) (uR x) (dgR x) (ddgR x) (hR x) (dhR x) (ddhR x)) a := by
  refine matrix fun i j => finish
    ((drawRel B S a).linEinstein_pi
      hΛ.r0 hg.rM hu.rM hdg.rDM hddg.rDDM hh.rM hdh.rDM hddh.rDDM i j) fun x => ?_
  apply (EE.Rel.eval x).linEinstein (p := 0) <;> (repeat' intro) <;> rfl

theorem linDensity_ee (hΛ : DrawsAt Λ ΛR a) (hμ : DrawsAt μ μR a) (hg : DrawsAt g gR a)
    (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a)
    (hh : DrawsAt h hR a) (hdh : DrawsAt dh dhR a) (hddh : DrawsAt ddh ddhR a) :
    DrawsAt (fun x => EE.linDensity (Λ x) (μ x) (g x) (u x) (dg x) (ddg x) (h x) (dh x) (ddh x))
      (fun x => EE.linDensity (ΛR x) (μR x) (gR x) (uR x) (dgR x) (ddgR x) (hR x) (dhR x) (ddhR x)) a := by
  refine matrix fun i j => finish
    ((drawRel B S a).linDensity_pi
      hΛ.r0 hμ.r0 hg.rM hu.rM hdg.rDM hddg.rDDM hh.rM hdh.rDM hddh.rDDM i j) fun x => ?_
  apply (EE.Rel.eval x).linDensity (p := 0) <;> (repeat' intro) <;> rfl

theorem linLagr_ee (hΛ : DrawsAt Λ ΛR a) (hμ : DrawsAt μ μR a) (hu : DrawsAt u uR a)
    (hdg : DrawsAt dg dgR a) (hddg : DrawsAt ddg ddgR a) (hh : DrawsAt h hR a)
    (hdh : DrawsAt dh dhR a) (hddh : DrawsAt ddh ddhR a) :
    DrawsAt (fun x => EE.linLagr (Λ x) (μ x) (u x) (dg x) (ddg x) (h x) (dh x) (ddh x))
      (fun x => EE.linLagr (ΛR x) (μR x) (uR x) (dgR x) (ddgR x) (hR x) (dhR x) (ddhR x)) a := by
  refine finish
    ((drawRel B S a).linLagr_pi
      hΛ.r0 hμ.r0 hu.rM hdg.rDM hddg.rDDM hh.rM hdh.rDM hddh.rDDM) fun x => ?_
  apply (EE.Rel.eval x).linLagr (p := 0) <;> (repeat' intro) <;> rfl

theorem boundary_ee (hμ : DrawsAt μ μR a) (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a)
    (hh : DrawsAt h hR a) (hdh : DrawsAt dh dhR a) :
    DrawsAt (fun x => EE.boundary (μ x) (u x) (dg x) (h x) (dh x))
      (fun x => EE.boundary (μR x) (uR x) (dgR x) (hR x) (dhR x)) a := by
  refine pi fun i => finish
    ((drawRel B S a).boundary_pi hμ.r0 hu.rM hdg.rDM hh.rM hdh.rDM i) fun x => ?_
  apply (EE.Rel.eval x).boundary (p := 0) <;> (repeat' intro) <;> rfl

theorem nabla_ee (hΓ : DrawsAt Γ ΓR a) (hh : DrawsAt h hR a) (hdh : DrawsAt dh dhR a) :
    DrawsAt (fun x => EE.nabla (Γ x) (h x) (dh x))
      (fun x => EE.nabla (ΓR x) (hR x) (dhR x)) a := by
  refine pi fun i => matrix fun j k => finish
    ((drawRel B S a).nabla_pi hΓ.r3 hh.rM hdh.rDM i j k) fun x => ?_
  apply (EE.Rel.eval x).nabla (p := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem nablaCov_ee (hΓ : DrawsAt Γ ΓR a) (hv : DrawsAt v vR a) (hdv : DrawsAt dv dvR a) :
    DrawsAt (fun x => EE.nablaCov (Γ x) (v x) (dv x))
      (fun x => EE.nablaCov (ΓR x) (vR x) (dvR x)) a := by
  refine pi fun i => pi fun j => finish
    ((drawRel B S a).nablaCov_pi hΓ.r3 hv.r1 hdv.r2 i j) fun x => ?_
  apply (EE.Rel.eval x).nablaCov (p := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem nablaVec_ee (hΓ : DrawsAt Γ ΓR a) (hv : DrawsAt v vR a) (hdv : DrawsAt dv dvR a) :
    DrawsAt (fun x => EE.nablaVec (Γ x) (v x) (dv x))
      (fun x => EE.nablaVec (ΓR x) (vR x) (dvR x)) a := by
  refine pi fun i => pi fun j => finish
    ((drawRel B S a).nablaVec_pi hΓ.r3 hv.r1 hdv.r2 i j) fun x => ?_
  apply (EE.Rel.eval x).nablaVec (p := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem divCov_ee (hu : DrawsAt u uR a) (hΓ : DrawsAt Γ ΓR a) (hh : DrawsAt h hR a)
    (hdh : DrawsAt dh dhR a) :
    DrawsAt (fun x => EE.divCov (u x) (Γ x) (h x) (dh x))
      (fun x => EE.divCov (uR x) (ΓR x) (hR x) (dhR x)) a := by
  refine pi fun i => finish ((drawRel B S a).divCov_pi hu.rM hΓ.r3 hh.rM hdh.rDM i) fun x => ?_
  apply (EE.Rel.eval x).divCov (p := 0) (r := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem divDen_ee (hΓ : DrawsAt Γ ΓR a) (hh : DrawsAt h hR a) (hdh : DrawsAt dh dhR a) :
    DrawsAt (fun x => EE.divDen (Γ x) (h x) (dh x))
      (fun x => EE.divDen (ΓR x) (hR x) (dhR x)) a := by
  refine pi fun i => finish ((drawRel B S a).divDen_pi hΓ.r3 hh.rM hdh.rDM i) fun x => ?_
  apply (EE.Rel.eval x).divDen (p := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem lieCov_ee (hv : DrawsAt v vR a) (hdv : DrawsAt dv dvR a) (hh : DrawsAt h hR a)
    (hdh : DrawsAt dh dhR a) :
    DrawsAt (fun x => EE.lieCov (v x) (dv x) (h x) (dh x))
      (fun x => EE.lieCov (vR x) (dvR x) (hR x) (dhR x)) a := by
  refine matrix fun i j => finish
    ((drawRel B S a).lieCov_pi hv.r1 hdv.r2 hh.rM hdh.rDM i j) fun x => ?_
  apply (EE.Rel.eval x).lieCov (p := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem lieDen_ee (hv : DrawsAt v vR a) (hdv : DrawsAt dv dvR a) (hh : DrawsAt h hR a)
    (hdh : DrawsAt dh dhR a) :
    DrawsAt (fun x => EE.lieDen (v x) (dv x) (h x) (dh x))
      (fun x => EE.lieDen (vR x) (dvR x) (hR x) (dhR x)) a := by
  refine matrix fun i j => finish
    ((drawRel B S a).lieDen_pi hv.r1 hdv.r2 hh.rM hdh.rDM i j) fun x => ?_
  apply (EE.Rel.eval x).lieDen (p := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem linRiemann_ee (hg : DrawsAt g gR a) (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a)
    (hddg : DrawsAt ddg ddgR a) (hh : DrawsAt h hR a) (hdh : DrawsAt dh dhR a)
    (hddh : DrawsAt ddh ddhR a) :
    DrawsAt (fun x => EE.linRiemann (g x) (u x) (dg x) (ddg x) (h x) (dh x) (ddh x))
      (fun x => EE.linRiemann (gR x) (uR x) (dgR x) (ddgR x) (hR x) (dhR x) (ddhR x)) a := by
  refine pi fun i => pi fun j => pi fun k => pi fun l => finish
    ((drawRel B S a).linRiemann_pi
      hg.rM hu.rM hdg.rDM hddg.rDDM hh.rM hdh.rDM hddh.rDDM i j k l) fun x => ?_
  apply (EE.Rel.eval x).linRiemann (p := 0) <;> (repeat' intro) <;> rfl

theorem pair_ee (hg : DrawsAt g gR a) (hh : DrawsAt h hR a) :
    DrawsAt (fun x => EE.pair (g x) (h x))
      (fun x => EE.pair (gR x) (hR x)) a := by
  refine finish ((drawRel B S a).pair_pi hg.rM hh.rM) fun x => ?_
  apply (EE.Rel.eval x).pair (p := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem raise_ee (hu : DrawsAt u uR a) (hh : DrawsAt h hR a) :
    DrawsAt (fun x => EE.raise (u x) (h x))
      (fun x => EE.raise (uR x) (hR x)) a := by
  refine matrix fun i j => finish ((drawRel B S a).raise_pi hu.rM hh.rM i j) fun x => ?_
  apply (EE.Rel.eval x).raise (p := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem rev_ee (hg : DrawsAt g gR a) (hu : DrawsAt u uR a) (hh : DrawsAt h hR a) :
    DrawsAt (fun x => EE.rev (g x) (u x) (h x))
      (fun x => EE.rev (gR x) (uR x) (hR x)) a := by
  refine matrix fun i j => finish ((drawRel B S a).rev_pi hg.rM hu.rM hh.rM i j) fun x => ?_
  apply (EE.Rel.eval x).rev (p := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem linInv_ee (hu : DrawsAt u uR a) (hh : DrawsAt h hR a) :
    DrawsAt (fun x => EE.linInv (u x) (h x))
      (fun x => EE.linInv (uR x) (hR x)) a := by
  refine matrix fun i j => finish ((drawRel B S a).linInv_pi hu.rM hh.rM i j) fun x => ?_
  apply (EE.Rel.eval x).linInv (p := 0) (q := 0) <;> (repeat' intro) <;> rfl

theorem linVol_ee (hμ : DrawsAt μ μR a) (hu : DrawsAt u uR a) (hh : DrawsAt h hR a) :
    DrawsAt (fun x => EE.linVol (μ x) (u x) (h x))
      (fun x => EE.linVol (μR x) (uR x) (hR x)) a := by
  refine finish ((drawRel B S a).linVol_pi hμ.r0 hu.rM hh.rM) fun x => ?_
  apply (EE.Rel.eval x).linVol (p := 0) <;> (repeat' intro) <;> rfl

theorem twelfths : (drawRel B S a).Twelfths := by
  change DrawsAt (fun _ => algebraMap ℚ B 12⁻¹) (fun _ => algebraMap ℚ S 12⁻¹) a
  simp only [eq_ratCast, Rat.cast_inv, Rat.cast_ofNat]
  exact .const ((Reads.ofNat 12).inv (by norm_num))

theorem schouten_ee (hg : DrawsAt g gR a) (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a)
    (hddg : DrawsAt ddg ddgR a) :
    DrawsAt (fun x => EE.schouten (g x) (u x) (dg x) (ddg x))
      (fun x => EE.schouten (gR x) (uR x) (dgR x) (ddgR x)) a := by
  refine matrix fun i j => finish
    ((drawRel B S a).schouten_pi twelfths hg.rM hu.rM hdg.rDM hddg.rDDM i j) fun x => ?_
  apply (EE.Rel.eval x).schouten (p := 0) (EE.Rel.twelfths_eval x)
     <;> (repeat' intro) <;> rfl

theorem linSchouten_ee (hg : DrawsAt g gR a) (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a)
    (hddg : DrawsAt ddg ddgR a) (hh : DrawsAt h hR a) (hdh : DrawsAt dh dhR a)
    (hddh : DrawsAt ddh ddhR a) :
    DrawsAt (fun x => EE.linSchouten (g x) (u x) (dg x) (ddg x) (h x) (dh x) (ddh x))
      (fun x => EE.linSchouten (gR x) (uR x) (dgR x) (ddgR x) (hR x) (dhR x) (ddhR x)) a := by
  refine matrix fun i j => finish
    ((drawRel B S a).linSchouten_pi twelfths
      hg.rM hu.rM hdg.rDM hddg.rDDM hh.rM hdh.rDM hddh.rDDM i j) fun x => ?_
  apply (EE.Rel.eval x).linSchouten (p := 0) (EE.Rel.twelfths_eval x)
     <;> (repeat' intro) <;> rfl

theorem weyl_ee (hg : DrawsAt g gR a) (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a)
    (hddg : DrawsAt ddg ddgR a) :
    DrawsAt (fun x => EE.weyl (g x) (u x) (dg x) (ddg x))
      (fun x => EE.weyl (gR x) (uR x) (dgR x) (ddgR x)) a := by
  refine pi fun i => pi fun j => pi fun k => pi fun l => finish
    ((drawRel B S a).weyl_pi twelfths hg.rM hu.rM hdg.rDM hddg.rDDM i j k l) fun x => ?_
  apply (EE.Rel.eval x).weyl (p := 0) (EE.Rel.twelfths_eval x)
     <;> (repeat' intro) <;> rfl

theorem linWeyl_ee (hg : DrawsAt g gR a) (hu : DrawsAt u uR a) (hdg : DrawsAt dg dgR a)
    (hddg : DrawsAt ddg ddgR a) (hh : DrawsAt h hR a) (hdh : DrawsAt dh dhR a)
    (hddh : DrawsAt ddh ddhR a) :
    DrawsAt (fun x => EE.linWeyl (g x) (u x) (dg x) (ddg x) (h x) (dh x) (ddh x))
      (fun x => EE.linWeyl (gR x) (uR x) (dgR x) (ddgR x) (hR x) (dhR x) (ddhR x)) a := by
  refine pi fun i => pi fun j => pi fun k => pi fun l => finish
    ((drawRel B S a).linWeyl_pi twelfths
      hg.rM hu.rM hdg.rDM hddg.rDDM hh.rM hdh.rDM hddh.rDDM i j k l) fun x => ?_
  apply (EE.Rel.eval x).linWeyl (p := 0) (EE.Rel.twelfths_eval x)
     <;> (repeat' intro) <;> rfl

end Pointwise

end DrawsAt
end Fields

/-! ## Differential operators -/

namespace DrawsAt

variable [TransferTheory] [DecidableEq ι] {a : ι → K}

section Partials
variable {κ α : Type} [Fintype κ] [Fintype α]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]

theorem spot_D {f : (ι → K) → B} {fR : Hy ((ι → ℝ) → S)}
    (hf : DrawsAt f fR a) (i : ι) :
    DrawsAt (Cal.D i f) (Cal.D i fR) a :=
  hf.pd i

theorem spot_dv {v : (ι → K) → κ → B} {vR : Hy ((ι → ℝ) → κ → S)}
    (hv : DrawsAt v vR a) :
    DrawsAt (Spot.dv v) (Spot.dv vR) a :=
  pi fun i => pi fun j => (hv.apply j).spot_D i

theorem spot_calJac {f : (ι → K) → κ → K} {fR : Hy ((ι → ℝ) → κ → ℝ)}
    (hf : DrawsAt f fR a) :
    DrawsAt (Cal.Jac f) (Cal.Jac fR) a :=
  matrix fun i j => (hf.apply i).spot_D j

variable {g : (ι → K) → Matrix κ α B} {gR : Hy ((ι → ℝ) → Matrix κ α S)}

theorem spot_dm (hg : DrawsAt g gR a) :
    DrawsAt (Spot.dm g) (Spot.dm gR) a :=
  pi fun i => matrix fun j k => (hg.entry j k).spot_D i

theorem spot_ddm (hg : DrawsAt g gR a) :
    DrawsAt (Spot.ddm g) (Spot.ddm gR) a :=
  pi fun i => pi fun j => ((hg.spot_dm.apply j).spot_dm).apply i

end Partials

section Curvature

variable {B S : Type} [Field B] [CharZero B] [Module K B]
  [Prices B] [Arcs B] [Cart B]
  [NormedField S] [CharZero S] [NormedAlgebra ℝ S]
  [Reps B S] [RepsCart B S] [RepsOne B S] [RepsMul B S] [RepsInv B S]
variable {Λ : B} {ΛR : Hy S}
variable {μ : (ι → K) → B} {μR : Hy ((ι → ℝ) → S)}
variable {g h : (ι → K) → Matrix ι ι B} {gR hR : Hy ((ι → ℝ) → Matrix ι ι S)}
variable {v : (ι → K) → ι → B} {vR : Hy ((ι → ℝ) → ι → S)}

theorem spot_christ (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) :
    DrawsAt (Spot.christ g) (Spot.christ gR) a :=
  christ_ee (hg.matrix_inv hn) hg.spot_dm

theorem spot_dChrist (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) :
    DrawsAt (Spot.dChrist g) (Spot.dChrist gR) a :=
  dChrist_ee (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm

theorem spot_riemannUp (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) :
    DrawsAt (Spot.riemannUp g) (Spot.riemannUp gR) a :=
  riemannUp_ee (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm

theorem spot_riemann (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) :
    DrawsAt (Spot.riemann g) (Spot.riemann gR) a :=
  riemann_ee hg (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm

theorem spot_ricci (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) :
    DrawsAt (Spot.ricci g) (Spot.ricci gR) a :=
  ricci_ee (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm

theorem spot_scalar (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) :
    DrawsAt (Spot.scalar g) (Spot.scalar gR) a :=
  scalar_ee (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm

theorem spot_einstein (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hΛ : Reads Λ ΛR) :
    DrawsAt (Spot.einstein Λ g) (Spot.einstein ΛR gR) a :=
  einstein_ee (.const hΛ) hg (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm

theorem spot_density (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hΛ : Reads Λ ΛR)
    (hμ : DrawsAt μ μR a) :
    DrawsAt (Spot.density Λ μ g) (Spot.density ΛR μR gR) a :=
  density_ee (.const hΛ) hμ hg (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm

theorem spot_lagr (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hΛ : Reads Λ ΛR) (hμ : DrawsAt μ μR a) :
    DrawsAt (Spot.lagr Λ μ g) (Spot.lagr ΛR μR gR) a :=
  lagr_ee (.const hΛ) hμ (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm

theorem spot_linChrist (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.linChrist g h) (Spot.linChrist gR hR) a :=
  linChrist_ee (hg.matrix_inv hn) hg.spot_dm hh hh.spot_dm

theorem spot_linDChrist (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.linDChrist g h) (Spot.linDChrist gR hR) a :=
  linDChrist_ee (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm hh hh.spot_dm hh.spot_ddm

theorem spot_linRiemannUp (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.linRiemannUp g h) (Spot.linRiemannUp gR hR) a :=
  linRiemannUp_ee (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm hh hh.spot_dm hh.spot_ddm

theorem spot_linRicci (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.linRicci g h) (Spot.linRicci gR hR) a :=
  linRicci_ee (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm hh hh.spot_dm hh.spot_ddm

theorem spot_linScalar (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.linScalar g h) (Spot.linScalar gR hR) a :=
  linScalar_ee (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm hh hh.spot_dm hh.spot_ddm

theorem spot_linEinstein (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hΛ : Reads Λ ΛR)
    (hh : DrawsAt h hR a) :
    DrawsAt (Spot.linEinstein Λ g h) (Spot.linEinstein ΛR gR hR) a :=
  linEinstein_ee (.const hΛ) hg (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm hh hh.spot_dm hh.spot_ddm

theorem spot_linDensity (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hΛ : Reads Λ ΛR)
    (hμ : DrawsAt μ μR a) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.linDensity Λ μ g h) (Spot.linDensity ΛR μR gR hR) a :=
  linDensity_ee (.const hΛ) hμ hg (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm hh hh.spot_dm hh.spot_ddm

theorem spot_linLagr (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hΛ : Reads Λ ΛR)
    (hμ : DrawsAt μ μR a) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.linLagr Λ μ g h) (Spot.linLagr ΛR μR gR hR) a :=
  linLagr_ee (.const hΛ) hμ (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm hh hh.spot_dm hh.spot_ddm

theorem spot_boundary (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hμ : DrawsAt μ μR a)
    (hh : DrawsAt h hR a) :
    DrawsAt (Spot.boundary μ g h) (Spot.boundary μR gR hR) a :=
  boundary_ee hμ (hg.matrix_inv hn) hg.spot_dm hh hh.spot_dm

theorem spot_nabla (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.nabla g h) (Spot.nabla gR hR) a :=
  nabla_ee (hg.spot_christ hn) hh hh.spot_dm

theorem spot_nablaCov (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hv : DrawsAt v vR a) :
    DrawsAt (Spot.nablaCov g v) (Spot.nablaCov gR vR) a :=
  nablaCov_ee (hg.spot_christ hn) hv hv.spot_dv

theorem spot_nablaVec (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hv : DrawsAt v vR a) :
    DrawsAt (Spot.nablaVec g v) (Spot.nablaVec gR vR) a :=
  nablaVec_ee (hg.spot_christ hn) hv hv.spot_dv

theorem spot_divCov (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.divCov g h) (Spot.divCov gR hR) a :=
  divCov_ee (hg.matrix_inv hn) (hg.spot_christ hn) hh hh.spot_dm

theorem spot_divDen (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.divDen g h) (Spot.divDen gR hR) a :=
  divDen_ee (hg.spot_christ hn) hh hh.spot_dm

theorem spot_lieCov (hv : DrawsAt v vR a) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.lieCov v h) (Spot.lieCov vR hR) a :=
  lieCov_ee hv hv.spot_dv hh hh.spot_dm

theorem spot_lieDen (hv : DrawsAt v vR a) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.lieDen v h) (Spot.lieDen vR hR) a :=
  lieDen_ee hv hv.spot_dv hh hh.spot_dm

theorem spot_linRiemann (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.linRiemann g h) (Spot.linRiemann gR hR) a :=
  linRiemann_ee hg (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm hh hh.spot_dm hh.spot_ddm

theorem spot_schouten (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) :
    DrawsAt (Spot.schouten g) (Spot.schouten gR) a :=
  schouten_ee hg (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm

theorem spot_linSchouten (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.linSchouten g h) (Spot.linSchouten gR hR) a :=
  linSchouten_ee hg (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm hh hh.spot_dm hh.spot_ddm

theorem spot_weyl (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) :
    DrawsAt (Spot.weyl g) (Spot.weyl gR) a :=
  weyl_ee hg (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm

theorem spot_linWeyl (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) (hh : DrawsAt h hR a) :
    DrawsAt (Spot.linWeyl g h) (Spot.linWeyl gR hR) a :=
  linWeyl_ee hg (hg.matrix_inv hn) hg.spot_dm hg.spot_ddm hh hh.spot_dm hh.spot_ddm

end Curvature

theorem spot_pull {f : (ι → K) → ι → K} {fR : Hy ((ι → ℝ) → ι → ℝ)}
    {g : (ι → K) → Matrix ι ι K} {gR : Hy ((ι → ℝ) → Matrix ι ι ℝ)}
    (hf : DrawsAt f fR a) (hg : DrawsAt g gR (f a)) :
    DrawsAt (Spot.pull f g) (Spot.pull fR gR) a :=
  (hf.spot_calJac.transpose.matrix_mul (hg.comp hf)).matrix_mul hf.spot_calJac

omit [TransferTheory]

theorem spot_rt {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
    {a : A} {f : A → K} {fR : Hy (R → ℝ)}
    (hf : DrawsAt f fR a) (hn : f a ≠ 0) :
    DrawsAt (fun x => Cal.rt (f x)) (fun x => Cal.rt (fR x)) a := by
  refine sqrt (f := fun x => |f x|) (g := fun x => |fR x|) ?_ (abs_pos.mpr hn)
  simpa only [K.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] using
    (hf.pow 2).sqrt (sq_pos_of_ne_zero hn)

theorem spot_vol {g : (ι → K) → Matrix ι ι K} {gR : Hy ((ι → ℝ) → Matrix ι ι ℝ)}
    (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0) :
    DrawsAt (Spot.vol g) (Spot.vol gR) a :=
  hg.det.spot_rt hn

theorem spot_csqrt {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
    {a : A} {f : A → KC} {fR : Hy (R → ℂ)}
    (hf : DrawsAt f fR a) (hp : 0 < (f a).re) :
    DrawsAt (fun x => (f x).sqrt) (fun x => Render.csqrt (fR x)) a := by
  have hn : DrawsAt (fun x => (f x).abs) (fun x => ‖fR x‖) a := by
    have hs : DrawsAt (fun x => (f x).normSq) (fun x => Complex.normSq (fR x)) a := by
      simp only [KC.normSq_apply, Complex.normSq_apply, sq]
      exact (hf.re.mul hf.re).add (hf.im.mul hf.im)
    simpa only [KC.abs, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
      hs.sqrt (by rw [KC.normSq_apply]; positivity)
  have hr : DrawsAt (fun x => (f x).sqrt.re) (fun x => (Render.csqrt (fR x)).re) a := by
    simp only [KC.sqrt_re]
    exact ((hn.add hf.re).div (.const (.ofNat 2)) two_ne_zero).sqrt
      (half_pos (add_pos_of_nonneg_of_pos (KC.abs_nonneg _) hp))
  apply of_re_im hr
  rw [show (fun x => (f x).sqrt.im) =
    fun x => (f x).im / (2 * (f x).sqrt.re) from funext fun _ => KC.sqrt_im _]
  exact hf.im.div ((const (.ofNat 2)).mul hr)
    (mul_ne_zero two_ne_zero (KC.sqrt_re_pos hp).ne')

end DrawsAt

/-! ## Real manifold conventions -/

namespace DrawsAt

section
variable {A B R S : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]
  {a : A} {x : Hy R} {f : A → B} {g : Hy (R → S)}

private theorem c2 (h : DrawsAt f g a) (hx : Reads a x) :
    Ev (ContDiffAt ℝ 2 g x) :=
  (allJetAt_iff.mp (h.jet hx) 2).1

private theorem c1 (h : DrawsAt f g a) (hx : Reads a x) :
    Ev (ContDiffAt ℝ 1 g x) :=
  (allJetAt_iff.mp (h.jet hx) 1).1
end

variable [TransferTheory]

section
variable [DecidableEq ι] {a : ι → K} {κ : Type} [Fintype κ]
  {f : (ι → K) → κ → K} {fR : Hy ((ι → ℝ) → κ → ℝ)}

theorem jac_coord (hf : DrawsAt f fR a) :
    DrawsAt (Cal.Jac f) (jacmat fR) a :=
  hf.spot_calJac.congr_raw fun _ hx =>
    (hf.c1 hx).mono fun hy => (Spot.Jac_real' hy).symm

end

variable {n : ℕ} {a : Fin n → K}
  {g h : (Fin n → K) → Matrix (Fin n) (Fin n) K}
  {gR hR : Hy (V n → Mat n n)}
  {x : Hy (V n)}

theorem pull_coord {f : (Fin n → K) → Fin n → K} {fR : Hy (V n → V n)}
    (hf : DrawsAt f fR a) (hg : DrawsAt g gR (f a)) :
    DrawsAt (Spot.pull f g) (Coord.pullback fR gR) a :=
  (hf.spot_pull hg).congr_raw fun _ hx =>
    (hf.c1 hx).mono fun hy => (Spot.pull_real' hy _).symm

variable (hg : DrawsAt g gR a) (hn : (g a).det ≠ 0)
include hg hn

omit [TransferTheory] in
private theorem ev_c2 (hx : Reads a x) :
    Ev (ContDiffAt ℝ 2 gR x ∧ (gR x).det ≠ 0) :=
  (hg.c2 hx).and (ev_not.mpr fun e => hn ((hg.det.reads hx).eq .zero e))

theorem christ_coord : DrawsAt (Spot.christ g) (Coord.christ gR) a :=
  (hg.spot_christ hn).congr_raw fun _ hx =>
    (hg.c1 hx).mono fun hy => (Spot.christ_real' hy).symm

theorem divCov_coord (hh : DrawsAt h hR a) :
    DrawsAt (Spot.divCov g h) (Coord.div gR hR) a :=
  (hg.spot_divCov hn hh).congr_raw fun _ hx =>
    ((hg.c1 hx).and (hh.c1 hx)).mono fun hy => (Spot.divCov_real' hy.1 hy.2).symm

theorem riemannUp_coord : DrawsAt (Spot.riemannUp g) (Coord.riemannUp gR) a :=
  (hg.spot_riemannUp hn).congr_raw fun _ hx =>
    (hg.ev_c2 hn hx).mono fun hy => (Spot.riemannUp_real' hy.1 hy.2).symm

theorem riemann_coord : DrawsAt (Spot.riemann g) (Coord.riemann gR) a :=
  (hg.spot_riemann hn).congr_raw fun _ hx =>
    (hg.ev_c2 hn hx).mono fun hy => (Spot.riemann_real' hy.1 hy.2).symm

theorem ricci_coord : DrawsAt (Spot.ricci g) (Coord.ricci gR) a :=
  (hg.spot_ricci hn).congr_raw fun _ hx =>
    (hg.ev_c2 hn hx).mono fun hy => (Spot.ricci_real' hy.1 hy.2).symm

theorem scalar_coord : DrawsAt (Spot.scalar g) (Coord.scalar gR) a :=
  (hg.spot_scalar hn).congr_raw fun _ hx =>
    (hg.ev_c2 hn hx).mono fun hy => (Spot.scalar_real' hy.1 hy.2).symm

theorem einstein_coord : DrawsAt (Spot.einstein 0 g) (Coord.einstein gR) a :=
  (hg.spot_einstein hn .zero).congr_raw fun _ hx =>
    (hg.ev_c2 hn hx).mono fun hy => by
      rw [Spot.einstein_real' hy.1 hy.2, zero_smul, add_zero]

end DrawsAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

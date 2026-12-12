/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Algebra.Group.Defs
Copyright (c) 2014 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura, Simon Hudon, Mario Carneiro
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Boundary
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Cover

/-!
# The extended bundle

Discontinuous trivialization (cf. `OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Frames`).
Fiber at each point is just the original vector space. "Marking" uses
the original local system and is only defined on the interior. It acts
on the left; a gauge matrix takes trivialized coordinates to flat ones.
At each point we fix one good frame in marking, setting that as reference
at that point on the interior; we also use the same frame as reference
for extending values to boundary points. Thus the chosen frame gives a
local holomorphic frame taking value the identity there.

The chosen frames are adapted to the Hodge filtration; this will make the
FlagLine line bundles easy to work with.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec

section
variable {n : Type} [Fintype n] [DecidableEq n] {a : Mat n}

lemma mir (h : IsUnit a) (b : Mat n) : a * (a⁻¹ * b) = b := by
  rw [← mul_assoc, mat_mul_inv h, one_mul]

lemma imr (h : IsUnit a) (b : Mat n) : a⁻¹ * (a * b) = b := by
  rw [← mul_assoc, mat_inv_mul h, one_mul]

lemma miv (h : IsUnit a) (v) : a *ᵥ a⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec,mat_mul_inv h,one_mulVec]

lemma imv (h : IsUnit a) (v) : a⁻¹ *ᵥ a *ᵥ v = v := by
  rw [mulVec_mulVec,mat_inv_mul h,one_mulVec]
end

open AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}

def anchor (C : SNCModel V) (x : C.T) : s.D → Mat s.n :=
  (C.adaptedFrame x).choose

section
variable (C)

lemma anchor_spec (x) : C.AdaptedBoundaryFrame (C.anchor x) x := (C.adaptedFrame x).choose_spec

lemma boundaryFrame_anchor (x) : C.BoundaryFrame (C.anchor x) x := (C.anchor_spec x).toBoundaryFrame

/-- Marking of the fiber over an interior point. -/
def gauge (d : s.D) := C.anchor (C.p d) d

lemma gauge_unit (d) : IsUnit (C.gauge d) := C.self_above (C.boundaryFrame_anchor _).unit

lemma gauge_smul {g} (hg : g ∈ V.Γ) (d) :
    C.gauge (g • d) = s.r g * C.gauge d := by
  rw [gauge,C.p_smul hg]
  exact C.self_above (C.boundaryFrame_anchor _).eqvt g hg

lemma gauge_push (d) : push (C.gauge d) (s.F s.o) = s.F d :=
  C.self_above (C.anchor_spec _).lit

def mark (e : C.T → Mat s.n) (d : s.D) := C.gauge d * e (C.p d)

lemma mark_smul (e) {g} (hg : g ∈ V.Γ) (d) : C.mark e (g • d) = s.r g * C.mark e d := by
  rw [mark, C.p_smul hg, C.gauge_smul hg, mul_assoc, mark]

lemma mark_mul (e f : C.T → Mat s.n) (d) :
    C.mark (fun y => e y * f y) d = C.mark e d * f (C.p d) :=
  (mul_assoc ..).symm

/-- Local holomorphic frame. -/
structure Frame (e : C.T → Mat s.n) (x : C.T) : Prop where
  boundaryFrame : C.BoundaryFrame (C.mark e) x
  endpt : ∀ᶠ y in 𝓝 x, Tendsto (fun d => (C.anchor y d)⁻¹ * C.mark e d) (C.above y) (𝓝 (e y))

def frameChange (e : s.D → Mat s.n) (x : C.T) :=
  C.extendValue (fun d => (C.anchor x d)⁻¹ * e d) x

/-- Standard frame at x, taking value 1 there. -/
def origin (x : C.T) := C.frameChange (C.anchor x)

end

namespace BoundaryFrame

variable {e f : s.D → Mat s.n}

lemma ratio (he : C.BoundaryFrame e x) (hf : C.BoundaryFrame f x) :
    C.Covered (fun d => (e d)⁻¹ * f d) x := by
  apply covered_of_soft
  · filter_upwards [he.hol,he.unit,hf.hol] with _ a u b
    exact (a.lit_matInv u).lit_matmul b
  · exact he.soft_inv.mul hf.soft
  · filter_upwards [he.eqvt,hf.eqvt] with d a b g hg
    rw [a g hg, b g hg, Matrix.mul_inv_rev, mul_assoc, imr (s.runit _)]

lemma mark_frameChange (he : C.BoundaryFrame e x) : C.mark (C.frameChange e) =ᶠ[C.above x] e := by
  filter_upwards [(C.tendsto_above x).eventually he.eventually] with d hd
  have h : C.frameChange e (C.p d) = (C.gauge d)⁻¹ * e d :=
    ((C.boundaryFrame_anchor _).ratio hd).value
  rw [mark,h,mir (C.gauge_unit d)]

lemma frame (he : C.BoundaryFrame e x) : C.Frame (C.frameChange e) x := by
  refine ⟨he.congr he.mark_frameChange.symm,?_⟩
  filter_upwards [he.eventually] with y hy
  exact ((C.boundaryFrame_anchor y).ratio hy).tendsto.congr' (by
    filter_upwards [hy.mark_frameChange] with d hd
    rw [hd])

end BoundaryFrame

lemma frame_origin (C : SNCModel V) (x) : C.Frame (C.origin x) x :=
  (C.boundaryFrame_anchor x).frame

lemma origin_self (C : SNCModel V) (x) : C.origin x x = 1 :=
  tendsto_nhds_unique ((C.boundaryFrame_anchor x).ratio (C.boundaryFrame_anchor x)).tendsto
    (tendsto_const_nhds.congr' ((C.boundaryFrame_anchor x).unit.mono fun _ hd => (mat_inv_mul hd).symm))

lemma mark_origin (C : SNCModel V) (x) :
    C.mark (C.origin x) =ᶠ[C.above x] C.anchor x := (C.boundaryFrame_anchor x).mark_frameChange

lemma lit_origin (C : SNCModel V) (x) : C.AdaptedBoundaryFrame (C.mark (C.origin x)) x :=
  ⟨(C.frame_origin x).boundaryFrame, by
    filter_upwards [(C.anchor_spec x).lit,C.mark_origin x] with d h e
    rwa [e]⟩

namespace Frame

variable {e f : C.T → Mat s.n}

lemma eventually (h : C.Frame e x) : ∀ᶠ y in 𝓝 x, C.Frame e y :=
  (h.boundaryFrame.eventually.and h.endpt.eventually_nhds).mono fun _ hy => ⟨hy.1,hy.2⟩

lemma tendsto (h : C.Frame e x) :
    Tendsto (fun d => (C.anchor x d)⁻¹ * C.mark e d) (C.above x) (𝓝 (e x)) :=
  h.endpt.self_of_nhds

lemma unit (h : C.Frame e x) : IsUnit (e x) := by
  have t := (h.boundaryFrame.ratio (C.boundaryFrame_anchor x)).tendsto
  exact .of_mul_eq_one _ (tendsto_nhds_unique (h.tendsto.mul t)
    (tendsto_const_nhds.congr' (by
      filter_upwards [h.boundaryFrame.unit,(C.boundaryFrame_anchor x).unit] with d hu ha
      rw [mul_assoc, mir hu, mat_inv_mul ha])))

lemma tendsto_inv (h : C.Frame e x) :
    Tendsto (fun d => (C.mark e d)⁻¹ * C.anchor x d) (C.above x) (𝓝 (e x)⁻¹) :=
  ((mat_inv_analytic h.unit).continuousAt.tendsto.comp h.tendsto).congr' (by
    filter_upwards [(C.boundaryFrame_anchor x).unit] with d hu
    rw [Function.comp_apply, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)])

lemma tendsto_ratio (he : C.Frame e x) (hf : C.Frame f x) :
    Tendsto (fun d => (C.mark e d)⁻¹ * C.mark f d) (C.above x) (𝓝 ((e x)⁻¹ * f x)) :=
  (he.tendsto_inv.mul hf.tendsto).congr' (by
    filter_upwards [(C.boundaryFrame_anchor x).unit] with _ hu
    rw [mul_assoc,mir hu])

lemma ratio (he : C.Frame e x) (hf : C.Frame f x) :
    HolAt (fun y => (e y)⁻¹ * f y) x :=
  (he.boundaryFrame.ratio hf.boundaryFrame).hol
    ((he.eventually.and hf.eventually).mono fun _ hy => hy.1.tendsto_ratio hy.2)

lemma congr (he : C.Frame e x) (eq : e =ᶠ[𝓝 x] f) : C.Frame f x := by
  have h : C.mark e =ᶠ[C.above x] C.mark f :=
    ((C.tendsto_above x).eventually eq).mono fun _ hd => by rw [mark,mark,hd]
  refine ⟨he.boundaryFrame.congr h,?_⟩
  filter_upwards [he.endpt,eq,C.eventually_eventually h] with y t ey hy
  rw [← ey]
  exact t.congr' (hy.mono fun _ hd => by rw [hd])

lemma mul (he : C.Frame e x) (hf : HolAt f x) (hu : IsUnit (f x)) :
    C.Frame (fun y => e y * f y) x := by
  refine ⟨(he.boundaryFrame.mul hf hu).congr (.of_forall fun d => (C.mark_mul e f d).symm),?_⟩
  filter_upwards [he.endpt,hf.eventually] with y t h
  exact (t.mul (h.continuousAt.tendsto.comp (C.tendsto_above y))).congr'
    (.of_forall fun d => by simp only [C.mark_mul,mul_assoc,Function.comp_apply])

lemma of_ratio (he : C.Frame e x) (h : HolAt (fun y => (e y)⁻¹ * f y) x)
    (hu : IsUnit (f x)) : C.Frame f x :=
  (he.mul h ((mat_inv_unit he.unit).mul hu)).congr
    (he.eventually.mono fun _ hy => mir hy.unit _)

end Frame
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod

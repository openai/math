module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Fan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

open BSDSpec.P8.VII BSD.Common Set Filter
open scoped BSD.Common.Analytic Topology

open Topology
open scoped unitInterval

namespace Fan

structure Edge (s : Fan) (i : Ray) where
  p : C(I, Cpt ℂ)
  x (t) : (p t).x = s.arm i t
  log : C(I, V)
  start : log 0 = 0
  wind (t) : exp (log t) = AJ (p t) - AJ (p 0)

/-- The return journey doubles the period integral. -/
def Edge.loop {s i} (e : Edge s i) := 2 • e.log 1

namespace Good

variable {s : Fan} (h : s.Good)

include h

def vertex (j : Option Ray) : Cpt ℂ := ⟨s.root j, 0, by rw [h.root_zero]; simp⟩

theorem at_vertex {j} {p : Cpt ℂ} (e : p.x = s.root j) : p = h.vertex j :=
  Cpt.ext e (by
    change p.y = 0
    by_contra ne
    exact h.avoids ne j e)

theorem two_AJ (j) : 2 • AJ (h.vertex j) = 0 := by
  have w := AJ_flip (h.vertex j)
  rw [h.at_vertex (p := (h.vertex j).flip) (j := j) rfl] at w
  rw [two_smul]
  exact eq_neg_iff_add_eq_zero.mp w

theorem tail {i} (e : Edge s i) : e.p 0 = h.vertex none :=
  h.at_vertex (by simp [e.x, root])

theorem head {i} (e : Edge s i) : e.p 1 = h.vertex (some i) :=
  h.at_vertex (by simp [e.x, root])

theorem period {i} (e : Edge s i) : e.loop ∈ J.betti := by
  change exp _ = 0
  rw [Edge.loop, map_nsmul, e.wind, smul_sub, h.tail, h.head, h.two_AJ, h.two_AJ, sub_self]

end Good

variable {s : Fan} {i : Ray}

def Edge.flip (e : Edge s i) : Edge s i where
  p := ⟨fun t => (e.p t).flip, embedXY.continuous_iff.mpr
    ((cx.comp e.p.continuous).prodMk (cy.comp e.p.continuous).neg)⟩
  x t := e.x t
  log := -e.log
  start := by simp [e.start]
  wind t := by
    change exp (-e.log t) = AJ (e.p t).flip - AJ (e.p 0).flip
    rw [map_neg, e.wind, AJ_flip, AJ_flip]
    abel

def Edge.side (e : Edge s i) (b : Bool) : Edge s i := cond b e.flip e

private theorem cover {L : Submodule ℤ V} (h : L ≤ J.betti) : IsCoveringMap (descend h) := by
  have q : IsQuotientMap (descend h) := by
    apply (QuotientAddGroup.isQuotientMap_mk _).of_comp_iff.mp
    exact J.isLocalHomeomorph_expOver.isOpenMap.isQuotientMap J.continuous_expOver
      J.surjective_expOver_complex
  exact IsAddQuotientCoveringMap.isCoveringMap _ _
    (q.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
      (isDiscrete_iff_discreteTopology.mpr (discrete h)))

namespace Good

variable (h : s.Good)
include h

private theorem flip_cost (e : Edge s i) {t : I} (ht : 0 < (t : ℝ)) (same : e.p t = (e.p t).flip)
    (L : Submodule ℤ V) (he : e.loop ∈ L) :
    project L (e.log t) = project L (-e.log t) := by
  rcases t.prop.2.eq_or_lt with top|mid
  · obtain rfl : t = 1 := Subtype.ext top
    rw [map_neg, eq_neg_iff_add_eq_zero, ← map_add, ← two_smul ℕ]
    exact (QuotientAddGroup.eq_zero_iff _).mpr he
  have nz := h.arm_nonzero ⟨ht, mid⟩ (e.x t)
  have w : (e.p t).y = -(e.p t).y := congrArg Cpt.y same
  exact (nz (by linear_combination w/2)).elim

/-- The doubled-edge graph yields the **whole** Jacobian period lattice. -/
theorem lattice (e : ∀ i, Edge s i) :
    Submodule.span ℤ (range (fun i => (e i).loop)) = J.betti := by
  let L := Submodule.span ℤ (range (fun i => (e i).loop))
  have lmem i : (e i).loop ∈ L := Submodule.subset_span ⟨i, rfl⟩
  have le : L ≤ J.betti := Submodule.span_le.mpr
    (range_subset_iff.mpr fun i => h.period _)

  -- Lift AJ on the graph.
  obtain ⟨o, ho⟩ := J.surjective_expOver_complex (AJ (h.vertex none))
  let X := (Ray × Bool) × I
  let p (x : X) := ((e x.1.1).side x.1.2).p x.2
  have pc : Continuous p := continuous_prod_of_discrete_left.mpr fun a =>
    ((e a.1).side a.2).p.continuous
  let r : C(X, range p) := ⟨_, pc.rangeFactorization⟩
  have q : IsQuotientMap r := r.continuous.isClosedMap.isQuotientMap r.continuous
    rangeFactorization_surjective
  let g : C(X, Plane L) :=
    ⟨fun x => project L (((e x.1.1).side x.1.2).log x.2) + project L o,
      continuous_prod_of_discrete_left.mpr fun a =>
        (QuotientAddGroup.continuous_mk.comp ((e a.1).side a.2).log.continuous).add
          continuous_const⟩
  have fac : Function.FactorsThrough g r := by
    rintro ⟨⟨i, b⟩, t⟩ ⟨⟨j, c⟩, u⟩ eq
    have pe : ((e i).side b).p t = ((e j).side c).p u := congrArg Subtype.val eq
    have xe := congrArg Cpt.x pe
    rw [Edge.x, Edge.x] at xe
    obtain ⟨tu, root⟩ := h.arm_eq t.prop.1 u.prop.1 xe
    obtain rfl : t = u := Subtype.ext tu
    dsimp [g]
    congr 1
    rcases t.prop.1.eq_or_lt with zero|pos
    · rw [show t = 0 from Subtype.ext zero.symm, Edge.start, Edge.start]
    obtain rfl := root.resolve_right pos.ne'
    cases b <;> cases c
    · rfl
    · exact h.flip_cost _ pos pe L (lmem _)
    · exact (h.flip_cost _ pos pe.symm L (lmem _)).symm
    · rfl
  have lifts (a : range p) : descend le (q.lift g fac a) = AJ a := by
    obtain ⟨x, rfl⟩ := q.surjective a
    rw [show q.lift g fac (r x) = g x from DFunLike.congr_fun (q.lift_comp g fac) x]
    dsimp [g]
    rw [map_add]
    change exp _ + exp o = _
    rw [Edge.wind, h.tail, ho, sub_add_cancel]
    rfl

  -- Extend across the affine curve by the deformation.
  let H : C(I × Cpt ℂ, J.pts ℂ) :=
    ⟨_, continuous_AJ.comp h.continuous_retract⟩
  have into (a : Cpt ℂ) : h.retract 0 a ∈ range p := by
    obtain ⟨i, t, ht, w⟩ := h.landed a.x
    have eq : (h.retract 0 a).x = ((e i).p ⟨t, ht⟩).x := by
      rw [Edge.x]; simpa [retract, slide] using w
    rcases Cpt.eq_or_flip eq with k|k
    · exact ⟨((i, false), ⟨t, ht⟩), k.symm⟩
    · exact ⟨((i, true), ⟨t, ht⟩), k.symm⟩
  let r₀ : C(Cpt ℂ, range p) :=
    ⟨fun a => ⟨_, into a⟩, continuous_induced_rng.mpr
      (h.continuous_retract.comp ((continuous_const (y := (0:I))).prodMk continuous_id))⟩
  let f := (q.lift g fac).comp r₀
  have start a : H (0, a) = descend le (f a) := (lifts (r₀ a)).symm
  let F := (cover le).liftHomotopy H f start
  apply full le _ (F.continuous.comp ((continuous_const (y := (1:I))).prodMk continuous_id))
  intro a
  exact (congr_fun ((cover le).liftHomotopy_lifts H f start) (1, a)).trans
    (congrArg AJ (h.retract_one a))

end Good
end Fan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

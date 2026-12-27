module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Test.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Line.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt

/-!
# Test fibers

Suppose we have chosen fixed lifts for all special fixed points in a test
of a parameter scheme B. Every family on B gives tests at each lift.
Point counts add. On characteristic-zero fibers we have Step-compatible
pullback squares.

For B open in an affine line, such lifts exist.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate

namespace BSD.Weight.Spread

variable {A : Type} [CommRing A]


variable {B : QP A} {C : Type} [CommRing C]

private theorem pb_fiber (p : B.space.PointMap C) (Y : QP C) (b : B.space.pt (.id A)) :
    QP.PB (Y.fiberAlong p b) (Y.bc (p.app _ b)).toTrivial
      (Y.projAlong p) ((QP.trivial A).const (Y := B) b) where
  w := rfl
  ext := by
    intro R _ a x y h _
    exact (Step.map_bijective Y.space (i := .id R)
      (p.naturality a rfl b) Function.bijective_id).injective
      (sigma_mk_injective (i := B.space.map a rfl b) (β := fun z => Y.space.pt (p.app a z)) h)
  lift := by
    rintro R _ a ⟨z,x⟩ _ h
    change z = B.space.map a rfl b at h
    subst z
    obtain ⟨y,rfl⟩ := (Step.map_bijective Y.space (i := .id R)
      (a := a.comp (p.app _ b)) (p.naturality a rfl b) Function.bijective_id).surjective x
    exact ⟨y, rfl, rfl⟩

namespace Test

variable {t : Test A}

private theorem fiber_aux (p : B.space.PointMap C) (Y : QP C) (b : B.space.pt t.gen)
    (hb : (t.symm B).run b = b) (g : C →+* K) (h : g = p.app t.gen b)
    (hf : t.f.σ.comp g = g) :
    ∃ j : Y.bc g ⟶ (Y.along p).bc t.gen,
      QP.PB j (Y.bc g).toTrivial ((Y.projAlong p).bc t.gen)
        ((QP.trivial K).const (Y := B.bc t.gen) b) ∧
      (Step.fixed Y.space g _ hf).Over (t.symm (Y.along p)) j.hom := by
  subst g
  let q := QP.paramBC p t.gen
  refine ⟨Y.fiberAlong q b, pb_fiber q Y b, Step.square_of_run
    (X := (Y.bc (p.app t.gen b)).space) (Y := ((Y.along p).bc t.gen).space)
    t.f.bijective_σ fun x => ?_⟩
  have eq (z) : (Y.fiberAlong q b).hom.app (.id K) z = ⟨b, z⟩ :=
    Y.space.fiberAlong_app q b z
  rw [eq, eq]
  refine Y.space.along_ext (s := t.gen) p hb.symm ?_
  exact (Y.space.probe_map ..).trans (Y.space.probe_map ..).symm

/-- Chosen fixed lifts. -/
structure Points (t : Test A) (B : QP A) where
  point : B.space.pt t.spec → B.space.pt t.a
  fix : ∀ i, (t.base B).run (point i) = point i
  red : ∀ i, B.space.map t.f.red rfl (point i) = t.specialMap B i

namespace Points

variable (b : Points t B)

theorem red_bij :
    Set.BijOn (fun i => B.space.map t.f.red rfl (b.point i)) Set.univ
      {x | (t.spr B).run x = x} := by
  simp_rw [b.red]
  change Set.BijOn (t.specialMap B) Set.univ
    {x : B.space.pt t.special | (t.spr B).run x = x}
  erw [← t.specialMap_range B]
  exact ⟨fun i _ => ⟨i, rfl⟩, (t.specialMap_injective B).injOn, by rintro _ ⟨i,rfl⟩; exact ⟨i,trivial,rfl⟩⟩

def gen (i : B.space.pt t.spec) : B.space.pt t.gen := B.space.map t.f.gen rfl (b.point i)

theorem fix_gen (i) : (t.symm B).run (b.gen i) = b.gen i :=
  ((t.base B).run_bc_map _ _ t.f.gen_σR (b.point i)).trans (by rw [b.fix]; rfl)

variable (p : B.space.PointMap C) (Y : QP C)

@[instance_reducible]
def test (i : B.space.pt t.spec) : Test C :=
  ⟨t.f, p.app t.a (b.point i), (p.naturality _ t.fix _).trans (congrArg _ (b.fix i))⟩

theorem test_gen (i) : (b.test p i).gen = p.app t.gen (b.gen i) :=
  p.naturality _ rfl _

theorem test_spec (i) : (b.test p i).spec = p.app t.spec i := by
  have e : t.f.incl.comp (b.test p i).spec = t.f.incl.comp (p.app t.spec i) :=
    (p.naturality t.f.red rfl _).trans (by rw [b.red, p.naturality _ t.incl_spec])
  exact RingHom.ext fun x => t.f.incl.injective (RingHom.congr_fun e x)

theorem count [Fintype (B.space.pt t.spec)] :
    t.count (Y.along p) = ∑ i, (b.test p i).count Y := by
  have fi (i) := Y.finite_pt (p.app t.spec i)
  change Nat.card (Σ i, Y.space.pt (p.app t.spec i)) = _
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = Nat.card (Y.space.pt (b.test p i).spec)
  rw [b.test_spec]

theorem exists_fiber (i) :
    ∃ j : Y.bc (b.test p i).gen ⟶ (Y.along p).bc t.gen,
      QP.PB j (Y.bc (b.test p i).gen).toTrivial ((Y.projAlong p).bc t.gen)
        ((QP.trivial K).const (Y := B.bc t.gen) (b.gen i)) ∧
      ((b.test p i).symm Y).Over (t.symm (Y.along p)) j.hom :=
  fiber_aux p Y _ (b.fix_gen i) _ (b.test_gen p i) (b.test p i).gen_fix

end Points
end Test

namespace Line

open Polynomial

variable (P : A[X]) (t : Test A)

private theorem exists_point (i : (ray P).space.pt t.spec) :
    ∃ x : (ray P).space.pt t.a,
      (t.base (ray P)).run x = x ∧
      (ray P).space.map t.f.red rfl x = t.specialMap (ray P) i := by
  let h := (notch P).hom
  obtain ⟨r,hr,hf⟩ := t.f.fixed_lift ((h.app _ i).1 X)
  let y := atCoord t.a r
  have fy : (t.base (base A)).run y = y := coord_injective (by
    change t.f.σR ((atCoord _ r).1 X) = (atCoord _ r).1 X
    rw [coord_atCoord, hf])
  have ry : (base A).space.map t.f.red rfl y = h.app _ (t.specialMap _ i) :=
    coord_injective (by
      change t.f.red ((atCoord _ r).1 X) = t.f.incl ((h.app _ i).1 X)
      rw [coord_atCoord, hr])
  have hu : IsUnit (y.1 P) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    change (((base A).space.map t.f.red rfl y).1 P ≠ 0)
    rw [ry]
    exact ((range_notch P _).mp ⟨_,rfl⟩).ne_zero
  obtain ⟨x,hx⟩ := (range_notch P _).mpr hu
  refine ⟨x, h.app_injective_of_mono t.a ?_, h.app_injective_of_mono t.special ?_⟩
  · exact ((t.base_over (notch P)).run x).trans (by
      change (t.base (base A)).run (h.app t.a x) = h.app t.a x
      rw [hx, fy])
  · rw [h.naturality, hx]
    exact ry

theorem exists_points : Nonempty (t.Points (ray P)) := by
  choose x hx hr using exists_point P t
  exact ⟨⟨x,hx,hr⟩⟩

open Filter

theorem eventually_nonempty [IsDomain A] [Infinite A] (hP : P ≠ 0) :
    ∀ᶠ t in Test.generic A, Nonempty ((ray P).space.pt t.spec) := by
  obtain ⟨x,hx⟩ : ∃ x, P.eval x ≠ 0 := by
    by_contra! h
    exact hP (Polynomial.funext fun r => by rw [eval_zero, h])
  filter_upwards [Test.eventually_unit hx] with t hu
  suffices atCoord t.spec (t.spec x) ∈ Set.range ((notch P).hom.app t.spec) by
    exact ⟨this.choose⟩
  rw [range_notch, atCoord_eval, eval_map_apply, isUnit_iff_ne_zero]
  exact fun h => (hu.map t.f.red).ne_zero (by
    change t.f.incl (t.spec _) = _
    rw [h, map_zero])

end Line
/-!
## Ray as punctured plane
-/

namespace Line

open Polynomial
open scoped Analytic

theorem plane_base (a : A →+* ℂ) : PlaneLike ((base A).space.pt a) :=
  PlaneLike.complex.of_homeomorph <|
    (Sch.isoPtHomeo ((QP.toSch A).mapIso (iso A)) a).trans <|
      (Sch.AffineSpace.homeo Unit a).trans (Homeomorph.funUnique _ _)

theorem plane_ray (P : A[X]) (a : A →+* ℂ) (y : (ray P).space.pt a) :
    PlaneLike ((ray P).space.pt a) := by
  refine (plane_base a).of_embedding
    ((notch P).hom.isOpenEmbedding_app a).isEmbedding ?_
  have h (x) : x ∈ Set.range ((notch P).hom.app a) ↔ (P.map a).eval (x.1 X) ≠ 0 := by
    rw [range_notch, isUnit_iff_ne_zero, ← atCoord_eval, atCoord_coord]
  have hP : P.map a ≠ 0 := by
    have := (h _).mp ⟨y, rfl⟩
    exact fun e => this (by rw [e, eval_zero])
  refine ((_root_.Polynomial.finite_setOfPred_isRoot hP).preimage coord_injective.injOn).subset ?_
  exact fun x hx => not_ne_iff.mp (mt (h x).mpr hx)

end Line
end BSD.Weight.Spread

end OAI.NumberTheory.BirchSwinnertonDyer

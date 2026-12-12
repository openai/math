module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistLatticeCorrection
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignAndTate
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.QuotientPullback
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineMap
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.RegularEvaluation

/-!
# Tate normalization of the limit quotient
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace SignTwist

open Transport Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

namespace TwistGeometry
variable {D : MobiusBoundary P} {B : BoundaryPair E (FaceIx ι)} (m : TwistGeometry D B)

lemma coord_shore (v : B.D.Pt) :
    P.coord (m.shore.pt v) = fun i => B.face.coord v (some (some i)) := by
  rw [shore,comp_pt,m.coord,B.coord_base]; rfl

lemma pier :
    ∃ r : P.A, r ≠ 0 ∧ ∀ (S : Hall) (p : Hom S P.H), IsUnit (p.ψ r) →
      ∃ j : Pass S B.D, m.shore.comp j.toHom = p ∧
        (∀ s, B.face.coord (j.pt s) u = 1) ∧ ∀ s, B.base.pt (j.pt s) m.T = m.c := by
  let v := fun x => parts (P.coord x) (m.c : ℂ) 1
  have a : ∀ i, Has P.H (fun x => v x i)
    | none => .one
    | some none => .rat _
    | some (some i) => .coord _ i
  obtain ⟨r,e⟩ := Has.eval B.face le_rfl a
  dsimp only at e
  refine ⟨r,?_,?_⟩
  · obtain ⟨x,h⟩ := m.face
    let y := B.face.point _ h
    have k : P.coord (m.shore.pt y) = x := by
      rw [m.coord_shore,B.face.coord_point]; rfl
    intro hr
    apply h
    rw [← k]
    change B.face.eval (v (m.shore.pt y)) = 0
    rw [← e,hr,map_zero]
  intro S p hr
  have good s : v (p.pt s) ∈ B.face.good := by
    change B.face.eval _ ≠ 0
    rw [← e]
    exact (hr.map s.toRingHom).ne_zero

  obtain ⟨j,h⟩ := Has.exists_hom B.face p.le (v := fun s => v (p.pt s))
    (fun i => Has.pull p (a i)) good
  refine ⟨pass j,?_,fun s => congrFun (h s) u,fun s => ?_⟩
  · refine hom_ext fun s => P.injective_coord ?_
    change P.coord (m.shore.pt (j.pt s)) = _
    rw [m.coord_shore,h]; rfl
  · change B.coord (B.base.pt (j.pt s)) (some t) = _
    rw [B.coord_base,h]; rfl

local notation "C₀" => m.wing.cove

private def star : (C₀).full.total.A := (C₀).full.ringMap (m.H.map B.base.ψ)

private lemma star_unit : IsUnit m.star := by
  have h : IsUnit ((C₀).full.ringMap (m.H0.map B.base.ψ)) := (C₀).full.unit
  rw [H0,Polynomial.map_mul,map_mul] at h
  exact isUnit_of_mul_isUnit_right h

private lemma star_pt (x : (C₀).full.total.H.Pt) :
    x m.star = ev (B.base.pt ((C₀).full.base.pt x)) (x (C₀).full.z) m.H := by
  rw [star,(C₀).full.ringMap_apply,← ev_apply,ev_map]

variable {S : Hall} {j : Hom S B.D}
  {f : Pass m.wing.cove.out.total.H m.geo.H}

private lemma dry (c : ∀ s, B.base.pt (j.pt s) m.T = m.c) :
    ((C₀).origin.comp j).ψ m.star = 1 := by
  refine hall_ext fun s => ?_
  rw [map_one]
  change (C₀).origin.pt (j.pt s) _ = _
  rw [m.star_pt,(C₀).origin_pt,(C₀).full.make_base,(C₀).full.make_z,
    m.H_eval,c,zero_sub,zero_sub,zero_sub]
  exact_mod_cast m.norm

private lemma factor (h : m.geo.toStrip.Over (C₀).out B.base f.toHom) :
    f.ψ m.angle.val = (C₀).letIn.ψ m.star * (C₀).out.z ^ 2 := by
  have r0 (x : B.D.Pt) : B.base.pt x m.r = 0 := by
    rw [r,map_mul]
    exact mul_eq_zero_of_right _ (congrFun (B.coord_base x) none)
  refine hall_ext (S := (C₀).out.total.H) fun s => ?_
  rw [map_mul,map_pow]
  change f.pt s (m.geo.ringMap m.A) = (C₀).letIn.pt s m.star * _
  rw [m.geo.ringMap_apply, ← ev_apply, h.base_pt,h.z_pt, m.star_pt,(C₀).base_pt,(C₀).z_pt,
    m.A_eq,map_mul,m.pair_eval,r0,sub_zero,sq,mul_comm]

private lemma overs (h : m.geo.toStrip.Over (C₀).out B.base f.toHom) :
    D.out.Over (C₀).out m.shore (m.across.comp f).toHom where
  base := by
    refine hom_ext fun s => ?_
    change D.out.base.pt (m.across.pt (f.pt s)) = m.σ.pt (B.base.pt ((C₀).out.base.pt s))
    rw [m.across_over.base_pt,h.base_pt]
  z := by
    change f.ψ (m.across.ψ _) = _
    rw [m.across_over.z,h.z]

open Groups

lemma beacon [Tangent.Current] {k : Type} [DecidableEq k] [Fintype k]
    {V : Panel 2 S k} {n : ℕ → FI} {T : ∀ w, CoefficientLattice D.out (n w)}
    (c : ∀ s, B.base.pt (j.pt s) m.T = m.c)
    (rel : LimitQuotients D.edge n (fun w => (T w).V) (m.shore.comp j) V)
    (h : m.geo.toStrip.Over (C₀).out B.base f.toHom) :
    GateAmplification (C₀).edge (C₀).out.z n (fun w => (m.hoist (T w)).V.pull f) j V := by
  refine Sparks.beacon (C := (C₀).coast) (a := m.angle) (f := f) (z := (C₀).unit_z.unit)
    (L := fun w => (T w).V.pull m.across) m.star_unit.unit (m.factor h) (m.dry c) ?_
  simp_rw [← coeff_pull_comp]
  obtain ⟨_,p⟩ := m.full_over
  let l := MobiusBoundary.map (C := C₀) (D := D) (m.across.comp f) p (m.overs h) rfl
  exact l.limitQuotients (L := fun w => (T w).V) (j := j) rel

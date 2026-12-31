module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsAction
public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.DisjSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.ActionA.Orbit
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Law.Closed
import OAI.NumberTheory.Langlands.Length.LengthBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Law

variable {R : Arith} [Truncates R]

omit [Truncates R] in
theorem call_eq_zero {X : R.C} (h : IsZeroA X) (t : ℝ) : R.call t X = 0 := by
  unfold call
  exact R.net_eq_zero _ (IsZeroA.iff_elements.mpr fun _ =>
    (R.trunc t X).incl_monic.eq_zero.mp (h.all_eq_zero _))

omit [Truncates R] in
theorem tiltRank_monic {X Y : R.C} {f : Mor X Y} (h : f.Monic) :
    R.tiltRank f = R.call 0 X := by
  have hz : IsZeroA f.ker.obj := IsZeroA.iff_elements.mpr fun x =>
    f.ker.incl_monic.eq_zero.mp (h.eq_zero.mp (f.ker.incl_mem x))
  rw [tiltRank, call_eq_zero hz, sub_zero]

/-- Any realization of tilt ranks, ignoring coefficients. -/
def IsTheta {D : Ac} [Abel D] [Measured D] (F : AF R.C D) : Prop :=
  ∀ ⦃X Y : R.C⦄ (f : Mor X Y), (len D).rk (F.map f) = R.tiltRank f

variable {D : Ac} [Abel D] [Measured D]

namespace IsTheta

variable {F : AF R.C D}

omit [Truncates R] in
theorem length (h : IsTheta F) (X : R.C) : len D (F X) = R.call 0 X := by
  have := h (aid X)
  rwa [AF.map_aid, Length.rk_aid, tiltRank_monic (f := aid X) (IsoA.refl X).hom_monic] at this

variable {X Y Z : R.C}

theorem rk_exact (h : IsTheta F) {f : Mor X Y} {g : Mor Y Z}
    (e : ExactA f g) (m : f.Monic) :
    (len D).rk (F.map g) = R.call 0 Y - R.call 0 X := by
  rw [h, tiltRank, R.call_iso 0 (m.iso g.ker.incl_monic
    (e.range.trans g.ker.range_incl.symm)).symm]

theorem leftExact (h : IsTheta F) : F.LeftExact := by
  intro X Y Z f g e m
  refine ⟨(len_faithful D).exact_of_rk_add ?_ ?_, (len_faithful D).monic_of_rk ?_⟩
  · rw [← AF.map_seq, e.seq_eq_zero, AF.map_zero]
  · rw [h.rk_exact e m, h, tiltRank_monic m, h.length]
    ring
  · rw [h, tiltRank_monic m, h.length]

theorem map_short (h : IsTheta F) {f : Mor X Y} {g : Mor Y Z}
    (e : ShortExactA f g) (hx : SlopeGE 0 X) :
    ShortExactA (F.map f) (F.map g) := by
  obtain ⟨d, m⟩ := h.leftExact e.exact e.monic
  refine ⟨m, d, (len_faithful D).epic_of_rk ?_⟩
  rw [h.rk_exact e.exact e.monic, R.call_exact e hx, add_sub_cancel_left, h.length]

theorem exact_torsion (h : IsTheta F) :
    (R.forgetTors.seq F).Exact :=
  fun _ _ _ _ _ e => h.map_short (R.torsSub.incl_exact e) (slopeGE_torsion ..)

end IsTheta

/-- Tilt rank on torsion diagrams is ordinary degree-rank. -/
theorem tiltRank_map_eq_rk (F : AF D R.C) (hF : F.Exact)
    (ht : ∀ X, IsTorsion (F X))
    (hl : ∀ X, R.deg (F X) = len D X)
    {X Y : D} (f : Mor X Y) :
    R.tiltRank (F.map f) = (len D).rk f := by
  obtain ⟨e, m⟩ := hF.leftExact f.exact_ker f.ker.incl_monic
  let g := F.map f
  rw [tiltRank, R.call_iso 0 (m.iso g.ker.incl_monic
    (e.range.trans g.ker.range_incl.symm)).symm, call_torsion, call_torsion,
    hl, hl, (len D).add f.short_factor, add_sub_cancel_left]
  rfl

variable [NeutralTensor R]

omit [Truncates R] in
theorem TiltComparison.isTheta (h : R.TiltComparison) [Tensor D] (F : AF R.C D) (j : TFun R.N D)
    (ho : observe F j.toAF = R.tiltLaw) : IsTheta F :=
  fun _ _ f => by rw [← observe_rk F j, ho, h.rk]

/-- Torsion comparison by restriction. -/
theorem TiltComparison.tors (h : R.TiltComparison) :
    (R.torsAction.restrict R.nObjT).IsRealizable := by
  refine Eq.mp (congrArg Realizable ?_) (h.compatible.realizable.pull R.forgetTors)
  funext t
  exact tiltRank_map_eq_rk R.forgetTors R.torsSub.incl_exact (fun _ => inferInstance)
    R.deg_forgetTors (t.pair (R.torsAction.restrict R.nObjT))

omit [NeutralTensor R] in
theorem tiltRank_iso {X X' Y Y' : R.C} {f : Mor X Y} {f' : Mor X' Y'}
    (i : IsoA X X') (j : IsoA Y Y') (h : f ≫ₐ j.hom = i.hom ≫ₐ f') :
    R.tiltRank f = R.tiltRank f' := by
  have e : ExactA (f.ker.incl ≫ₐ i.hom) f' :=
    f.exact_ker.of_iso (.refl _) i j (by simp) h
  rw [tiltRank, tiltRank, R.call_iso _ i, R.call_iso _
    ((f.ker.incl_monic.seq i.hom_monic).iso f'.ker.incl_monic
      (e.range.trans f'.ker.range_incl.symm))]

theorem tiltLaw_rk {X Y : R.C} (f : Mor X Y) : R.tiltLaw.rk f = R.tiltRank f := by
  simp only [tiltLaw, internal, TLaw.rk, Test.pair_one]
  exact tiltRank_iso _ _ (R.nAction.unit_nat f)

theorem tiltComparison_iff : R.TiltComparison ↔ Realizable R.tiltLaw :=
  ⟨fun h => h.compatible.realizable, fun h => {
    compatible := ⟨h, fun _ => (tiltLaw_rk _).symm⟩
    rk := tiltLaw_rk
    mass X := (tiltLaw_rk _).trans (tiltRank_monic (IsoA.refl X).hom_monic)
  }⟩

/-- Fresh specializations over the same system recover a law in the neutral category. -/
theorem TiltComparison.spec (h : R.TiltComparison) (s : (Map.id R).Spec) :
    (s.act.restrict R.nGenT).IsRealizable := by
  let m := Map.id R
  let u := s.act.restrict (R.nObjT.seq R.ηT)
  let d := m.disjAction.restrict R.nObjT
  have h₁ : d.IsRealizable := by
    refine Eq.mp (congrArg Realizable ?_) (h.compatible.realizable.pull m.disjIncl)
    funext t
    exact tiltRank_map_eq_rk m.disjIncl m.freshSub.incl_exact (fun _ => inferInstance)
      (fun _ => rfl) (t.pair d)
  have h₂ : u.law = d.law :=
    observeBi_iso ⟨fun X a => s.move X (R.nObj a), fun f g => s.natural f (R.nObj.map g)⟩
  have h₃ : u.law = (s.act.restrict R.nGenT).law :=
    observeBi_iso (s.act.toBiAF.preAI (.refl (AF.id _)) R.nGenericIso)
  unfold ActionA.IsRealizable
  rw [← h₃, h₂]
  exact h₁

/-- External generic comparison by specializing at fresh torsion of unit degree. -/
theorem TiltComparison.external (h : R.TiltComparison) (s : (Map.id R).Spec)
    (T : (Map.id R).Disj) (hT : len _ T = 1) :
    R.nGenT.External := by
  let φ := (s.act.orbitLeft s.coherent T).restrict R.nGenT
  have e : φ.toAF.Scales 1 := hT ▸ s.measured.left_scales T
  rw [TFun.external_iff, ActionA.IsRealizable, ← φ.scales_pull e]
  exact Realizable.pull (h.spec s) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

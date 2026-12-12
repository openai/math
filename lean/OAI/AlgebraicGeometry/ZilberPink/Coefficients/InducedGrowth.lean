module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InducedComparison
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
import OAI.Analysis.Nash.AlgebraicBranch
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Eff.QE

/-!
# Moderate growth for induced systems

The coordinates of lifted points are semialgebraic by the clopen graph
criterion. Monic equations then give polynomial bounds.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Geo Set

variable {X : Type} [SACoord X]

section
variable [TopologicalSpace X] [SASpace univ X]
  {Y Z : Type} [SACoord Y] [TopologicalSpace Y] [SASpace univ Y] [T2Space Y]
  [SACoord Z] [SAObject univ Z]

private lemma section_sa {f : Y → Z} (hf : SA univ f) (inj : IsLocallyInjective f)
    {g : X → Y} (hg : Continuous g) (hs : SA univ (f ∘ g)) :
    SA univ g := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  let S := {p : X × Y | f (g p.1) = f p.2}
  have s : SA univ (fun p => p ∈ S) :=
    (hs.comp SA.self.fst).eq (hf.comp SA.self.snd)
  have : SASpace univ S := SASpace.subtype s
  let T := {p : S | g p.val.1 = p.val.2}
  have a : Continuous (fun p : S => g p.val.1) := hg.comp continuous_subtype_val.fst
  have b : Continuous (fun p : S => p.val.2) := continuous_subtype_val.snd
  have t : IsClopen T :=
    ⟨isClosed_eq a b, inj.isOpen_eqLocus a b (funext fun p => p.property)⟩
  have : SAObject univ T := SAObject.subtype (OAI.Analysis.Nash.semialgebraic_of_isClopen univ t)
  have j : SA univ (fun p : T => p.val.val) := SA.self.val.val
  refine SA.graph_iff.mpr (j.range.congr' fun p => ⟨?_,?_⟩)
  · rintro ⟨q,rfl⟩
    exact q.property
  · exact fun h => ⟨⟨⟨p,congrArg f h⟩,h⟩,rfl⟩

end

section

open _root_.AlgebraicGeometry

private abbrev π (H : Hall) := Sp.map (algebraMap H.E H.A)
private abbrev topPt (H : Hall) := Sol.ptHomeo (algebraMap H.E ℂ) H.A

local instance (H : Hall) : LocallyOfFiniteType (π H) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

private lemma top_sa (H : Hall) (x : X → H.Pt) :
    SA univ (fun t => topPt H (x t)) ↔ ∀ a : H.A, SA univ (fun t => x t a) := by
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  rw [SA.subtype_iff, SA.affine_iff]
  change (∀ a, SA univ (fun t => (Sp.pt (x t).toRingHom).toRingHom a)) ↔ _
  simp only [Sp.toRingHom_pt, Sol.coe_toRingHom]

private lemma top_lift [TopologicalSpace X] [SASpace univ X] {H J : Hall} (f : Hom J H)
    (c : IsCoveringMap f.pt) {y : X → J.Pt}
    (hy : Continuous y) (s : ∀ a : H.A, SA univ (fun t => f.pt (y t) a)) :
    ∀ a : J.A, SA univ (fun t => y t a) := by
  have t := (top_sa J (topPt J).symm).mp (by simp; exact SA.self)
  have sf := (top_sa H (f.pt ∘ (topPt J).symm)).mpr (fun a => t (f.ψ a))
  have q := (topPt H).isLocalHomeomorph.comp
    (c.isLocalHomeomorph.comp (topPt J).symm.isLocalHomeomorph)
  have := (topPt J).t2Space
  refine (top_sa J y).mp (section_sa sf q.isLocallyInjective ((topPt J).continuous.comp hy) ?_)
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using (top_sa H (f.pt ∘ y)).mpr s

end

namespace EtaleBasis

variable {H J : Hall} {I : Type}
  [Algebra H.A J.A] [Algebra.Etale H.A J.A] [Module.Finite H.A J.A] [Module.Free H.A J.A]
  [DecidableEq I] [Fintype I] (g : EtaleBasis H J I)

private lemma sheetLift_sa [TopologicalSpace X] [SASpace univ X] {s : X → H.Mark}
    (hc : Continuous s) (hs : SemialgebraicMark s) (i) : SemialgebraicMark (g.sheetLift i ∘ s) := by
  apply top_lift g.f g.cover (y := J.loc ∘ g.sheetLift i ∘ s)
    (J.loc.continuous.comp ((g.sheetLift i).continuous.comp hc))
  simp only [Function.comp_apply, g.sheetLift_over]; exact hs

open PurePeriod Growth

omit [SACoord X] in
open Polynomial in
private lemma sheetLift_marks {s : X → H.Mark} {b : Growth X} (hs : b.marks s) (i) :
    b.marks (g.sheetLift i ∘ s) := by
  intro a
  obtain ⟨p,m,z⟩ := Algebra.IsIntegral.isIntegral (R := H.A) a
  have h : Soft ⊤ b.base (fun x => 2 * ∑ j ∈ p.support, ‖H.eval (s x) (p.coeff j)‖) :=
    (Soft.const _).mul (Soft.sum fun _ _ => (hs _).soft.norm)
  refine bound_iff_soft.mpr (h.of_le (.of_forall fun x => ?_))
  have mx := m.map (H.eval (s x))
  refine Arith.norm_root_le mx.ne_zero ?_ ?_
  · rw [IsRoot, eval_map]
    have e := congrArg (J.eval (g.sheetLift i (s x))) z
    rw [hom_eval₂, map_zero,
      show (J.eval (g.sheetLift i (s x))).comp (algebraMap H.A J.A) = H.eval (s x) from
        congrArg Sol.toRingHom (g.sheetLift_over i (s x))] at e
    exact e
  · intro j
    rw [mx.leadingCoeff, norm_one, mul_one, coeff_map]
    by_cases k : j ∈ p.support
    · exact Finset.single_le_sum (f := fun j => ‖H.eval (s x) (p.coeff j)‖) (fun _ _ => norm_nonneg _) k
    · rw [mem_support_iff, not_not] at k
      rw [k, map_zero, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _

open OAI.NumberTheory.Transcendence.Schanuel Groups
open scoped Kronecker

variable {n : Type} [DecidableEq n] [Fintype n]

private lemma block {X : Type} {b : Growth X} {D : X → I → GL n ℂ}
    (h : ∀ i, b.Mat (fun x => (D x i).val)) :
    b.Mat (fun x => (ComplexGL.block (D x)).val) := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  simp only [ComplexGL.block_apply]; split
  · exact h _ _ _
  · exact const _

public lemma moderate (V : Coeff J n) (h : V.Good) : Moderate (g.P V) := by
  intro X _ _ _ s hc hs b hb
  have d i : b.Pair (fun x => V.P (g.sheetLift i (s x))) :=
    h.moderate _ ((g.sheetLift i).continuous.comp hc) (g.sheetLift_sa hc hs i) b (g.sheetLift_marks hb i)
  have e : b.Pair (fun x => g.E (s x)) :=
    ⟨fun i _ => g.sheetLift_marks hb i _, fun _ i => g.sheetLift_marks hb i _⟩
  unfold P
  dsimp only [Function.comp_def]
  apply Pair.mul
  · refine ⟨block (fun i => (d i).1), ?_⟩
    simp_rw [← map_inv]
    exact block (fun i => (d i).2)
  · exact ⟨fun i j => (e.1 i.1 j.1).mul (const _), fun i j => (e.2 i.1 j.1).mul (const _)⟩

end EtaleBasis
end OAI.AlgebraicGeometry.ZilberPink.Coefficients

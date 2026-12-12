module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.Coordinates
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthCriterion
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth

/-!
# Inside the Page
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

open OAI.NumberTheory.Transcendence Analytic Geo AG Set Filter _root_.Topology

open Groups Pink PurePeriod Matrix
open scoped Plot PointedDomain Matrix.Norms.Operator Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

variable {X : Type} [SACoord X] [TopologicalSpace X] [SASpace univ X]
  {b : X → ℝ} (L : Leaf E k)

lemma inside {p : X → L.V.Pt} {f : X → B.dom}
    (bpos : ∀ x, 2 ≤ b x) (hp : Mild L.V.H b p) (c : Continuous f)
    (h : ∀ x, k.C.p (f x) = L.canvas (L.openPart.loc.pt (p x))) :
    Soft ⊤ b (k.P.e ∘ f) ∧ Soft ⊤ b (fun x => (k.P.e (f x))⁻¹) := by
  have u x : k.C.p (f x) ∈ k.P.U := by rw [h]; exact L.mem _
  have r (g : k.C.T → ℂ) (m : ∀ y ∈ k.P.U ∩ range k.C.u, MorphAt g y) :
      Morph (g ∘ L.canvas ∘ L.openPart.loc.pt) :=
    morph_iff.mpr fun x =>
      ((m _ ⟨L.mem _,_,L.big_eq x⟩).comp (L.qc.morph.morphAt _)).comp
        ((qmorph_hall_hom L.openPart.loc).morph.morphAt x)
  obtain ⟨n,a⟩ := k.P.moderate _ c u _ bpos (fun g m => by
    simp_rw [h]
    obtain ⟨s,v⟩ := hp.reg (r g m)
    exact ⟨s,(Soft.top_iff bpos).mp v⟩)
  rw [Soft.top_iff bpos, Soft.top_iff bpos]
  exact ⟨⟨n,fun x => (a x).1⟩,⟨n,fun x => (a x).2⟩⟩

open Coefficients

omit [DomainLaws] [PureDomainLaws] in
lemma moderate {n : Type} [Fintype n] [DecidableEq n] {H : Hall} {P : H.Mark → GL n ℂ}
    (h : ∀ {X : Type} [SACoord X] [TopologicalSpace X] [SASpace univ X]
      (x : X → H.Mark) (_ : Continuous x) (b : X → ℝ) (_ : ∀ y, 2 ≤ b y)
      (_ : Mild H b (H.loc ∘ x)),
        Soft ⊤ b (fun y => (P (x y)).val) ∧ Soft ⊤ b (fun y => (P (x y)).val⁻¹)) :
    Moderate P := by
  intro X _ _ _ x c s g a
  obtain ⟨v,w⟩ := h x c _ g.two (mild (air_iff.mpr s) (fun i => (a i).soft))
  rw [Growth.Pair, Growth.mat_iff_bound, Growth.mat_iff_bound,
    Growth.bound_iff_soft, Growth.bound_iff_soft]
  exact ⟨v,w.congr (.of_forall fun y => by simp)⟩

lemma interior
    (f : L.V.H.Mark → B.dom) (c : Continuous f)
    (h : ∀ x, B.π (f x) = L.big (L.V.H.loc x)) (P : L.V.H.Mark → GL B.P.n ℂ)
    (e : ∀ x, (P x).val = k.P.e (f x)) :
    Moderate P := by
  apply moderate
  intro X _ _ _ x cx b bp m
  simp_rw [e]
  exact inside L bp m (c.comp cx) fun y =>
    (congrArg k.C.u (h _)).trans (L.big_eq _)

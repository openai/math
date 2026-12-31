module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.PadSight
import OAI.NumberTheory.Langlands.Meter.LabelSpectate
import OAI.NumberTheory.Langlands.PropagationOfSplitting
import OAI.NumberTheory.Langlands.AcBasic
/-! Padding preserves label comparison -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open CategoryTheory.Langlands

open ArithmeticIntersections Arith ED Spec
open scoped Ac


theorem padIso_hom {C : Ac} [SemTensor C] (X P N : C) :
    (padIso X P N).hom = (tSwapRight X P N).hom := by
  rw [padIso_swap, IsoA.symm_hom]
  apply (tSwapRight X N P).hom_isIso.cancel_right.mp
  rw [tSwapRight_invol, IsoA.inv_hom]

variable {S : Arith} {Q : S.B} {Y : Type} [MeasurableSpace Y]

theorem label_pad {X X' : S.B} (e : IsoA X X') (N : S.B)
    {a : Label (X ⊗ₒ Q) Y} {a' : Label (X' ⊗ₒ Q) Y}
    (he : a.iso (e.tensor (.refl _)) = a') :
    ((a.cyl N).iso (padIso ..)).iso ((e.tensor (.refl N)).tensor (.refl Q)) =
      (a'.cyl N).iso (padIso ..) := by
  rw [← he, ← Meter.iso_cyl']
  apply Meter.iso_iso_of_square
  rw [padIso_hom, padIso_hom]
  exact (tSwapRight_nat e.hom (aid Q) (aid N)).symm

variable [Division] {G : Type} [Group G] [TopologicalSpace G]
    {R : Arith} [R.NeutralTensor]
    {L : PrimePlaces R} {m : PrimeMotion L G}
    {I : Type} {U : UFrame I} {p : Passage U (fun _ => R) S}
    {d : Type} {P : I → R.N}
    {b : Bridge p (fun i => R.ofN (P i)) Q}
    {D : Rod m P d Y} [LiftRules p]
    {O O' : Observe I m} {j k : d} {J : Padding I m false}
    {n : I → AddMap m.H R}
    (t : ∀ i, AddMap.Pairing (O.mover i) (n i) (O'.mover i))
    {N : S.B} (c : Bridge p (fun i => (n i).bundle (J.J i)) N)

theorem Sight.Same.pad {a : Sight D b O j} {a' : Sight D b O k}
    (h : a.Same a') {hp hp'} :
    (a.pad t c hp).Same (a'.pad t c hp') := by
  obtain ⟨e, he, u, hu⟩ := h
  exact ⟨e.tensor (.refl N), label_pad e _ he, _,
    Bridge.attach_lifts t _ _ c u (f := e.hom) hu⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

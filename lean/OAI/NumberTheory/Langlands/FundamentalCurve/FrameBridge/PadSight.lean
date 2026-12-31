module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Rod.PadRod
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameAPI
import OAI.NumberTheory.Langlands.AcBasic

/-! Padding a sight -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open CategoryTheory.Langlands

open ArithmeticIntersections Arith ED Spec
open scoped Ac

theorem padIso_swap {C : Ac} [SemTensor C] (X P N : C) :
    padIso X P N = (tSwapRight X N P).symm := by
  have h : (padIso X P N).hom = (tSwapRight X P N).hom := by
    apply (tAssoc X N P).hom_isIso.cancel_right.mp
    change ((tAssoc ..).hom ≫ₐ _ ≫ₐ (tAssoc ..).inv) ≫ₐ _ = _
    rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, tSwapRight_assoc]
    rfl
  apply IsoA.ext
  apply (tSwapRight X N P).hom_isIso.cancel_right.mp
  rw [h, tSwapRight_invol, IsoA.symm_hom, IsoA.inv_hom]

variable [Division] {S : Arith} {Q : S.B} {Y : Type} [MeasurableSpace Y]

def ProjPads (a : FramedList Q Unit Y) (N : S.B) : Prop :=
  ∀ E, MeasurableSet E → ∀ W,
    (a.pad N).full.proj (a.pad N).m E W =
      (tSwapRight (a.A W) N Q).hom ≫ₐ
        a.full.proj a.m E W ▷ₐ N ≫ₐ
        (tSwapRight (a.A W) N Q).inv

theorem projPads {s : Scalar S} {V : Type} [MeasurableSpace V]
    {r : Label (Q ⊗ₒ Q) V} {a : FramedList Q Unit Y}
    (h : FrameRules s r a) (N : S.B) (hn : 0 < brank N) : ProjPads a N := by
  intro E he W
  rw [h.proj_pad N hn he, padIso_swap]
  rfl

variable {G : Type} [Group G] [TopologicalSpace G]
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

def Sight.pad (a : Sight D b O j) (hp : ProjPads a.a N) :
    Sight (D.pad J) b O' j where
  a := a.a.pad N
  landing := {
    bridge W := (a.landing.bridge W).attach t c
    lifts f := Bridge.attach_lifts t _ _ c (fun i => (D.X j i).rel f)
      (f := a.a.A.map f) (a.landing.lifts f)
  }
  lift W E he :=
    Bridge.attach_signal t _ c b (D.y j W E)
      (f := a.a.full.proj a.a.m E W) (a.lift W E he) (hp E he W)

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

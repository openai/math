module

public import OAI.NumberTheory.Langlands.ED.Mix.HeightMixFrameAPI
public import OAI.NumberTheory.Langlands.ED.Mix.EventSound
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate
import OAI.NumberTheory.Langlands.ED.Mix.Patch
import OAI.NumberTheory.Langlands.TwistPrice

/-!
# Soundness of a train event

A single identity-movement hit implies eventual rationality of each
vertical arrow; any further hit will therefore give the right cylinder
cut, via mover naturality on rational spans.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix.Train

open ArithmeticIntersections Arith WireSys

private theorem reflect_seq {A B C : Arith} {m : AddMap A B} {n : AddMap B C}
    (h : m.ReflectsRat) (g : n.ReflectsRat) :
    (m.seq n).ReflectsRat := by
  have aux {X Y : C.Bundle} {x : X.Cut} {y : Y.Cut}
      (e : X = Y) (k : HEq x y) : X.Rational x → Y.Rational y := by
    subst Y
    cases k
    exact id
  exact fun X x hx => h _ _ (g _ _ (aux (m.seq_bundle n X)
    (heq_of_eq (m.exactG.seq_sub _ _)) hx))

variable {I : Type} {U : UFrame I}
  {G : Type} [Group G] [TopologicalSpace G]
  {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {m : PrimeMotion P G} {c : Bool}
  {S : Arith} {p : Passage U (fun _ => R) S}

private theorem reflects [BasedTestAPI]
    (val : (m.horiz c).Valid c) (law : m.D.TranslateLaw c) (v : Place R) (x : ℝ) :
    (m.moved c v x 1).ReflectsRat := by
  refine reflect_seq ?_ (m.D.twist_reflectsRat _ _ _ val.cutExact)
  apply BasedTestAPI.reflects_rat (m.D.translate c 1).toBasedAddMap val.generates
  intro X q
  obtain ⟨y,rfl⟩ := val.full q
  rw [law.lifts, RightAct.act_one_app]
  exact id

variable [Division] {d e : Type} [Fintype d] [Fintype e]
  {B : Diagram e S.B} {W : S.Bundle} {κ : Type}
  (T : Train p m c d B W κ)
  {F : Frame d B W.inB κ}

def Ready : Prop :=
  ∀ {V} (f : Division.Arrow 0 V), ∀ᶠ i in U.f,
    ((T.X i 0).bip (T.X i V)).Rational ((T.X i).rel f).sb

theorem ready_of_hits [BasedTestAPI]
    (val : (m.horiz c).Valid c) (law : m.D.TranslateLaw c)
    {v : Place R} {x : I → ℝ}
    (h : T.Hits (fun i => m.movedMover c v (x i) 1) F) :
    T.Ready := by
  obtain ⟨a, _⟩ := h
  intro V f
  have k := (a.lifts f).recover
  have ev := k.degree.eventually
    (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds (Bundle.d_ne_bot.mpr k.rat))
  filter_upwards [ev] with i hi
  apply reflects val law v (x i)
  apply Bundle.d_ne_bot.mp
  rw [← AddMap.d_relMap]
  exact hi

def excl (j : κ) (i : I) : Probe ((R.ofN (T.wire i)).tensor (T.Y i 0)) :=
  (aid ((R.ofN (T.wire i)).tensor (T.Y i 0)).gen).asRel - T.right j i

def cylinder {L : Shape d e} (K : Pattern L) (j : κ) (i : I) :=
  (Device.event (m.horiz c).F R.nInclT K (T.X i) (T.Y i) (T.wire i)
    (T.left j i) (T.excl j i)).cylinder

variable [Fintype κ] [PencilExtension.{0}] [RelAPI]

theorem sound (ready : T.Ready) {L : Shape d e} (K : Pattern L) (j : κ)
    {f : I → AddMap (m.horiz c).R R}
    {M : ∀ i, (f i).Mover (m.horiz c).F R.nInclT} (ok : ∀ i, (M i).Valid)
    {s : Scalar S} (hs : s.Valid) (hf : F.Valid s)
    (hit : T.Hits M F) :
    Patch.Sound U (fun i => (T.cylinder K j i).patch (M i))
      (F.mass j) (F.degree j L.cost) := by
  obtain ⟨a, l, r⟩ := hit
  apply (event_sound hf hs j a T.ref T.bridge (l j) (r j) K).transport
  have hw := Filter.eventually_all.mpr fun k =>
    Filter.eventually_all.mpr fun z => ready (K.f k z)
  exact hw.mono fun i h => Device.event_match (F := (m.horiz c).F) (G := R.nInclT)
    (m := f i) (M := M i) K (T.X i) (T.Y i) (T.wire i)
    (T.left j i) (T.excl j i) (ok i) h

end OAI.NumberTheory.Langlands.ED.Mix.Train

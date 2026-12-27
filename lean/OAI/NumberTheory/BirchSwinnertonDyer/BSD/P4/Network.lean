module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arena
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic

/-!
# Geometry on integral plots

* `Catalog.arena`, `Short.Panel.Safe.slot`, `.warm`
* `Short.Step.model`: descent of vertical movement
* `Station.HotSeat` concentrated slot

Also internal API on canonical panels (for proofs involving panel-dependent rig
transports).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4
open P2 SharedCat Short Log

variable {α I : Type} {b : Budget α} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {B : α → AxBlock ℝ I}
variable {P Q U : Panel b I} {x y z : OTb b I}
variable {w u v : α → Wrd I}
variable {S : Station R B (.ord b I)}

/-- A regular slot concentrated at the indicated twist. -/
structure Station.HotSeat (S : Station R B (.ord b I))
    (w : α → Wrd I) (x : OTb b I) (P : Panel b I) : Prop where
  slot : S.Slot P.cuts w
  conc : Concentrated (S.slot w P.cuts) x

lemma Station.HotSeat.lit (h : S.HotSeat w x P) : Lit R B w x P := by
  cases P
  exact fun s => (h.slot.test s).conc h.conc

section
variable {M : ModelPlan} {n : ℕ∞} (C : Catalog R M n) (hw : M.OK n b B w)

@[instance_reducible]
def Catalog.arena (hw : M.OK n b B w) : Arena b I where
  T := OTb b I
  W := Ctrl b.u ℝ
  U := Obj (House R b B)
  rays := (Dial.ord b I).rays
  X := C.X b B w
  sheaf := (C.scan hw).pm.toIsSheaf
  k := .id _
  sliced := (C.frame hw).sliced

lemma Catalog.centered : (C.arena hw).Centered hw.margin :=
  fun _ hx => (C.frame hw).toInertia.inZero hx

private lemma cuts_id : P.cuts = P.cuts.map (cutMap (C.arena hw).k) :=
  (List.map_id ..).symm

namespace Short.Panel
include hw

lemma Safe.slot (hp : P.Safe) : (C.station b B).Slot P.cuts w := by
  refine ⟨hw, ?_, fun s => ?_⟩
  · rw [cuts_id C hw]
    exact hp (C.arena hw)
  · have := hp.regular R B s (w s.i)
    rw [P.on_eq] at this
    exact this

variable {p : Cut (OTb b I)}

lemma Guard.model (hg : P.Guard p) : QSlot.Killed ((C.station b B).slot w P.cuts) p := by
  rw [cuts_id C hw]
  exact hg (C.arena hw)

lemma Clears.model (hc : P.Clears p) (hle : x ≤ y) (he : y = x + p.val) :
    IsIso (((C.station b B).slot w P.cuts).map (homOfLE hle)) := by
  rw [cuts_id C hw]
  exact hc.isIso (C.arena hw) hle he

lemma Safe.warm (hp : P.Safe) {V : Set I} (ha : P.Armed V) {v : α → ℝ}
    (hh : Hot v V x hw.margin P.cuts) :
    (C.station b B).HotSeat w x P := by
  refine ⟨hp.slot C hw,?_⟩
  rw [cuts_id C hw]
  exact (C.centered hw).concentrated hp ha hh

lemma Safe.warm_all (hp : P.Safe) (ha : P.Armed Set.univ) :
    (C.station b B).HotSeat w x P :=
  hp.warm C hw ha (Hot.auto x _ _)

end Short.Panel
end

namespace Short

lemma Step.model (h : Step R B x P y Q) (hq : S.Slot Q.cuts w) :
    QSlot.Step (S.X w) x P.cuts y Q.cuts := by
  cases P; cases Q
  refine ⟨sub_nonneg.mpr h.le, fun p hp => hq.scan.killed fun s => ?_⟩
  rw [map_add]
  have he : ∀ hs, (plate s).cut ⟨y-x, sub_nonneg.mpr h.le⟩ =
      ⟨plate s y - plate s x, hs⟩ :=
    fun _ => Subtype.ext ((plate s).sub_apply y x).symm
  have ha := (h.on s (w s.i)).move
  rw [he ha.nonneg]
  exact ha.kills _ (List.mem_map_of_mem hp)

private lemma prepend_move {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Preadditive C] [HasCokernels C]
    {F : T ⥤ C} {d rs ts} (h : QSlot.Move F rs ts d) :
    h.sat.prepend (QSlot.π _ rs) =
      (Sat.ofNat (QSlot.π _ ts)).relax h.nonneg :=
  Sat.ext fun _ _ _ => h.π_sat ..

variable {ps qs : List (Cut (OTb b I))}

lemma Step.rel (h : Step R B x (.ofList ps) y (.ofList qs))
    (hp : S.Slot ps w) (hq : S.Slot qs w) (s : Sonde R b B) :
    (hp.test s).Rel (hq.test s)
      (h.model hq).move.sat (h.on s (w s.i)).move.sat := by
  let f := (h.model hq).move.sat
  let g := (h.on s (w s.i)).move.sat
  apply hp.scan.rel_of_pt hq.scan s
  refine Pt.le_slot (S.scan hp.valid).pm hp.reg (hq.scan.pmSense s).toIsWeak
    (Pt.Flow.trans ((hp.test s).flow (s.rays_tw _)) (g.flow _))
    (Pt.Flow.trans (f.flow _) ((hq.test s).flow (s.rays_tw _))) ?_
  intro a
  rw [hp.test_π s a, ← Sat.pt_prepend, ← Sat.pt_prepend]
  erw [prepend_move (h.model hq).move, prepend_move (h.on s (w s.i)).move]
  exact ((hq.natRel_π s).ofNat.relax _ _ (Txn.fee_iff.mpr ((plate s).sub_apply y x).le)).pt a

end Short

lemma Station.HotSeat.repr (h : S.HotSeat w x P) :
    (reps _).essImage (QSlot.seat (S.X w) x P.cuts) :=
  h.slot.scan.pm.repr h.conc

namespace Short

lemma Step.model_splitMono (h : Step R B x P y Q)
    (hp : S.HotSeat w x P) (hq : S.Slot Q.cuts w)
    (hm : Mono (h.model hq).arrow) :
    IsSplitMono (h.model hq).arrow := by
  let f : QSlot.seat (S.X w) x P.cuts ⟶ (Γ (S.slot w Q.cuts)).obj y := (h.model hq).arrow
  have : Mono f := hm
  exact hq.scan.pm.splitMono hp.repr f

lemma Stripe.model_split (h : Stripe x y P Q U)
    (hp : S.HotSeat w x P) (hq : S.Slot Q.cuts w) (hu : S.Slot U.cuts w) :
    IsSplitMono ((h.fst R B).model hq).arrow ∧
      IsSplitEpi ((h.snd R B).model hu).arrow := by
  have hs := QSlot.Stripe.arrow_ses h hu.reg hp.conc
  have hm := (h.fst R B).model_splitMono hp hq hs.mono
  exact ⟨hm, (ShortComplex.Splitting.ofExactOfRetraction _ hs.exact
    (retraction ((h.fst R B).model hq).arrow) (by simp) hs.epi).isSplitEpi_g⟩

end Short

lemma Station.Has.vote {f : ∀ i, WOp (w i) (u i)} {d}
    (P : Panel b I) (hf : S.Has P.cuts d f) (hle : x + d ≤ y) :
    Vote R B P x y f := by
  cases P
  refine ⟨fun s => ⟨(hf.admits s).heard, ?_⟩⟩
  exact (s.fee (hf.cost s.i)) hle

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer

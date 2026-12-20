module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Tests
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpCut
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box

/-!
# Passing tests to a balanced subobject or quotient
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Ob Arr Filter Topology

variable {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF}

structure Stage (F : W.C.RF) (P : GoodSet) : Prop extends F.SharpRF P where
  massIso (B : Box) : (W.η.arr (F.eval B B.mass)).Iso

lemma WeakRF.stage [SlotTheory] (h : F.WeakRF P) : F.Stage P where
  toSharpRF := h.toSharpRF
  massIso _ := ⟨h.maxEval.eval_mono le_rfl, h.maxEval.eval_epi le_rfl⟩

lemma BaseRF.tapeTest_iso (h : F.BaseRF P) {p q : Nat.Primes} {u v : ℝ}
    (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (W.η.arr (F.tapeTest p q u v)).Iso :=
  W.η.iso_arrT (h.tape.two hp hq ne hu hv)

structure Inj (G : W.C.RF) (m : SlotV → W.C.Arr) : Prop where
  mono (i) : (m i).Mono
  sat (i) : W.Saturated (G.obj i) (m i).im

variable {m : SlotV → W.C.Arr}

lemma Inj.red (k : G.Inj m) (h : F.IsHom G m) (i) (v : W.Place) (d) :
    (v.redArr d (m i)).Mono :=
  v.mono_redArr_of_sat d (h.on i).tgt (k.mono i) (k.sat i)

lemma Stage.pre (g : G.Stage P) (f : F.Formed P)
    (h : F.IsHom G m) (k : G.Inj m) : F.Stage P where
  toRFLaws := f.toRFLaws
  tape := {
    toRadialLaws := f.tape_laws
    neutral := f.neutral
    rank := f.r_T
    two := fun hp hq ne _ _ hu hv =>
      f.tape_iso ((h.tapeSq f.valid g.valid ..).generic_top (f.tapeRank _ _ hu hv)
        ((k.mono _).plus (k.mono _)) (g.tapeTest_iso hp hq ne hu hv)) }
  bundle_S _ _ := f.bundle _
  rank_S := f.r_S
  period hp _ _ _ _ pa :=
    (h.jointSq ..).local_top (f.jointRank pa) (k.red h _ _) (g.period hp pa)
  other _ _ _ hp hq ne _ _ hu :=
    (h.radSq f.valid g.valid ..).local_top (f.radRank ..)
      (k.red h _ _) (g.other _ hp hq ne hu)
  sharp B _ hp _ _ hu := by
    have t := g.sharp B hp hu
    exact t.of_square_sat_mono
      ⟨f.bundle _, f.bundle _, (f.valid.slot _).rad ..,
        (h.radSq f.valid g.valid ..).generic_top (f.radRank ..) (k.mono _) t.generic⟩
      (h.on _) (h.on _) (k.mono _) (k.sat _) (k.sat _) ((h.slot _).rad ..)
  massIso B :=
    (h.evalSq f.valid g.valid ..).generic_top (f.evalRank B) (k.mono _) (g.massIso B)

lemma Stage.post (g : G.Stage P) (f : F.Formed P)
    (h : G.IsHom F m) (k : ∀ i, (m i).Epi) : F.Stage P where
  toRFLaws := f.toRFLaws
  tape := {
    toRadialLaws := f.tape_laws
    neutral := f.neutral
    rank := f.r_T
    two := fun hp hq ne _ _ hu hv =>
      f.tape_iso ((h.tapeSq g.valid f.valid ..).generic_bottom (f.tapeRank _ _ hu hv)
        (k _) (g.tapeTest_iso hp hq ne hu hv)) }
  bundle_S _ _ := f.bundle _
  rank_S := f.r_S
  period hp _ _ _ _ pa :=
    (h.jointSq ..).local_bottom (f.jointRank pa)
      ((Stack.epi_diag_iff _ _ (fun _ => h.on _)).mpr fun _ => k _) (g.period hp pa)
  other _ _ _ hp hq ne _ _ hu :=
    (h.radSq g.valid f.valid ..).local_bottom (f.radRank ..)
      (k _) (g.other _ hp hq ne hu)
  sharp B _ hp _ _ hu := by
    have t := g.sharp B hp hu
    exact t.of_square_epi
      ⟨f.bundle _, f.bundle _, (f.valid.slot _).rad ..,
        (h.radSq g.valid f.valid ..).generic_bottom (f.radRank ..) (k _) t.generic⟩
      (h.on _) (h.on _) (k _) (k _) ((h.slot _).rad ..).symm
  massIso B :=
    (h.evalSq g.valid f.valid ..).generic_bottom (f.evalRank B) (k _) (g.massIso B)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table

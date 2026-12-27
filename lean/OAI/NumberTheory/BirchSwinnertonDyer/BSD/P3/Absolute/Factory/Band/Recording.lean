module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Factory.Encore

/-!
# Rolling to length

This finishes the charts (slot as quotient of the completed, rolled ledger).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute.Factory

open P2 Raw SharedCat Filter
open scoped Cut Classical FastTower

variable {C : P4.Context} {b : Cabin C} {p : Nat.Primes} {D E : Sheet C} {M : FAb}

open scoped FastRoll

variable {m : Mode} {a a' : Wheel C (m.node p)}

namespace Band
variable (S : Band b p M) {P : Runs b.I p}

abbrev box (m : Mode) (P : Runs b.I p) (D : Sheet C) :=
  (S.B.roll m.switch).obj P (tick b p D)

def begin (m : Mode) (hr : b.Room D) (P : Runs b.I p) :
    D.W.obj M.obj ⟶ S.box m P D :=
  S.overture hr P ≫ S.B.start m.switch P (tick b p D)

lemma begin_iso (m : Mode) (hr : b.Room D) (e : P.active = ∅) :
    IsIso (S.begin m hr P) := by
  have := S.overture_iso hr e
  have := S.B.start_iso (t := m.switch) (Or.inr e) (tick b p D)
  unfold begin; infer_instance

@[reassoc] lemma begin_res (m : Mode) (hr : b.Room D) {Q : Runs b.I p} (r : P ≤ Q) :
    S.begin m hr P ≫ (S.B.roll _).res r _ = S.begin m hr Q := by
  rw [begin,Category.assoc,S.B.start_tr,overture_res_assoc]
  rfl

lemma begin_op (m : Mode) (hr : b.Room D) (P) (f : End M) :
    S.begin m hr P ≫ ((S.op f).roll _).app _ _ = D.W.map f.hom ≫ S.begin m hr P := by
  rw [begin, Category.assoc, Ledger.Op.start_roll,← Category.assoc,overture_op,Category.assoc]

variable (h : b.Covers D a.val)

def record : S.box m (floor b p a.val) D ⟶ slot D a M :=
  S.B.desc (fun n => S.sing (encore h n)) (fun e => S.sing_up _ _ (grown_mono D le_rfl e) _)

@[reassoc] lemma ι_record (n) : S.B.ι _ _ _ n ≫ S.record h = S.sing (encore h n) :=
  S.B.ι_desc ..

lemma record_epi : Epi (S.record h) := by
  rw [← Subobject.image_eq_top_iff,S.B.image_roll]
  simpa only [ι_record] using S.encore_span h

lemma begin_record :
    S.begin m h.room _ ≫ S.record h = D.tap a M := by
  rw [begin,Category.assoc,Ledger.start,Category.assoc,ι_record,
    S.sing_up (.refl h) _ (encore h 0).le, sing_entry]

lemma record_op (f : End M) :
    S.record h ≫ (D.V a).map f =
      ((S.op f).roll _).app _ _ ≫ S.record h := by
  refine S.B.roll_ext fun n => ?_
  rw [ι_record_assoc,sing_map,Ledger.Op.ι_roll_assoc,ι_record]

lemma record_pass (h' : b.Covers D a'.val) (r : a ≤ a') :
    S.record h ≫ ride (le_refl D) r M =
      (S.B.roll _).res (floor_le _ _ r) _ ≫ S.record h' := by
  refine S.B.roll_ext fun n => ?_
  rw [ι_record_assoc,S.B.ι_tr_assoc,ι_record]
  exact S.sing_change _ _ _ (grown_mono D r le_rfl) _

open Subobject

abbrev hush (m : Mode) (P : Runs b.I p) (D : Sheet C) (t : Spokes) :=
  ⨆ e ∈ harp b p t, (S.B.roll m.switch).ideal P (tick b p D) e

variable {t : Spokes}

lemma hush_le {U : Subobject (S.box m P D)} :
    S.hush m P D t ≤ U ↔ ∀ n, S.silent P _ t ≤ U.pull (S.B.ι _ _ _ n) := by
  simp only [hush,silent,S.B.ideal_roll,iSup_le_iff,push_le_iff_le_pull]
  exact ⟨fun h n e he => h e he n,fun h e he n => h n e he⟩

lemma record_kernel :
    kernelSubobject (S.record h) = S.hush m _ D a.val := by
  refine le_antisymm (S.B.roll_le (fun n => ?_)) (S.hush_le.mpr (fun n => ?_))
  · rw [← kernel_comp,ι_record,sing_kernel]
    exact S.hush_le.mp le_rfl n
  · rw [← kernel_comp,ι_record,sing_kernel]

lemma silent_up {δ δ' : T b.I p} (e : δ ≤ δ') :
    S.silent P δ t ≤ (S.silent P δ' t).pull (S.B.finish.up P e) :=
  iSup₂_le (fun i hi => push_le_iff_le_pull.mp ((S.B.finish.forward ..).trans
    (le_iSup₂_of_le i hi le_rfl)))

lemma record_act {U : ZoneAt p} (l : (m.node p).Label a.val.face (gleam M a U))
    (r : floor b p a.val ≤ P) (g : Over (P.d (b.axis a.val.root)) U) :
    kernelSubobject (S.record h ≫ D.act a (gleam M a U)) ≤
      (S.hush m P D a.val).pull ((S.B.roll _).res r _) := by
  refine S.B.roll_le fun n => ?_
  rw [← kernel_comp,ι_record_assoc,← pull_comp,S.B.ι_tr,pull_comp]
  let e := next_tr m.switch r (le_refl (tick b p D)) n
  refine ((S.sing_act _ l r g).trans (pull_mono _ (S.silent_up e))).trans ?_
  rw [← pull_comp,Ledger.tr_comp]
  exact pull_mono _ (S.hush_le.mp le_rfl n)

end Band
end BSD.P3.Absolute.Factory

end OAI.NumberTheory.BirchSwinnertonDyer

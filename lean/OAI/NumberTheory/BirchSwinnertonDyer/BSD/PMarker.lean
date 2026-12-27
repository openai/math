module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PSmall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PGuard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Admission

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TowerSetting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Commute

/-! # Markers acting on tower ends

Suppose we have a transfer of global unary operations into shift operations
on a sheaf, which takes shifts avoiding p to invertible directions on a
given tower. Then p-integral markers act on the tower.

When this action is completed, many compatibilities are automatic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

namespace BSD.P2.Realization
open P3 SharedCat Marker TowerEnd Pole

variable (R : Realization) [R.World] (p : Nat.Primes) (x : ℝ)

lemma exists_pMarker :
    ∃ O : Ops Qbar (R.pSmall p x),
      O.map Subtype.val = (R.ops x).pGuard p ∧ O.Laws (PUnitAt p) ∧ O.PGuarded p :=
  Ops.exists_pGuard_sub _ (R.estimates.laws x) fun _ _ _ h => by
    obtain ⟨d,hd,h0,hf⟩ := R.admits_pRepl x h
    exact ⟨d,⟨hd,h0⟩,hf⟩

/-- Global p-integral markers at a single axis. -/
def pMarker : Ops Qbar (R.pSmall p x) :=
  (R.exists_pMarker p x).choose


lemma pMarker_laws : (R.pMarker p x).Laws (PUnitAt p) :=
  (R.exists_pMarker p x).choose_spec.2.1

lemma pMarker_guarded : (R.pMarker p x).PGuarded p :=
  (R.exists_pMarker p x).choose_spec.2.2

lemma pMarker_map_val : (R.pMarker p x).map Subtype.val = (R.ops x).pGuard p :=
  (R.exists_pMarker p x).choose_spec.1

lemma pMarker_val_proj (u I) :
    ((R.pMarker p x).proj u I).val = (R.ops x).proj u I :=
  congrArg (·.proj u I) (R.pMarker_map_val p x)

lemma pMarker_val_repl {u a I} (h : PRepl p u a I) :
    ((R.pMarker p x).repl u a I).val = (R.ops x).repl u a I :=
  (congrArg (·.repl u a I) (R.pMarker_map_val p x)).trans ((R.ops x).pGuard_repl h)

lemma pMarker_val_tay {a} (h : PInt p a) (u d) :
    ((R.pMarker p x).tay u a d).val = (R.ops x).tay u a d :=
  R.pMarker_val_repl p x (.tay _ _ h)

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

section

variable {C : Type*} [Category* C] [Preadditive C] [HasCokernels C]

/-- Unary transfer with invertibility on the tower. -/
structure WindowPort (X : T ⥤ C) (ps : List (Cut T)) where
  fee : Pole → T
  transfer : Sat.Transfer fee (R.sWire x) X
  add (a b) : fee (a+b) ≤ fee a + fee b
  iso {d} : PFee p d → IsoFee X ps (fee d)

namespace WindowPort

variable {R p x} {X : T ⥤ C} {ps qs : List (Cut T)} (L : R.WindowPort p x X ps)

/-- Action of small motions. -/
lemma exists_pFan : ∃ φ, (pFees p).SlotAction L.transfer ps φ :=
  have := (R.binary_sWire x).monic
  (pFees p).exists_slotAction _ _ fun _ => L.iso

def pFan : R.pSmall p x →+* TowerEnd X ps :=
  L.exists_pFan.choose

lemma slotAction : (pFees p).SlotAction L.transfer ps L.pFan :=
  L.exists_pFan.choose_spec

/-- Action of markers. -/
def ops : Ops Qbar (TowerEnd X ps) :=
  (R.pMarker p x).map L.pFan

lemma laws : L.ops.Laws (PUnitAt p) :=
  (R.pMarker_laws p x).map L.pFan

lemma simulates {d} (f : Sat (R.sWire x) (R.sWire x) d) (hd : PFee p d) :
    Simulates (L.pFan (pSmallOfSat f hd)) (L.transfer.app f) :=
  L.slotAction.simulates _ _


lemma simulates_motion {d} (f : Sat (R.sWire x) (R.sWire x) d) (hd : PFee p d)
    {a : R.pSmall p x} (hf : f.motion = a.val) :
    Simulates (L.pFan a) (L.transfer.app f) :=
  (show pSmallOfSat f hd = a from Subtype.ext hf) ▸ L.simulates f hd

lemma simulates_repl {u a I} (ha : PRepl p u a I) {d} (f) (hd : PFee p d)
    (hf : f.motion = (R.ops x).repl u a I) :
    Simulates (L.ops.repl u a I) (L.transfer.app (d := d) f) :=
  L.simulates_motion f hd (hf.trans (R.pMarker_val_repl p x ha).symm)

lemma simulates_proj (u I) {d} (f) (hd : PFee p d)
    (hf : f.motion = (R.ops x).proj u I) :
    Simulates (L.ops.proj u I) (L.transfer.app (d := d) f) :=
  L.simulates_motion f hd (hf.trans (R.pMarker_val_proj p x u I).symm)

lemma commSat {e} (g : Sat X X e) (h : ∀ d f, (L.transfer.app (d := d) f).Commutes g)
    (a : R.pSmall p x) :
    CommSat (L.pFan a) g :=
  L.slotAction.commSat g a fun _ _ _ _ => h _ _

lemma commSat_app {e} (g : Sat (R.sWire x) (R.sWire x) e)
    (a : R.pSmall p x) (hc : Commute a.val g.motion) :
    CommSat (L.pFan a) (L.transfer.app g) :=
  have := (R.binary_sWire x).monic
  L.slotAction.commSat_app L.add g a hc


end WindowPort

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Comm.symm {X : T ⥤ C} {ps qs}
    {a : TowerEnd X ps} {b : TowerEnd X qs} (h : Comm a b) : Comm b a :=
  fun _ _ _ => (h _ _ _).symm

def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.commRing {X : T ⥤ C} {qs} (ps) (b : TowerEnd X qs) :
    Subring (TowerEnd X ps) where
  carrier := {a | Comm a b}
  zero_mem' _ _ _ := by rw [_root_.map_zero]; exact Commute.zero_left _
  one_mem' _ _ _ := by rw [map_one]; exact Commute.one_left _
  add_mem' h k _ _ _ := by rw [map_add]; exact (h ..).add_left (k ..)
  neg_mem' h _ _ _ := by rw [map_neg]; exact (h ..).neg_left
  mul_mem' h k _ _ _ := by rw [map_mul]; exact (h ..).mul_left (k ..)

end

universe h
variable {R p x}
  {I : Type} [Finite I] [LinearOrder I]
  {W : Type} [AddCommGroup W] [PartialOrder W]
  {M : Type*} [Category.{h} M] [Preadditive M]
  {C : Type*} [Category* C] [Abelian C] [LengthInf C]
  {P : Obj M ⥤ C} [P.Additive] {r : RayData I W T}
  {X : Sh I T (Obj M)} {ps : List (Cut T)}
  {L : R.WindowPort p x X ps}
  {H : WindowHub p} {A : WindowActions p (TowerEnd X ps)}


/-- Completed actions on a window tower. -/
structure Broadcast (r : RayData I W T) (P : Obj M ⥤ C) [P.Additive]
    (H : WindowHub p) (L : R.WindowPort p x X ps)
    (A : WindowActions p (TowerEnd X ps)) : Prop where
  setting : Setting r P X
  regular : QSlot.Regular X ps
  rep : letI := TowerEnd.rank P X ps; H.Rep A
  marker : A.marker = L.ops

namespace Broadcast

variable (h : Broadcast r P H L A)
include h

lemma laws : A.Laws :=
  letI := TowerEnd.rank P X ps
  h.rep.laws

lemma countable : letI := TowerEnd.rank P X ps; A.time.IsCountablyAdditive :=
  letI := TowerEnd.rank P X ps
  h.rep.countable

lemma late : letI := TowerEnd.rank P X ps; A.Late :=
  letI := TowerEnd.rank P X ps
  h.rep.late

lemma guarded : A.marker.PGuarded p := by
  rw [h.marker]
  exact (R.pMarker_guarded ..).map _

lemma simulates_repl {u a I} (ha : PRepl p u a I) {d} (f) (hd : PFee p d)
    (hf : f.motion = (R.ops x).repl u a I) :
    Simulates (A.marker.repl u a I) (L.transfer.app (d := d) f) := by
  rw [h.marker]
  exact L.simulates_repl ha f hd hf

lemma simulates_proj (u I) {d} (f) (hd : PFee p d)
    (hf : f.motion = (R.ops x).proj u I) :
    Simulates (A.marker.proj u I) (L.transfer.app (d := d) f) := by
  rw [h.marker]
  exact L.simulates_proj _ _ f hd hf


/-- Closed subrings containing markers contain everything. -/
lemma all (S : Subring (TowerEnd X ps))
    (hs : letI := TowerEnd.rank P X ps; IsClosed (S : Set (TowerEnd X ps)))
    (hm : ∀ u a I, L.ops.repl u a I ∈ S) (k) : A.eval k ∈ S := by
  let := TowerEnd.rank P X ps
  rw [← h.marker] at hm
  obtain ⟨φ,hφ,rfl⟩ := h.rep
  rw [WindowActions.map_eval]
  exact H.all (S := S.comap φ) (hs.preimage hφ) hm _

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]

/-- Sat commuting with transfers commutes with all operators. -/
lemma commSat {e} (g : Sat X X e)
    (hc : ∀ d f, (L.transfer.app (d := d) f).Commutes g) (k) :
    CommSat (A.eval k) g :=
  h.all (commSatRing ps g) (h.setting.isClosed_commSat h.regular g)
    (fun _ _ _ => L.commSat g hc _) k

lemma comm_of_commSat {qs} (hr : QSlot.Regular X (ps ++ qs)) (b : TowerEnd X qs)
    (hc : ∀ d f, CommSat b (L.transfer.app (d := d) f)) (k) :
    Comm (A.eval k) b := by
  let := TowerEnd.rank P X ps
  let := TowerEnd.rank P X qs
  exact h.all (commRing ps b)
    ((h.setting.isClosed_comm hr).preimage (continuous_id.prodMk continuous_const))
    (fun _ _ _ => L.slotAction.comm b (fun _ _ _ => hc _ _) _) k


/-- Two transfers commuting ⇒ two broadcasts commuting. -/
lemma comm {p' qs y} {K : R.WindowPort p' y X qs}
    {H' : WindowHub p'} {B : WindowActions p' (TowerEnd X qs)}
    (h' : Broadcast r P H' K B) (hr : QSlot.Regular X (ps ++ qs))
    (hc : ∀ d e f g, (L.transfer.app (d := d) f).Commutes (K.transfer.app (d := e) g))
    (k l) : Comm (A.eval k) (B.eval l) :=
  h.comm_of_commSat hr _ (fun _ _ => h'.commSat _ (fun _ _ => (hc ..).symm) l) k

end Broadcast

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
  {J : Type} [Finite J] [LinearOrder J]
  {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [IsDirectedOrder V]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {N : Type*} [Category.{h} N] [Preadditive N]
  {D : Type*} [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj N ⥤ D} [Q.Additive] {s : RayData J V U}
  {Y : Sh J U (Obj N)} {qs : List (Cut U)}
  {F : Obj M ⥤ Obj N} {τ : TMap T U} {S : Txn F τ X Y}

omit [P.Additive] [Q.Additive] in
lemma WindowPort.towerRel (L : R.WindowPort p x X ps) (K : R.WindowPort p x Y qs)
    (ok : S.Sound r s P Q)
    (hc : ∀ d f, S.Rel S (L.transfer.app (d := d) f) (K.transfer.app f))
    (a : R.pSmall p x) :
    S.TowerRel (L.pFan a) (K.pFan a) := by
  obtain ⟨d,hd,f,rfl⟩ := exists_ofSat a
  exact ok.simulates (L.simulates f hd) (K.simulates f hd) (hc d f) (L.iso hd)


lemma Broadcast.towerRel {K : R.WindowPort p x Y qs}
    {B : WindowActions p (TowerEnd Y qs)}
    (h : Broadcast r P H L A) (h' : Broadcast s Q H K B)
    (ok : S.Sound r s P Q)
    (hc : ∀ d f, S.Rel S (L.transfer.app (d := d) f) (K.transfer.app f)) :
    A.Rel B S.TowerRel := by
  let := TowerEnd.rank P X ps
  let := TowerEnd.rank Q Y qs
  have := ok.carries.add
  refine h.rep.rel h'.rep (S.towerRing ps qs) (ok.isClosed ps qs) ?_
  rw [h.marker,h'.marker]
  exact fun _ _ _ => L.towerRel K ok hc _

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer

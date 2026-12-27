module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Distance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Drain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# At a single slice

If a global operation can be repaid on a single cut, then on high
sections of the ambient object we obtain a drain: a right inverse
up to shift by that cut.

Includes API for passage from the ambient object to quotient slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 Filter

variable {I α : Type} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T} {S : Station R B D}
variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}


variable {ps : List (Cut T)} {a d e : T}

namespace Bare

variable (R B D x)

/-- Bare inclusion. -/
abbrev up (h : d ≤ e) : Bare R B D x d ⟶ Bare R B D x e :=
  Scan.up _ _ h

/-- Quotient projection. -/
abbrev into (ps : List (Cut T)) (d : T) : Bare R B D x d ⟶ cabin R B D ps x d :=
  Scan.natApp _ (fun s => s.sense.π _ _) d

lemma up_self : up R B D x (le_refl d) = 𝟙 _ :=
  funext fun _ => CategoryTheory.Functor.map_id ..

@[reassoc] lemma up_comp (h : a ≤ d) (k : d ≤ e) :
    up R B D x h ≫ up R B D x k = up R B D x (h.trans k) :=
  funext fun s => ((Γ (s.sense.X (x s.i))).map_comp (homOfLE ((s.tw D).monotone h))
    (homOfLE ((s.tw D).monotone k))).symm

end Bare


namespace Station

abbrev wireRig (S : Station R B D) {x} (hx : S.Valid x) (d : T) :
    Rig (saw ..) (Bare R B D x d) := (S.scan hx).rig d

lemma lift_up (hx : S.Valid x) (h : d ≤ e) :
    (S.wireRig hx d).Lift (S.wireRig hx e) (Bare.up R B D x h) :=
  (S.scan hx).lift_up h

lemma lse_up (hx : S.Valid x) (h : d = e) :
    (S.wireRig hx d).LSE (S.wireRig hx e) (Bare.up R B D x h.le) := by
  subst e
  rw [Bare.up_self]
  exact (S.wireRig hx d).lIso_refl.lse

namespace Slot

variable (hx : S.Slot ps x)

lemma ap_into (d : T) :
    (S.wireRig hx.valid d).ap (hx.rig d) ((Γmap (QSlot.π (S.X x) ps)).app d) =
      Bare.into R B D x ps d :=
  (S.scan hx.valid).ap_nat hx.scan hx.natRel_π d

lemma lift_into (d : T) :
    (S.wireRig hx.valid d).Lift (hx.rig d) (Bare.into R B D x ps d) :=
  ⟨_, hx.ap_into d⟩

lemma lse_into :
    ∀ᶠ d in D.rays.high, (S.wireRig hx.valid d).LSE (hx.rig d) (Bare.into R B D x ps d) := by
  filter_upwards [(S.scan hx.valid).pm.splitEpi_high hx.reg] with d hd
  rw [← hx.ap_into]
  exact Rig.lse_ap ..

include hx in
lemma up_into {p : Cut T} (hp : p ∈ ps) (h : a ≤ d) (eq : a = d - p) :
    Bare.up R B D x h ≫ Bare.into R B D x ps d = 0 := by
  subst a
  rw [← hx.ap_into, Bare.up, ← (S.scan hx.valid).ap_up, ← Rig.ap_comp,
    QSlot.Γmap_π_kills (S.X x) ps d p hp, Rig.ap_zero]

end Slot


namespace Has

variable (hf : S.Has [] 0 f)

/-- The play on bare wires. -/
abbrev act (d : T) : Bare R B D x d ⟶ Bare R B D y d :=
  hf.pledge.play d

lemma ap_act (d : T) :
    (S.wireRig hf.src.valid d).ap (S.wireRig hf.tgt.valid d)
      ((Γmap (S.evalX0 f)).app d) = hf.act d :=
  hf.pledge.ap hf d

@[reassoc] lemma up_act (h : a ≤ d) :
    Bare.up R B D x h ≫ hf.act d = hf.act a ≫ Bare.up R B D y h :=
  (hf.pledge.arrow.pre h _).trans (hf.pledge.arrow.post _ h).symm

variable (hx : S.Slot ps x) (hy : S.Slot ps y)

abbrev actSlot (d : T) : cabin R B D ps x d ⟶ cabin R B D ps y d :=
  (hf.qslot hx hy).pledge.play d

lemma ap_actSlot (d : T) :
    (hx.rig d).ap (hy.rig d)
      ((Γmap (QSlot.map ps (S.evalX0 f))).app d) = hf.actSlot hx hy d := by
  rw [hf.evalX0_qslot hx hy]
  exact (hf.qslot hx hy).pledge.ap (hf.qslot hx hy) d

@[reassoc] lemma into_act (d : T) :
    Bare.into R B D x ps d ≫ hf.actSlot hx hy d =
      hf.act d ≫ Bare.into R B D y ps d := by
  rw [← hf.ap_actSlot, ← hf.ap_act, ← hx.ap_into, ← hy.ap_into, ← Rig.ap_comp,
    ← Rig.ap_comp, ← NatTrans.comp_app, ← NatTrans.comp_app, ← Γmap_comp, ← Γmap_comp,
    QSlot.π_map]

variable {P : Sonde R b B → Prop} {q : Toll b}

lemma repays (nz : ∀ i, q.val i ≠ 0) (hp : Sonde.Hits P)
    (mono : ∀ d s, P s → Mono (hf.actSlot hx hy d s))
    (h : ∀ᶠ d in D.rays.high, (hx.rig d).Settles (hy.rig d) q (hf.actSlot hx hy d)) :
    S.Repays ps q f :=
  ⟨hf,hx.scan.invertible_of_settles hy.scan nz hp _ (hf.ap_actSlot hx hy) mono h⟩

include hf hx hy in
lemma repays_iff :
    S.Repays ps q f ↔ q.sh.Invertible (S.eval0 ps f) := by
  rw [← hf.evalX0_qslot hx hy]
  exact ⟨Repays.inv,fun h => ⟨hf,h⟩⟩

end Has


namespace Repays
open Preadditive

private lemma drain_aux {C : Type*} [Category* C] [Abelian C]
    (q : CatCenter C) {X Y X' Y' Yl : C} (m : X ⟶ Y) (u : Yl ⟶ Y)
    (n : X' ⟶ Y') (s : X ⟶ X') (t : Y ⟶ Y')
    (sq : m ≫ t = s ≫ n)
    (inv : q.Invertible n)
    (ex : ExactPair u t) (mono : Mono u) (split : IsSplitEpi s) :
    ∃ c d, (c ≫ m) + (d ≫ u) = q.app Y := by
  obtain ⟨i,_,hi⟩ := inv
  let c := t ≫ i ≫ section_ s
  have z : (q.app Y - c ≫ m) ≫ t = 0 := by
    rw [sub_comp, sub_eq_zero, Category.assoc, sq]
    simpa [c, hi] using (q.naturality t).symm
  exact ⟨c, ex.lift _ z, by rw [ExactPair.lift_f]; abel⟩

variable {q : Toll b}
variable {p : Cut T} (hr : S.Repays [p] q f)

include hr

private lemma drain_int (d : T)
    (split : IsSplitEpi ((Γmap (QSlot.π (S.X x) [p])).app d))
    (reg : QSlot.Reg (S.X y) p) :
    ∃ c d', (c ≫ (Γmap (S.evalX0 f)).app d) + (d' ≫ QSlot.inc (Γ (S.X y)) p d) =
      q.center.onObj.app _ := by
  apply drain_aux _ _ _ ((Γmap (QSlot.map [p] (S.evalX0 f))).app d) _ _ _ _
    (reg.exact_sections d) (reg.sections d) split
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Γmap_comp, ← Γmap_comp, QSlot.π_map]
  · exact (hr.inv.map q.center.onObj.onSh_pairs).map (F := (evaluation T _).obj d) (fun _ => rfl)


lemma drain (regx : QSlot.Regular (S.X x) [p]) (regy : QSlot.Regular (S.X y) [p]) :
    ∀ᶠ d in D.rays.high, ∀ a, ∀ h : a ≤ d, a = d - p.val →
      (S.wireRig hr.has.src.valid d).Drain (S.wireRig hr.has.tgt.valid a)
        (S.wireRig hr.has.tgt.valid d) q (hr.has.act d) (Bare.up R B D y h) (𝟙 _) := by
  filter_upwards [(S.scan hr.has.src.valid).pm.splitEpi_high regx] with d hd a h eq
  subst a
  obtain ⟨c,d',e⟩ := hr.drain_int d hd regy.head
  refine ⟨_,_,Rig.lift_ap _ _ c,Rig.lift_ap _ _ d',?_⟩
  rw [← hr.has.ap_act, Bare.up, ← (S.scan hr.has.tgt.valid).ap_up, ← Rig.ap_comp,
    ← Rig.ap_comp, ← Rig.ap_add, Category.id_comp]
  exact (congrArg ((S.wireRig hr.has.tgt.valid d).ap _) e).trans (Rig.ap_toll ..)

end Repays
end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

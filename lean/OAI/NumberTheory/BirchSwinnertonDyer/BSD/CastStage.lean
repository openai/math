module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Dab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Replace

/-!
# Calculating stagewise through glass changes

Cast via quotient comparison is an instance of transport along a Dab.
Includes:

* Cast through successive coefficient changes (Sat and Hom).
* Compatibility with restriction.
* `WX.evalG` rules (composition, descent, further changes).
* `WX.runG`: also allowing words and slots which are **not**
  integral sensor-valid: run a *global* operation, then pass
  to the quotient. Agrees with evalG on sensor-valid slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

namespace BSD.P2.Txn

variable {I T : Type*} [Finite I] [LinearOrder I]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

lemma canonCast_eq {F : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : Sh I T C} {U V : Sh I T D} {ps qs} {d}
    (x : (Sh.push F).obj X = U) (y : (Sh.push F).obj Y = V)
    (f : Sat (QSlot X ps) (QSlot Y qs) d) :
    canonCast x y f =
      ((Dab.canon x).slot ps).sat ((Dab.canon y).slot qs) f := by
  subst U V
  symm
  apply (Dab.sat_eq ..).mpr
  simp only [Dab.iso_slot_canon, eqToIso_refl, Iso.trans_refl]
  exact (Sat.pushSlot_eq ..).mp rfl


lemma canonCast_identity {F : C ⥤ C} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : F = 𝟭 C)
    {X Y : Sh I T C} {ps qs} {d}
    (x : (Sh.push F).obj X = X) (y : (Sh.push F).obj Y = Y)
    (f : Sat (QSlot X ps) (QSlot Y qs) d) :
    canonCast x y f = f := by
  subst F
  exact Sat.id_pushSlot _

open QSlot
variable {F : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : Sh I T C} {U V : Sh I T D} {ps qs : List (Cut T)} {d : T}
    (x : (Sh.push F).obj X = U) (y : (Sh.push F).obj Y = V)

lemma canonCast_descend (f : Sat (QSlot X ps) (QSlot Y ps) d)
    (hx : Restr X ps qs) (hy : Restr Y ps qs) :
    canonCast x y (f.descend hx hy) =
      (canonCast x y f).descend ((Dab.canon x).restrict hx) ((Dab.canon y).restrict hy) := by
  rw [canonCast_eq, canonCast_eq]
  exact Dab.sat_descend ..

lemma canonCast_qslot (f : Sat X Y d) (ps) :
    canonCast x y (f.qslot ps) =
      (canonCast x y (ps := []) (qs := []) f).qslot ps := by
  rw [canonCast_eq, canonCast_eq, Dab.slot_nil, Dab.slot_nil]
  exact Dab.sat_slot ..

abbrev canonMap (f : QSlot X ps ⟶ QSlot Y qs) :=
  (canonCast x y (.ofNat f)).nat

lemma canonMap_eq (f : QSlot X ps ⟶ QSlot Y qs) :
    canonMap x y f = ((Dab.canon x).slot ps).map ((Dab.canon y).slot qs) f := by
  rw [canonMap, canonCast_eq, Dab.sat_ofNat, Sat.nat_ofNat]

lemma canonMap_res (h : Restr X ps qs) :
    canonMap x x (res _ _ _ h) = res _ _ _ ((Dab.canon x).restrict h) := by
  rw [canonMap_eq]
  exact Dab.map_res ..

lemma canonMap_π (ps) :
    canonMap x x (ps := []) (π X ps) = π U ps := by
  rw [canonMap_eq, Dab.slot_nil]
  exact Dab.map_π ..

lemma canonCast_trans {E : Type*} [Category* E] [Abelian E]
    {G : D ⥤ E} [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {H : C ⥤ E} [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {A B : Sh I T E} (u : (Sh.push G).obj U = A) (v : (Sh.push G).obj V = B)
    (e : H = F ⋙ G) (f : Sat (QSlot X ps) (QSlot Y qs) d) :
    canonCast (Sh.push_comp_eq e x u) (Sh.push_comp_eq e y v) f =
      canonCast u v (canonCast x y f) := by
  rw [canonCast_eq, canonCast_eq, canonCast_eq]
  exact Dab.canon_comp_slot_sat x y u v e f

end BSD.P2.Txn

namespace BSD.P4.WX
open P2 QSlot

variable {C : Context} {W : WX C} {d e : W.T}

/-- Coefficient-change comparison (extension k). -/
abbrev castX (W : WX C) (g : Glass C.R) (k : g.Over) (w) :
    Dab (k.change W) (W.XG g w) (W.XG (g.trans k) w) :=
  Dab.canon (W.XG_trans ..).symm

namespace Tray
variable (x y : W.Tray) (g : Glass C.R) (k : g.Over)

/-- Corresponding Dab on slots. -/
abbrev castSlot (x : W.Tray) (g : Glass C.R) (k : g.Over) :=
  (W.castX g k x.w).slot x.ps

lemma moreSlot_cast :
    x.moreSlot g k = (x.castSlot g k).txn :=
  (Dab.txn_slot_canon ..).symm

lemma castSat_dab (f : Sat (x.slotG g) (y.slotG g) d) :
    x.castSat y g k f = (x.castSlot g k).sat (y.castSlot g k) f :=
  Txn.canonCast_eq ..


lemma castSat_nat (f : Sat (x.slotG g) (y.slotG g) 0) :
    x.castHom y g k f.nat = (x.castSat y g k f).nat := by
  rw [castHom, Sat.ofNat_nat]

lemma castHom_dab (f : x.slotG g ⟶ y.slotG g) :
    x.castHom y g k f = (x.castSlot g k).map (y.castSlot g k) f := by
  exact Txn.canonMap_eq ..

lemma castSat_identity (f : Sat (x.slotG g) (y.slotG g) d) :
    x.castSat y g (.id _) f = f :=
  Txn.canonCast_identity (Glaze.Chg.id_change _ W) _ _ _

lemma castHom_identity (f : x.slotG g ⟶ y.slotG g) :
    x.castHom y g (.id _) f = f := by
  rw [castHom, castSat_identity, Sat.nat_ofNat]

lemma castSat_trans (l : k.Over) (f : Sat (x.slotG g) (y.slotG g) d) :
    x.castSat y g (k.trans l) f = x.castSat y (g.trans k) l (x.castSat y g k f) := by
  exact Txn.canonCast_trans (W.XG_trans g k x.w).symm (W.XG_trans g k y.w).symm
    (W.XG_trans (g.trans k) l x.w).symm (W.XG_trans (g.trans k) l y.w).symm (k.comp_change l W).symm f

lemma castHom_trans (l : k.Over) (f : x.slotG g ⟶ y.slotG g) :
    x.castHom y g (k.trans l) f = x.castHom y (g.trans k) l (x.castHom y g k f) := by
  rw [castHom, castSat_trans]
  exact (x.castSat_nat y (g.trans k) l _).symm

lemma castSat_zero :
    x.castSat y g k (d := d) 0 = 0 := by
  rw [castSat_dab, Dab.sat_zero]

end Tray

/-! ## Cast in word/list notation -/

variable {x y : W.α → Wrd W.I}
variable {ps qs : List (Cut W.T)}
variable (g : Glass C.R) (k : g.Over)

abbrev castEval (f : Sat (QSlot (W.XG g x) ps) (QSlot (W.XG g y) qs) d) :
    Sat (QSlot (W.XG (g.trans k) x) ps) (QSlot (W.XG (g.trans k) y) qs) d :=
  (W.shelf ps x).castSat (W.shelf qs y) g k f

abbrev castMap (f : QSlot (W.XG g x) ps ⟶ QSlot (W.XG g y) qs) :
    QSlot (W.XG (g.trans k) x) ps ⟶ QSlot (W.XG (g.trans k) y) qs :=
  (W.shelf ps x).castHom (W.shelf qs y) g k f

abbrev castEvalX (f : Sat (W.XG g x) (W.XG g y) d) :=
  castEval g k (ps := []) (qs := []) f

lemma castEval_qslot (f : Sat (W.XG g x) (W.XG g y) d) (ps) :
    castEval g k (f.qslot ps) = (castEvalX g k f).qslot ps := by
  exact Txn.canonCast_qslot (W.XG_trans ..).symm (W.XG_trans ..).symm f ps

lemma castMap_π (w : W.α → Wrd W.I) (ps) :
    castMap g k (ps := []) (π (W.XG g w) ps) = π (W.XG (g.trans k) w) ps := by
  exact Txn.canonMap_π (W.XG_trans ..).symm ps

lemma castRestr (h : Restr (W.XG g x) ps qs) :
    Restr (W.XG (g.trans k) x) ps qs :=
  (W.castX g k x).restrict h

lemma castMap_res (h : Restr (W.XG g x) ps qs) :
    castMap g k (res _ _ _ h) =
      res _ _ _ (castRestr g k h) := by
  exact Txn.canonMap_res (W.XG_trans g k x).symm h

lemma castEval_descend (f : Sat (QSlot (W.XG g x) ps) (QSlot (W.XG g y) ps) d)
    (hx : Restr (W.XG g x) ps qs) (hy : Restr (W.XG g y) ps qs) :
    castEval g k (f.descend hx hy) =
      (castEval g k f).descend (castRestr g k hx) (castRestr g k hy) := by
  exact Txn.canonCast_descend (W.XG_trans g k x).symm (W.XG_trans g k y).symm f hx hy

/-! ## evalG -/

variable {f f' : ∀ i, WOp (x i) (y i)}
variable {z : W.α → Wrd W.I} {j : ∀ i, WOp (y i) (z i)}

lemma evalG_clear : W.evalG (.clear _) ps d f = W.station.eval ps d f :=
  Tray.castSat_identity ..

lemma cast_evalG : castEval g k (W.evalG g ps d f) = W.evalG (g.trans k) ps d f :=
  (Tray.castSat_trans _ _ (.clear _) g k _).symm

lemma evalG_id (hx : W.station.Slot ps x) :
    W.evalG g ps 0 (fun i => WOp.id (x i)) = .id _ := by
  rw [evalG, hx.eval_id]
  exact Tray.castSat_id ..

lemma evalG_relax (hf : W.station.Has ps d f) (le : d ≤ e) :
    (W.evalG g ps d f).relax le = W.evalG g ps e f := by
  rw [evalG, evalG, hf.eval_relax le]
  exact (Tray.castSat_relax ..).symm

lemma evalG_comp (hf : W.station.Has ps d f) (hj : W.station.Has ps e j) :
    (W.evalG g ps d f).comp (W.evalG g ps e j) =
      W.evalG g ps (d+e) (fun i => (f i).comp (j i)) := by
  unfold evalG
  rw [hf.eval_comp hj]
  exact (Tray.castSat_comp ..).symm

lemma evalG_eq {l} (hf : W.station.Works l d f) (hf' : W.station.Works l d f')
    (he : ∀ i p a, (l.key i).Labels a → (f i).mat p a = (f' i).mat p a) :
    W.evalG g (l.cuts W.dial) d f = W.evalG g (l.cuts W.dial) d f' := by
  rw [evalG, evalG, hf.eval_eq hf' he]

lemma evalG_zero {l} (hf : W.station.Works l d f)
    (he : ∀ i p a, (l.key i).Labels a → (f i).mat p a = 0) :
    W.evalG g (l.cuts W.dial) d f = 0 := by
  rw [evalG, hf.eval_zero he]
  exact Tray.castSat_zero ..

lemma restrG (hx : W.station.Slot qs x) (h : W.station.Restr ps qs) :
    Restr (W.XG g x) ps qs :=
  (W.castX (.clear _) g x).restrict (hx.restr h)

lemma evalG_descend (hf : W.station.Has ps d f)
    (hx : W.station.Slot qs x) (hy : W.station.Slot qs y)
    (h : W.station.Restr ps qs) :
    (W.evalG g ps d f).descend (restrG g hx h) (restrG g hy h) = W.evalG g qs d f := by
  refine (castEval_descend (.clear _) g (W.station.eval ps d f)
    (hx.restr h) (hy.restr h)).symm.trans ?_
  exact congrArg (castEval (.clear _) g) (hf.eval_descend hx hy h)

abbrev bareG (W : WX C) (g : Glass C.R) (d : W.T)
    {x y : W.α → Wrd W.I} (f : ∀ i, WOp (x i) (y i)) :
    Sat (W.XG g x) (W.XG g y) d :=
  W.evalG g [] d f

lemma bareG_qslot (hf : W.station.Has [] d f)
    (hx : W.station.Slot ps x) (hy : W.station.Slot ps y) :
    (W.bareG g d f).qslot ps = W.evalG g ps d f := by
  refine (castEval_qslot (.clear _) g (W.station.evalX d f) ps).symm.trans ?_
  exact congrArg (castEval (.clear _) g) (hf.evalX_qslot hx hy)

/-! ## Running on any slot -/

/-- Run with no markers first (asks only for valid words), then
pass to slot. Useful e.g. with rational leg marks, which without
going to a rational glass may not be sensor-valid. -/
abbrev runG (W : WX C) (g : Glass C.R) (ps : List (Cut W.T)) (d : W.T)
    {x y : W.α → Wrd W.I} (f : ∀ i, WOp (x i) (y i)) :=
  (W.bareG g d f).qslot ps

lemma runG_eq (hf : W.station.Has [] d f)
    (hx : W.station.Slot ps x) (hy : W.station.Slot ps y) :
    W.runG g ps d f = W.evalG g ps d f :=
  bareG_qslot g hf hx hy

lemma runG_descend (hx : Restr (W.XG g x) ps qs) (hy : Restr (W.XG g y) ps qs) :
    (W.runG g ps d f).descend hx hy = W.runG g qs d f :=
  Sat.descend_qslot ..

lemma cast_bareG : castEvalX g k (W.bareG g d f) = W.bareG (g.trans k) d f :=
  cast_evalG g k (ps := [])

lemma cast_runG : castEval g k (W.runG g ps d f) = W.runG (g.trans k) ps d f := by
  rw [runG, castEval_qslot, cast_bareG]

lemma bareG_id (hx : W.Valid x) :
    W.bareG g 0 (fun i => WOp.id (x i)) = .id _ :=
  evalG_id g (W.station.slotNil hx)

lemma bareG_comp (hf : W.station.Has [] d f) (hj : W.station.Has [] e j) :
    (W.bareG g d f).comp (W.bareG g e j) =
      W.bareG g (d+e) (fun i => (f i).comp (j i)) :=
  evalG_comp g hf hj

lemma bareG_relax (hf : W.station.Has [] d f) (le : d ≤ e) :
    (W.bareG g d f).relax le = W.bareG g e f :=
  evalG_relax g hf le

lemma bareG_eq (hf : W.station.Works .glob d f) (hf' : W.station.Works .glob d f')
    (he : ∀ i p a, (f i).mat p a = (f' i).mat p a) :
    W.bareG g d f = W.bareG g d f' := by
  have h := evalG_eq g hf hf' (fun i p a _ => he i p a)
  rw [Gate.cuts_glob] at h
  exact h

lemma runG_id (hx : W.Valid x) :
    W.runG g ps 0 (fun i => WOp.id (x i)) = .id _ := by
  rw [runG, bareG_id g hx, Sat.id_qslot]

lemma runG_comp (hf : W.station.Has [] d f) (hj : W.station.Has [] e j) :
    (W.runG g ps d f).comp (W.runG g ps e j) =
      W.runG g ps (d+e) (fun i => (f i).comp (j i)) := by
  unfold runG
  rw [← Sat.comp_qslot, bareG_comp g hf hj]

lemma runG_relax (hf : W.station.Has [] d f) (le : d ≤ e) :
    (W.runG g ps d f).relax le = W.runG g ps e f := by
  unfold runG
  rw [← Sat.relax_qslot, bareG_relax g hf le]

lemma runG_congr (hf : W.station.Works .glob d f) (hf' : W.station.Works .glob d f')
    (he : ∀ i p a, (f i).mat p a = (f' i).mat p a) :
    W.runG g ps d f = W.runG g ps d f' := by
  unfold runG
  rw [bareG_eq g hf hf' he]

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer

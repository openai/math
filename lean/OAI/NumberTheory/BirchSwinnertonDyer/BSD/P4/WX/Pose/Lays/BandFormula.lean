module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Frost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lit

/-!
# Band formulas for Betti and unary operations at one star

For switch, reset etc. formulas see the general `Sail.onR`.
Here:
* Betti formulas on the arch bands.
* Unary operations (same endpoints case).

In each case it is a single WOp on the marked slot.
Given at *any* cap for the starting depth, as well as
in the standard boxB convention.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays

open P2 SharedCat _root_.CategoryTheory CategoryTheory

attribute [local irreducible] Γ Γmap

variable {C : Context} {W : WX C} [Nonempty W.α]
variable {p : W.Pose} {X : W.α → Ribbon}
variable {a : W.Cap}

section Unary

variable {x y : W.α → Wrd Unit}
variable (tx : p.Lays (fun i => (X i).tag (x i)))
variable (ty : p.Lays (fun i => (X i).tag (y i)))
variable (light : W.b.Light)
variable {f} (hf : Wrd.UnaryCtrl W.b.u x y f)

include light hf

omit [Nonempty W.α] in
lemma snip_unarySat_eq (v t) :
    (tx.unarySat ty f).snip (W.pin p.root v t) (W.pin p.root v t) =
      tx.frostSat ty v t (p.unary f) :=
  tx.snip_unarySat ty light hf v t

variable (v : W.Plc)

lemma onR_unary {k} (l) (ha : v.get a = -k) :
    tx.OnR ty v l l ha ha (fun i =>
      (Ribbon.paint C ((X i).tag (x i)) ((X i).tag (y i)) (f i)).localMap (v i))
      (tx.frostR ty v a (l-k) (p.unary f)) := by
  rw [frostR, ← tx.snip_unarySat_eq ty light hf]
  exact (tx.sail_unary ty light hf).onR_of_le (fun _ _ => le_rfl)
    ha ha (fun _ => le_rfl) (tx.same_top ty _) (.same ..)

lemma onB_unary (k l) :
    tx.ScribeB ty v k l k l (fun i =>
      (Ribbon.paint C ((X i).tag (x i)) ((X i).tag (y i)) (f i)).localMap (v i))
      (tx.frostB ty v k l (p.unary f)) :=
  onR_single_iff.mp (tx.onR_unary ty light hf v l _)

variable (e : ∀ i, (x i).coeff.IsEquivariant (y i).coeff (f i))
include e

lemma onR_arrow {k} (l) (ha : v.get a = -k) :
    tx.OnR ty v l l ha ha (fun i =>
      (Ribbon.arrow C ((X i).tag (x i)) ((X i).tag (y i)) (f i)).localMap (v i))
      (tx.frostR ty v a (l-k) (p.unary f)) := by
  rw [frostR, ← tx.snip_unarySat_eq ty light hf]
  exact (tx.sail_arrow ty light hf e).onR_of_le (fun _ _ => le_rfl)
    ha ha (fun _ => le_rfl) (tx.same_top ty _) (.same ..)

lemma onB_arrow (k l) :
    tx.ScribeB ty v k l k l (fun i =>
      (Ribbon.arrow C ((X i).tag (x i)) ((X i).tag (y i)) (f i)).localMap (v i))
      (tx.frostB ty v k l (p.unary f)) :=
  onR_single_iff.mp (tx.onR_arrow ty light hf v e l _)

end Unary

section Betti
variable {A : Primary} {c : W.α → ℝ}
variable (hx : p.Lays (fun i => (X i).prim A (c i)))
variable (hb : p.Lays (fun i => (X i).betti A.obj))
variable (hs : p.Lays (fun i => (X i).tag 1))

theorem onR_bettiOut {k} (l) (ha : W.north.get a = -k) :
    hx.OnR hb W.north l l ha ha
      (fun i => Ribbon.bres C ((X i).prim A (c i)) ((X i).betti A.obj))
      (hx.frostR hb W.north a (l-k) (p.flashOut A c (W.span (l-k)))) := by
  exact hx.onR_litOut hb l ha

lemma onB_bettiOut (k l) :
    hx.ScribeB hb W.north k l k l
      (fun i => Ribbon.bres C ((X i).prim A (c i)) ((X i).betti A.obj))
      (hx.frostB hb W.north k l (p.flashOut A c (W.span (l-k)))) :=
  onR_single_iff.mp (hx.onR_bettiOut hb l _)

theorem onR_bettiIn {k} (l) (ha : W.north.get a = -k)
    (short : W.FlashShort c (l-k)) :
    hb.OnR hx W.north l l ha ha
      (fun i => Ribbon.bres C ((X i).betti A.obj) ((X i).prim A (c i)))
      (hb.frostR hx W.north a (l-k) (p.flashIn A c (W.span (l-k)))) := by
  exact hx.onR_litIn hb l ha short

lemma onB_bettiIn (k l) (short : W.FlashShort c (l-k)) :
    hb.ScribeB hx W.north k l k l
      (fun i => Ribbon.bres C ((X i).betti A.obj) ((X i).prim A (c i)))
      (hb.frostB hx W.north k l (p.flashIn A c (W.span (l-k)))) :=
  onR_single_iff.mp (hx.onR_bettiIn hb l _ short)

theorem onR_betaRow (j : A.obj.ι) {k} (l) (ha : W.north.get a = -k) :
    hx.OnR hs W.north l l ha ha
      (fun i => Ribbon.betaRow C (X i) A (c i) j)
      (hx.frostR hs W.north a (l-k) (p.flashRow A c (W.span (l-k)) j)) := by
  exact hx.onR_litRow hs l ha j

lemma onB_betaRow (j : A.obj.ι) (k l) :
    hx.ScribeB hs W.north k l k l
      (fun i => Ribbon.betaRow C (X i) A (c i) j)
      (hx.frostB hs W.north k l (p.flashRow A c (W.span (l-k)) j)) :=
  onR_single_iff.mp (hx.onR_betaRow hs j l _)

theorem onR_betaCol (j : A.obj.ι) {k} (l) (ha : W.north.get a = -k)
    (short : W.FlashShort c (l-k)) :
    hs.OnR hx W.north l l ha ha
      (fun i => Ribbon.betaCol C (X i) A (c i) j)
      (hs.frostR hx W.north a (l-k) (p.flashCol A c (W.span (l-k)) j)) := by
  exact hx.onR_litCol hs l ha j short

lemma onB_betaCol (j : A.obj.ι) (k l) (short : W.FlashShort c (l-k)) :
    hs.ScribeB hx W.north k l k l
      (fun i => Ribbon.betaCol C (X i) A (c i) j)
      (hs.frostB hx W.north k l (p.flashCol A c (W.span (l-k)) j)) :=
  onR_single_iff.mp (hx.onR_betaCol hs j l _ short)

end Betti

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays

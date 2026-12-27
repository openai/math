module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Away
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IsoOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes

/-!
# The comparison dress in the read formula

Over the componentwise maximum of the reading cap and the pole
for the band. Its dress comparisons can be used independently of
the construction of the wide systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Log _root_.CategoryTheory CategoryTheory

namespace TreeWireData

/-- A reference dress at the common target of a read comparison. -/
abbrev readDress (X : TreeWireData) (C : Context) (v k l a) :=
  (X.readCell v k l a).dress C X.support

abbrev bDress (X : TreeWireData) (C : Context) (v k l) :=
  (X.cellB v k l).dress C X.support

variable {C : Context} {X : TreeWireData}

lemma Valid.readDress (hx : X.Valid C) (v k l a) :
    (X.readDress C v k l a).Valid := by
  apply TCell.Good.valid
  apply TCell.good_of_exists hx.block
  intro W i c
  obtain ⟨x,e,h⟩ := hx.exists_box c
  exact ⟨_, e.addr_read (.const _ v) (.const _ k) (.const _ l) (.const _ a) i,
    h.soundR ..⟩

lemma Valid.bDress (hx : X.Valid C) (v k l) :
    (X.bDress C v k l).Valid :=
  (hx.band ..).valid

end TreeWireData

namespace WX.WireBox.Shows

variable {C : Context} {W : WX C} {x : W.WireBox} {X : W.α → TreeWireData}
  (e : x.Shows X) (h : x.Valid)
  (hx : ∀ i, (X i).Valid C)
  (v : W.Plc) (k l : W.Depth)

include e h

lemma readDressAux (a : W.Cap)
    {D : W.α → Dress C} (t : ∀ i, (D i : Dress C).Valid)
    (s : ∀ i, (D i).support ⊆ (X i).support)
    (p : ∀ i, (D i).cell = (X i).readCell (v i) (k i) (l i) (a i)) :
    (x.readBox v k l a).Captures D :=
  ⟨h.soundR ..,fun i => ⟨(h.soundR ..).blank,t i,(s i).trans (e.support i),
    (e.addr_read ..).trans (p i).symm⟩⟩

lemma bDressAux
    {D : W.α → Dress C} (t : ∀ i, (D i).Valid)
    (s : ∀ i, (D i).support ⊆ (X i).support)
    (p : ∀ i, (D i).cell = (X i).cellB (v i) (k i) (l i)) :
    (x.boxB v k l).Captures D :=
  ⟨h.band ..,fun i => ⟨(h.band ..).blank,t i,(s i).trans (e.support i),
    (e.addrB ..).trans (p i).symm⟩⟩

include hx

lemma readDress (a : W.Cap) :
    (x.readBox v k l a).Captures
      (fun i => (X i).readDress C (v i) (k i) (l i) (a i)) :=
  e.readDressAux h v k l a (fun i => (hx i).readDress ..) (fun _ => le_rfl) (fun _ => rfl)

lemma bDress :
    (x.boxB v k l).Captures (fun i => (X i).bDress C (v i) (k i) (l i)) :=
  e.bDressAux h v k l (fun i => (hx i).bDress ..) (fun _ => le_rfl) (fun _ => rfl)

end WX.WireBox.Shows

lemma WX.Box.CapturesG.res_isoOver {C : Context} {W : WX C} {x y : W.Box}
    {X Y} (hx : x.Captures X) (hy : y.Captures Y)
    (h : x.Refines y) (iso : IsIso h.hom)
    {i} {s} (hs : W.support i = C.model.spread s) :
    (X i).cell.Refines (Y i).cell ∧ IsoOver (C.inBlock s) ((X i).res (Y i)) := by
  rw [Context.inBlock,← hs]
  exact ⟨(hx.sees i).refines (hy.sees i) h,(hx.lifts_res hy h).isoOver i⟩

namespace TreeWireData.Valid

variable {C : Context} {X : TreeWireData}

lemma res_readDress (hx : X.Valid C)
    (v : Place ℚ) (k l : ℝ) (a : Wide.Pole (Place ℚ)) (hk : k ≤ -a v)
    {B : Dress C} (hb : B.Valid) (s : B.support ⊆ X.support)
    (p : B.cell = X.cellB v k l) :
    (X.cellB v k l).Refines (X.readCell v k l a) ∧
    IsoOver (C.inBlock X.support) (B.res (X.readDress C v k l a)) := by
  obtain ⟨x,e,h⟩ := hx.exists_box (WX.covers_basis hx.block)
  let v' := Places.const (WX.basis hx.block).b.u v
  let k' := Ctrl.const (WX.basis hx.block).b.u k
  let l' := Ctrl.const (WX.basis hx.block).b.u l
  let a' := Ctrl.const (WX.basis hx.block).b.u a
  rw [← p]
  exact (e.bDressAux h v' k' l' (D := fun _ => B) (fun _ => hb) (fun _ => s)
    (fun _ => p)).res_isoOver (e.readDress h (fun _ => hx) v' k' l' a')
    (x.refines_readB ..) (h.iso_readB _ _ (fun _ => hk)) (WX.support_basis hx.block)

end TreeWireData.Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

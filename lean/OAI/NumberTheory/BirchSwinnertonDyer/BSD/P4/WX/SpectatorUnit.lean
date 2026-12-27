module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.UnitImpl

/-!
# Distinguished unit vector

At the base twist of the scalar system.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C) (g : Glass C.R)

/-- Presentation by the ring at the scalar base twist. -/
noncomputable def unitRep :
    RepBy ((Γ (W.XG g (fun _ => 1))).obj (.base W.ref)) (vunit _) := by
  exact UnitImpl.rep W g

theorem conc_unit :
    Concentrated (W.XG g (fun _ => 1)) (.base W.ref) := by
  exact UnitImpl.conc W g

@[expose] section

abbrev unitVec : Vec ((Γ (W.XG g (fun _ => 1))).obj (.base W.ref)) :=
  Vec.mk (W.unitRep g).iso.inv

def unitPt : Pt (W.XG g (fun _ => 1)) :=
  ⟨.base W.ref,W.unitVec g⟩

@[simp] lemma unitPt_deg : (W.unitPt g).deg = .base W.ref := rfl

lemma unitPt_val : (W.unitPt g).val = W.unitVec g := rfl

lemma unitPt_hom : (W.unitPt g).val.hom = (W.unitRep g).iso.inv := rfl

instance : IsIso (W.unitPt g).val.hom :=
  inferInstanceAs (IsIso (W.unitRep g).iso.inv)

abbrev unitTray : W.Tray := ⟨fun _ => 1, []⟩

abbrev unitBox : W.Box := W.unitTray.box (.base W.ref)

lemma blank_unit : W.unitTray.BlankG g := .nil (.one _ W.allows) _

lemma sound_unit : W.unitBox.SoundG g := ⟨W.blank_unit g,W.conc_unit g⟩

variable {W g} {V : WX C} {k : Glass C.R}
variable {F : W.vpG g ⥤ V.vpG k} [F.Additive] [Vec.Push F]

lemma rel_unit
    (m : (Obj.change F).obj ((Γ (W.XG g (fun _ => 1))).obj (.base W.ref)) ⟶
      ((Γ (V.XG k (fun _ => 1))).obj (.base V.ref)))
    (e : (Vec.push (Obj.change F) (W.unitVec g)).ap m = V.unitVec k) :
    ((W.unitRep g).change F).Rel (V.unitRep k) m (Vec.pushIso F).inv := by
  have a : (reps _).map (Vec.pushIso F).hom ≫
      ((W.unitRep g).change F).iso.inv ≫ m = (V.unitRep k).iso.inv :=
    (Category.assoc ..).symm.trans (congrArg Vec.hom e)
  rw [RepBy.Rel, ← cancel_epi (((W.unitRep g).change F).iso.inv),
    ← cancel_epi ((reps _).map (Vec.pushIso F).hom)]
  rw [Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, ← Category.assoc _ m, ← Category.assoc, a, Iso.inv_hom_id]

lemma vec_unit_txn {τ : TMap W.T V.T}
    (t : Txn (Obj.change F) τ (W.XG g (fun _ => 1)) (V.XG k (fun _ => 1)))
    (h : t.pt (W.unitPt g) = V.unitPt k) (e : τ (.base W.ref) ≤ .base V.ref) :
    (Vec.push (Obj.change F) (W.unitVec g)).ap
      ((t.app (.base W.ref)).hom ≫ (Γ _).map (homOfLE e)) = V.unitVec k :=
  (Vec.ap_comp ..).trans (Pt.val_ap_of_le h.le)

lemma rel_unit_txn {τ : TMap W.T V.T}
    (t : Txn (Obj.change F) τ (W.XG g (fun _ => 1)) (V.XG k (fun _ => 1)))
    (h : t.pt (W.unitPt g) = V.unitPt k) (e : τ (.base W.ref) ≤ .base V.ref) :
    ((W.unitRep g).change F).Rel (V.unitRep k)
      ((t.app (.base W.ref)).hom ≫ (Γ _).map (homOfLE e)) (Vec.pushIso F).inv :=
  rel_unit _ (vec_unit_txn t h e)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

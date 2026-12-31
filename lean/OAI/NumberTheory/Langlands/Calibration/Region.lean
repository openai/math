module

public import OAI.NumberTheory.Langlands.Calibration.Defs
public import OAI.NumberTheory.Langlands.TriCat.Stable.Full
public import OAI.NumberTheory.Langlands.TriCat.Thick

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open _root_.CategoryTheory

variable {C : TriCat.{0}} {A : Ac.{0}} [Tensor A]

/-- An action-closed thick subcategory. The action condition is automatic
for regular actions (see `Region.ofThick` for hypotheses). -/
structure Region (S : ActionA C.ac A) where
  carrier : C → Prop
  thick : C.Thick carrier
  act (X : C.ac) : carrier (C.unpack X) → ∀ a, carrier (C.unpack (S X a))

namespace Region

variable {S : ActionA C.ac A}

instance : CoeFun (Region S) (fun _ ↦ C → Prop) := ⟨carrier⟩

instance : Preorder (Region S) := Preorder.lift carrier

instance : OrderTop (Region S) where
  top := ⟨fun _ ↦ True, ⟨TriCat.stable_true, by intros; trivial⟩, by intros; trivial⟩
  le_top _ _ _ := trivial

instance : Min (Region S) where min r s :=
  ⟨fun X ↦ r X ∧ s X,
    ⟨r.thick.toStable.and s.thick.toStable, fun k h ↦
      ⟨r.thick.retract k h.1, s.thick.retract k h.2⟩⟩,
    fun X h a ↦ ⟨r.act X h.1 a, s.act X h.2 a⟩⟩

variable (r : Region S)

lemma stable : C.Stable r := r.thick.toStable

def cat : TriCat := r.stable.full

def ι : r.cat ⥤ C := r.stable.ι

lemma exact_ι : TriCat.Exact r.ι := r.stable.exact_ι

/-- Additive inclusion. -/
def incl : AF r.cat.ac C.ac := r.exact_ι.af

theorem ext_mor {X Y : r.cat.ac} {f g : Mor X Y} :
    r.incl.map f = r.incl.map g → f = g :=
  ObjectProperty.hom_ext (@id (ObjectProperty C) r)

def upIso {X Y : r.cat.ac} (e : IsoA (r.incl X) (r.incl Y)) : IsoA X Y :=
  ⟨⟨e.hom⟩, ⟨e.inv⟩, r.ext_mor e.hom_inv, r.ext_mor e.inv_hom⟩

/-- Restricted action on the full subcategory. -/
def action : ActionA r.cat.ac A where
  obj X a := ⟨C.unpack (S (r.incl X) a), r.act (r.incl X) X.property a⟩
  map f g := ⟨S.map (r.incl.map f) g⟩
  map_aid X a := r.ext_mor (S.map_aid (r.incl X) a)
  map_seq f f' g g' := r.ext_mor (S.map_seq (r.incl.map f) (r.incl.map f') g g')
  add_map f f' g := r.ext_mor (S.add_map (r.incl.map f) (r.incl.map f') g)
  map_add f g g' := r.ext_mor (S.map_add (r.incl.map f) g g')
  assoc X a b := r.upIso (S.assoc (r.incl X) a b)
  assoc_nat f g h := r.ext_mor (S.assoc_nat (r.incl.map f) g h)
  unit X := r.upIso (S.unit (r.incl X))
  unit_nat f := r.ext_mor (S.unit_nat (r.incl.map f))

abbrev Gains [Abel A] [Measured A] (w : C → ℝ) : Prop :=
  Probe r.action (fun X : r.cat ↦ w X.obj)

end Region

end OAI.NumberTheory.Langlands.Calibration

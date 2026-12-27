module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.LegScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPVector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C)

abbrev scalarAxes (i : W.α) := ((W.B i).map phy).ord

abbrev scalarUnit : Pt W.scalarMat :=
  C.R.frame.funitPt W.b W.scalarAxes

/-- Scalar comparison on points, with target VP spelled via WX. -/
abbrev ofScalar (p : Pt W.scalarMat) : Pt (W.XG (.clear _) (fun _ => 1)) :=
  W.scalar.pt p

namespace UnitImpl

def cue : Pt (W.XG (.clear _) (fun _ => 1)) :=
  W.scalar.pt W.scalarUnit

lemma cue_eq : cue W = W.scalar.pt W.scalarUnit := by rfl

lemma cue_deg : (cue W).deg = .base W.ref := by rfl

private lemma chain {A : Type*} [Category* A] {a b c : A}
    {f : a ⟶ b} (hf : IsIso f) (e : b ≅ c) : IsIso (f ≫ e.hom) :=
  inferInstance

lemma cue_iso : IsIso (cue W).val.hom := by
  change IsIso (W.scalarUnit.val.hom ≫ (W.scalar.app _).hom)
  exact chain (inferInstanceAs (IsIso (C.R.frame.funitPt W.b W.scalarAxes).val.hom))
    (W.scalar.app W.scalarUnit.deg)

variable (g : Glass C.R)

def pt := (W.pushX g _).pt (cue W)

lemma pt_deg : (pt W g).deg = .base W.ref := cue_deg _

instance : IsIso (pt W g).val.hom := by
  have := cue_iso W
  unfold pt Txn.pt Txn.vec
  dsimp only
  rw [Vec.hom_ap,Vec.hom_push]
  infer_instance

def rep : RepBy ((Γ (W.XG g (fun _ => 1))).obj (.base W.ref)) (vunit _) :=
  ⟨(asIso (pt W g).val.hom).symm⟩

lemma push :
    (W.pushX g _).pt (W.ofScalar W.scalarUnit) = ⟨_, Vec.mk (rep W g).iso.inv⟩ := by
  rfl

lemma conc : Concentrated (W.XG g (fun _ => 1)) (.base W.ref) :=
  (W.pushX g _).conc ((W.scalar.conc_iff _).mp
    (C.R.frame.fconc W.b W.scalarAxes (C.R.frame.funitProof _ W.scalarAxes)))

end UnitImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

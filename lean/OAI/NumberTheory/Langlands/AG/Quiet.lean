module

public import OAI.NumberTheory.Langlands.AG.EQCPic
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

/-!
# Quiet lines on a discrete groupoid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory GD

variable {k : Type} [CommRing k]
variable {X Y : Space k}

/-- Regard an ordinary QC object as equivariant on the discrete groupoid. -/
def QC.mute (M : QC X) : EQC (discrete X) where
  val := M
  act {A x y _} h := (show x = y from h.src.symm.trans h.tgt) ▸ LinearMap.id
  act_bij := by
    rintro _ _ _ _ ⟨rfl,rfl⟩
    exact Function.bijective_id
  act_act := by
    intro _ x y z _ _ _ h i j _ _
    obtain rfl : x = y := h.src.symm.trans h.tgt
    obtain rfl : x = z := j.src.symm.trans j.tgt
    rfl
  map_act := by
    rintro _ _ _ _ _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ _ _ _ _
    rfl

/-- Regard an ordinary line as equivariant on the discrete groupoid. -/
def QC.Line.quiet (L : QC.Line X) : ELine (discrete X) :=
  ⟨L.sheaf.mute,L.isLine⟩

lemma EQC.mute_val (M : EQC (discrete X)) : M.val.mute = M := by
  rcases M with ⟨V,a,ha,hb,hc⟩
  unfold QC.mute
  congr
  funext _ x y _ h
  rcases h with ⟨rfl,rfl⟩
  symm
  ext v
  exact EQC.act_id (G := discrete X) ⟨V,a,ha,hb,hc⟩ v



lemma ELine.quiet_val (L : ELine (discrete X)) : L.val.quiet = L := by
  rcases L with ⟨M,h⟩
  unfold QC.Line.quiet
  congr
  exact EQC.mute_val M

def EQC.fromMute (X : Space k) : QC X ⥤ EQC (discrete X) where
  obj := QC.mute
  map f := ⟨f, by rintro _ _ _ _ ⟨rfl,rfl⟩ _; rfl⟩

lemma EPic.forget_discrete : Function.Bijective (EPic.forget (G := discrete X)) := by
  constructor
  · intro x y
    induction x using inductionOn with | _ L =>
    induction y using inductionOn with | _ M =>
    rw [forget_cls,forget_cls,QC.Line.cls_eq_iff]
    rintro ⟨i⟩
    rw [← L.quiet_val, ← M.quiet_val]
    exact ELine.cls_eq ((EQC.fromMute X).mapIso i)
  · intro x
    induction x using Pic.inductionOn with | _ L =>
    exact ⟨L.quiet.cls,rfl⟩

def Pic.quiet : Pic X ≃+ EPic (discrete X) :=
  (AddEquiv.ofBijective (EPic.forget _) EPic.forget_discrete).symm

lemma Pic.quiet_cls (L : QC.Line X) : quiet L.cls = L.quiet.cls :=
  quiet.apply_symm_apply L.quiet.cls

lemma QC.Line.quiet_pull (L : QC.Line X) {f : Y ⟶ X}
    (g : GD.Map (discrete Y) (discrete X) f) :
    (L.pull f).quiet = L.quiet.pull g :=
  ELine.quiet_val (L.quiet.pull g)

end OAI.NumberTheory.Langlands.AG

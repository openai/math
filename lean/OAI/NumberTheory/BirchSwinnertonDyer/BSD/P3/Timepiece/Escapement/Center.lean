module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Drama
public import OAI.NumberTheory.BirchSwinnertonDyer.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr

/-!
An endomorphism centralizing a palette induces an operator on
the measured matrix sheaf, acting as the given endomorphism
through meter. Used in the support calculus and in lifting
seat time events to the ordinary measured sections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

variable {R : Realization} {m : ℕ} {S : Subring (End (R.Wmod m))}
variable (θ : End (R.Wmod m)) (h : θ ∈ Subring.centralizer (S : Set _))

def lampMatrix (U : RawOver S) : U.raw ⟶ U.raw :=
  Raw.hom (wash θ U.raw.proj) (by rw [wash_mul, U.raw.proj_idem]) (by
    rw [mul_wash, U.raw.proj_idem]
    exact fun i j => h _ (U.raw_over i j))

lemma lampRinse (U : RawOver S) : Rinses U.raw θ (lampMatrix θ h U) := rfl

def lampRead : R.read m S ⟶ R.read m S where
  app U := (R.evalMod m).map (lampMatrix θ h U)
  naturality {U V} f := by
    have e := ((lampRinse θ h V).post f.raw).trans ((lampRinse θ h U).pre f.raw
      (fun i j => h _ (f.raw_over i j))).symm
    exact ((R.evalMod m).map_comp ..).symm.trans
      ((congrArg _ (Proj.Hom.ext_matrix e)).trans ((R.evalMod m).map_comp ..))

def lampApply : R.apply m S ⟶ R.apply m S :=
  R.sat.applyMap (lampRead θ h)

variable {I T : Type} [Finite I] [Preorder T] (X : Sh I T (Obj (RawOver S)))

def lamp : End ((Sh.push (R.apply m S)).obj X) :=
  (Sh.pushNat (lampApply θ h)).app X

/-- Read a vector (from a raw object) into measured sections. -/
def bill (d : T) (U : RawOver S) (x : (reps _).obj U ⟶ (Γ X).obj d) :
    (R.read m S).obj U ⟶ (Γ ((Sh.push (R.apply m S)).obj X)).obj d :=
  (R.applyReps m S).inv.app U ≫ (R.apply m S).map x ≫ (Sh.Γpush (R.apply m S) X).hom.app d

lemma lamp_bill (d : T) (U : RawOver S) (x : (reps _).obj U ⟶ (Γ X).obj d) :
    (lampRead θ h).app U ≫ bill X d U x =
      bill X d U x ≫ (Γmap (lamp θ h X)).app d := by
  unfold bill lamp
  rw [← cancel_epi ((R.applyReps m S).hom.app U)]
  have e := R.sat.applyMap_reps (lampRead θ h) U
  rw [← Category.assoc, ← e]
  erw [Category.assoc, Iso.hom_inv_id_app_assoc, Category.assoc, Iso.hom_inv_id_app_assoc,
    Category.assoc, ← Sh.Γpush_nat (lampApply θ h) X d, (lampApply θ h).naturality_assoc]
  rfl

variable {X}

@[reassoc]
lemma lamp_meter (x : Pt X) :
    θ ≫ meter x = meter x ≫ (Γmap (lamp θ h X)).app x.deg := by
  let U := vunit (RawOver S)
  let l : (R.read m S).obj U ≅ R.Wmod m :=
    (Raw.evaluateFrame (Raw.unit (End (R.Wmod m)))).unitIso
  have e : lampMatrix θ h U = Raw.scalar _ θ := by
    apply Proj.Hom.ext_matrix
    ext ⟨⟩ ⟨⟩
    exact (congrArg (θ * ·) (Matrix.one_apply_eq ())).trans (mul_one _)
  have a : (lampRead θ h).app U ≫ l.hom = l.hom ≫ θ := by
    change (R.evalMod m).map _ ≫ _ = _
    rw [e]
    exact (Raw.evaluateFrame _).unitIso_scalar θ
  have b : meter x = l.inv ≫ bill X x.deg U x.val.hom := Category.assoc ..
  rw [b, ← cancel_epi l.hom, ← Category.assoc, ← a, Category.assoc,
    Iso.hom_inv_id_assoc, lamp_bill, Category.assoc, Iso.hom_inv_id_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.SheafCodes.Base
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.DilateSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Relative
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushBC

/-!
# Slices of pushed modules
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation.Eval

open Coding

variable {k : Type} [Field k] [Fact (ringChar k).Prime]
  {d : ℕ} {L : Dilation k d} {P : Panel k d} {R : P.Path}
  (E : L.Eval R) (e j : ℕ)

local notation "p" => ringChar k

private abbrev fr (L : Dilation k d) (e : ℕ) :=
  L.X.iterateFrobenius p ((L.π ≫ L.β).charP p) e

private lemma jet_sq :
    IsPullback (R.jetFrob e j) (E.jet (j * p ^ e)) (E.jet j) (fr L e) := by
  have hj : j ≤ j * p ^ e := Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : Nat.Prime p).pos _)
  have sq : R.jetFrob e j ≫ R.X.thickIncl R.t hj =
      (R.Jet _).iterateFrobenius p ((R.jetSp _).charP p) e := by
    rw [← cancel_mono (R.X.thickι R.t _), Category.assoc, Scheme.thickIncl_ι,
      Scheme.thickFrob_ι, Scheme.iterateFrobenius_naturality]
  obtain ⟨f,hf⟩ := (E.cut j).exists_pullback (a := fr L e) (i' := E.jet (j*p^e)) (by
    rw [fr, Scheme.iterateFrobenius_rawMap, ← pow_mul]
    exact E.cut _)
  have := (E.cut j).closed
  suffices f = R.jetFrob e j from this ▸ hf
  rw [← cancel_mono (E.jet j), hf.w, ← E.compatible hj, ← Category.assoc, sq]
  exact Scheme.iterateFrobenius_naturality ..

lemma slice_sq (m : ℕ) :
    IsPullback (R.jetFrobD e j m)
      (BFlag.mapD (E.flag _) (m * p ^ e)) (BFlag.mapD (E.flag j) m) (L.frobD e m) := by
  refine IsPullback.of_bot ?_ ?_ (L.X.thickFrob_sq _ _ _ L.F.reg_x m)
  · rw [BFlag.mapD_ι, BFlag.mapD_ι]
    exact (R.jetFrobD_sq ..).paste_vert (E.jet_sq ..)
  · rw [← cancel_mono (L.F.ι m), Category.assoc, Category.assoc, BFlag.mapD_ι,
      Scheme.thickFrob_ι, BFlag.mapD_ι_assoc, R.jetFrobD_ι_assoc, (E.jet_sq ..).w]

def slice_push (q : Setup d)
    {M : (L.F.D (q.m * p ^ e)).Mod} (hM : M.QC)
    {N : ((R.jetF (j * p ^ e)).D (q.m * p ^ e)).Mod}
    (a : (M.pb (BFlag.mapD (E.flag _) _)).Equiv N) :
    (E.slice q (M.fwd (L.frobD e q.m)) j).Equiv (N.fwd (R.jetFrobD e j q.m)) :=
  have : IsAffineHom (L.frobD e q.m) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (L.X.thickFrob_sq _ _ _ L.F.reg_x _).flip inferInstance
  (ModSh.pbFwd (E.slice_sq ..).flip hM).trans (a.fwd _)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Dilation.Eval

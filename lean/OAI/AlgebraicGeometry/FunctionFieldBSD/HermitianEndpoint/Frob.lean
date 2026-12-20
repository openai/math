module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Path
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm

/-!
# Thick Frobenius maps

Used for pushing carriers to modules of manageable regularity.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme


variable (X : Scheme.{0}) (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
lemma Hom.charP {X : Scheme.{0}} {k : Type} [CommRing k] (π : X ⟶ Sp k) [CharP k p] :
    (p : Γ(X, ⊤)) = 0 :=
  π.natCast_zero p (natCast_zero_Sp p (CharP.cast_eq_zero k p))

variable (h : (p : Γ(X, ⊤)) = 0) (q : ℕ)

def thickFrob (x : X.Raw) (m : ℕ) : X.thick x (m * p ^ q) ⟶ X.thick x m :=
  (X.iterateFrobenius p h q).cutMap (by
    rw [iterateFrobenius_rawMap, ← pow_mul]
    intro; exact dvd_refl _)

@[reassoc (attr := simp)]
lemma thickFrob_ι (x : X.Raw) (m : ℕ) :
    X.thickFrob p h q x m ≫ X.thickι x m =
      X.thickι x (m * p ^ q) ≫ X.iterateFrobenius p h q :=
  Hom.cutMap_ι ..

lemma thickFrob_sq {x : X.Raw} {L : X.Line} (hx : L.Reg x) (m : ℕ) :
    IsPullback (X.thickFrob p h q x m) (X.thickι x _) (X.thickι x m)
      (X.iterateFrobenius p h q) := by
  have hh : (X.thickι x (m * p ^ q)).IsHypersurface ((X.iterateFrobenius p h q).rawMap (x ^ m)) := by
    rw [iterateFrobenius_rawMap, ← pow_mul]
    exact hx.thick _
  obtain ⟨a, ha⟩ := (hx.thick m).exists_pullback hh
  rwa [← (cancel_mono (X.thickι x m)).mp (ha.w.trans (X.thickFrob_ι ..).symm)]

lemma thickFrob_rawMap (x : X.Raw) (m : ℕ) (s : X.Raw) :
    (X.thickFrob p h q x m).rawMap ((X.thickι x m).rawMap s) =
      (X.thickι x _).rawMap s ^ p ^ q := by
  rw [← RingHom.comp_apply, ← Hom.comp_rawMap, thickFrob_ι, Hom.comp_rawMap,
    RingHom.comp_apply, iterateFrobenius_rawMap, map_pow]

lemma thickFrob_lineMap (x : X.Raw) (m : ℕ) (L : X.Line) :
    (X.thickFrob p h q x m).lineMap ((X.thickι x m).lineMap L) =
      (X.thickι x _).lineMap L ^ p ^ q := by
  rw [← MonoidHom.comp_apply, ← Hom.comp_lineMap, thickFrob_ι, Hom.comp_lineMap,
    MonoidHom.comp_apply, iterateFrobenius_lineMap, map_pow]

end AlgebraicGeometry.Scheme

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)
local notation "p" => ringChar k
variable [Fact (ringChar k).Prime]

section
variable (q : ℕ)

abbrev frobD (m : ℕ) : P.D (m * p ^ q) ⟶ P.D m :=
  P.X.thickFrob p (P.π.charP p) q P.F.x m

end

namespace Path

variable {P} (R : P.Path) (q j : ℕ)

abbrev jetFrob : R.Jet (j * p ^ q) ⟶ R.Jet j :=
  R.X.thickFrob p ((R.π ≫ R.β).charP p) q R.t j

lemma jetFrob_rawMap_x_pow (m : ℕ) :
    (R.jetFrob q j).rawMap ((R.jetF j).x ^ m) =
      (R.jetF (j * p ^ q)).x ^ (m * p ^ q) := by
  rw [map_pow, mul_comm m, pow_mul]
  exact congrArg (· ^ m) (R.X.thickFrob_rawMap _ _ _ _ _ R.F.x)

def jetFrobD (m : ℕ) :
    (R.jetF (j * p ^ q)).D (m * p ^ q) ⟶ (R.jetF j).D m :=
  (R.jetFrob q j).cutMap (by rw [jetFrob_rawMap_x_pow]; intro; exact dvd_refl _)

@[reassoc (attr := simp)]
lemma jetFrobD_ι (m : ℕ) :
    R.jetFrobD q j m ≫ (R.jetF j).ι m =
      (R.jetF _).ι (m * p ^ q) ≫ R.jetFrob q j :=
  Scheme.Hom.cutMap_ι ..

lemma jetFrobD_sq (m : ℕ) :
    IsPullback (R.jetFrobD q j m) ((R.jetF _).ι _) ((R.jetF _).ι m)
      (R.jetFrob q j) := by
  have hh : ((R.jetF _).ι (m * p ^ q)).IsHypersurface
      ((R.jetFrob q j).rawMap ((R.jetF j).x ^ m)) := by
    rw [jetFrob_rawMap_x_pow]
    exact (R.jetF _).reg_x.thick _
  obtain ⟨a, ha⟩ := ((R.jetF _).reg_x.thick m).exists_pullback hh
  rwa [← (cancel_mono ((R.jetF j).ι m)).mp (ha.w.trans (R.jetFrobD_ι ..).symm)]

end Path

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

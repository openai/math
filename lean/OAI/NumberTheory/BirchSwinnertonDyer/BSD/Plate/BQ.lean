module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero

/-!
# Shorthand: rational varieties, standard arch, rational Betti

For PathMark and neighboring uses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory

/-- Standard rational place via Qbar. -/
abbrev archQ : ℚ →+* ℂ :=
  arch (algebraMap ℚ (AlgebraicClosure ℚ))

namespace Dia

variable {X Y Z : Dia (QP ℚ)} {i j : ℤ}

/-- Rational Betti, standard arch. -/
abbrev BQ (X : Dia (QP ℚ)) : DG := (X.pt archQ).B ℚ

namespace Hom

/-- Pull on rational Betti. -/
abbrev BQ (u : X.Hom Y i) : Y.BQ.Hom X.BQ i := (u.pt archQ).B ℚ

lemma BQ_id (X : Dia (QP ℚ)) : X.id.BQ = X.BQ.id := by
  exact ev_id _ _

lemma BQ_seq (u : X.Hom Y i) (v : Y.Hom Z j) :
    (u.seq v).BQ = (u.BQ.compose v.BQ).cast (add_comm ..) := by
  simp [BQ, pt, B]

lemma BQ_rez (u : X.Hom Y i) (j) (h : i = j) :
    (u.rez j h).BQ = u.BQ.cast h := rfl

lemma BQ_post (u : X.Hom Y i) (v : Y ⟶ᵈ Z) :
    (u ≫ᵈ v).BQ = u.BQ.composeRight v.BQ := by
  simp [BQ, pt, B]

lemma BQ_pre (u : Y.Hom Z i) (v : X ⟶ᵈ Y) :
    (u.pre v).BQ = v.BQ.composeLeft u.BQ := by
  rw [pre,BQ_rez,BQ_seq]
  rfl

lemma BQ_add (u v : X.Hom Y i) : (u+v).BQ = u.BQ + v.BQ := by simp [BQ, pt, B]

lemma BQ_zero : (0 : X.Hom Y i).BQ = 0 := by simp [BQ, pt, B]

lemma BQ_neg (u : X.Hom Y i) : (-u).BQ = -u.BQ := by simp [BQ, pt, B]
lemma BQ_sub (u v : X.Hom Y i) : (u-v).BQ = u.BQ - v.BQ := by simp [BQ, pt, B]

lemma BQ_zsmul (u : X.Hom Y i) (n : ℤ) : (n • u).BQ = n • u.BQ :=
  _root_.map_zsmul (AddMonoidHom.mk' BQ BQ_add) n u

lemma BQ_sum {ι : Type*} (u : ι → X.Hom Y i) (s : Finset ι) :
    (∑ j ∈ s, u j).BQ = ∑ j ∈ s, (u j).BQ :=
  map_sum (AddMonoidHom.mk' BQ BQ_add) _ _

end Hom
end Dia

namespace QP

/-- Rational Betti. Also defeq `Sing.Betti (X.pt archQ) ℚ`. -/
abbrev BQ (X : QP ℚ) : DG := (Dia.of X).BQ

variable {X Y Z : QP ℚ}

namespace Hom

/-- Pull on rational Betti. -/
abbrev BQ (u : X ⟶ Y) : Y.BQ.Hom X.BQ := (Dia.ofHom u).BQ

lemma BQ_id (X : QP ℚ) : BQ (𝟙 X) = X.BQ.id := by
  rw [BQ, Dia.ofHom_id, Dia.Hom.BQ_id]

lemma BQ_comp (u : X ⟶ Y) (v : Y ⟶ Z) :
    (u ≫ v).BQ = u.BQ.comp v.BQ := by
  rw [BQ, Dia.ofHom_comp, Dia.Hom.BQ_post]
  rfl

end Hom

lemma BQ_eq (X : QP ℚ) : X.BQ = Sing.Betti (X.pt archQ) ℚ := rfl

lemma Hom.BQ_eq (u : X ⟶ Y) : u.BQ = Sing.bPull (u.pt archQ).hom.continuous ℚ := rfl

open Function Sing

/-- Unit class. -/
abbrev bqOne (X : QP ℚ) : X.BQ := bOne (X.pt archQ) ℚ

lemma Hom.BQ_one (u : X ⟶ Y) : u.BQ Y.bqOne = X.bqOne :=
  bPull_bOne (u.pt archQ).hom.continuous ℚ

lemma deg_bqOne (X : QP ℚ) : X.BQ.Deg 0 X.bqOne :=
  deg_bOne (X.pt archQ) ℚ

theorem trivial_bqOne :
    Bijective (fun r : ℚ => r • (trivial ℚ).bqOne) := by
  let X := (trivial ℚ).pt archQ
  have : Unique X := inferInstanceAs (Unique Unit)
  change Bijective (fun r : ℚ => r • bOne X ℚ)
  simp_rw [← bCnst_eq_smul]
  exact ⟨bCnst_injective X ℚ, bCnst_surjective X ℚ⟩

theorem single_trivialBQ : (trivial ℚ).BQ.Single 0 := by
  intro x
  obtain ⟨r,rfl⟩ := trivial_bqOne.2 x
  exact (deg_bqOne _).smul r

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

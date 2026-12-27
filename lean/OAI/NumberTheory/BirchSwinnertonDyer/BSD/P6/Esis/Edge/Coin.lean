module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Tilt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rational

/-!
# Minted forms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory BSD.Common BSD.Plate
open scoped BSD.Common.Analytic Real

section
variable {X Y Z : QP ℚ}

/-- Analytic pullback of forms. -/
abbrev aPull (f : X ⟶ Y) : (Y.scene here).Form →ₐ[ℂ] (X.scene here).Form :=
  (X.scene here).pull (Y.scene here).toStage (f.pt here)

@[simp]
lemma aPull_id (α) : aPull (𝟙 X) α = α :=
  (X.scene here).pull_id α

lemma aPull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (α) :
    aPull (f ≫ g) α = aPull f (aPull g α) :=
  ((f.hol_pt here).smooth.pull_pull (g.hol_pt here).smooth α).symm

lemma hol_ufn (u : X.space ⟶ (GS.Gm ℚ).space) :
    (X.scene here).Hol (Salon ℂ) (ufn u) := by
  obtain ⟨t,ht⟩ := X.space.exists_func
    (fun {S} _ {r} x => (Additive.toMul (u.app r x)).val)
    (by intro S T _ _ r s i h x; rw [u.naturality i h]; rfl)
  have h : ufn u = (fun x => X.space.eval x t) := funext fun x => (ht _).symm
  rw [h]
  exact X.space.hol_eval here t

/-- Normalized logarithmic differential. -/
def dlog (X : QP ℚ) (u : X.space ⟶ (GS.Gm ℚ).space) : (X.scene here).Form :=
  (2*π*Complex.I)⁻¹ • (X.scene here).dLog (ufn u)

lemma aPull_dlog (f : X ⟶ Y) (u) : aPull f (dlog Y u) = dlog X (f.hom ≫ u) := by
  rw [dlog, map_smul]
  unfold aPull
  rw [(f.hol_pt here).smooth.pull_dLog (hol_ufn u).smooth]; rfl
end

namespace Family

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {b : Book D t (X.scene here)}
variable (fam : Family X b)

/-- Form before signing. -/
def stripe (a : Token D t) : (fam.mint.scene here).Form :=
  (List.ofFn (fun j => dlog fam.mint (fam.unit a j))).prod

/-- Template on the mirror complement; signed product. -/
def coin (a : Token D t) : (fam.mint.scene here).Form :=
  tilt Swirl.sign (fun g => aPull (fam.twirl g) (fam.stripe a))

lemma aPull_coin (g : Swirl D t) (a : Token D t) :
    aPull (fam.twirl g) (fam.coin a) = Swirl.sign g • fam.coin a :=
  acts_tilt _ (fun g => aPull (fam.twirl g)) (fun g => map_add _)
    (fun g h α => by rw [←aPull_comp, twirl_mul]) g _

/-- Signed forms spanned by coins after restriction. -/
def minted : Submodule ℚ (X.scene here).Form where
  carrier := {α | (∀ g : Swirl D t, aPull (fam.spin g) α = Swirl.sign g • α) ∧
    aPull fam.enter α ∈ Submodule.span ℚ (Set.range fam.coin)}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {x y} hx hy := ⟨fun g => by rw [map_add,hx.1,hy.1,smul_add],
    by rw [map_add]; exact add_mem hx.2 hy.2⟩
  smul_mem' c x hx := ⟨fun g => by rw [map_rat_smul,hx.1,smul_comm],
    by rw [map_rat_smul]; exact Submodule.smul_mem _ c hx.2⟩

lemma mem_minted (α) :
    α ∈ fam.minted ↔ (∀ g : Swirl D t, aPull (fam.spin g) α = Swirl.sign g • α) ∧
      aPull fam.enter α ∈ Submodule.span ℚ (Set.range fam.coin) :=
  Iff.rfl

end Family
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

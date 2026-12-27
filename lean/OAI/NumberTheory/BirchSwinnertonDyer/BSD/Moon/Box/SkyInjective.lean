module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Inj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.TensorPrimary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Enlarge.Disk

/-!
# Injective product skyscrapers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X : Land}

/-- Product skyscrapers on divisible groups are termwise injective.
Extend by extending on each germ, then using the adjunction. -/
theorem inj_sky {D : X.Pt → DG} (b : FamBdd D) (d : ∀ x, Divisible (D x)) :
    (sky D b).Inj := by
  apply Inj.of_deg
  intro A B u du mu k t dt
  let f := skyAdj D b t
  choose g e using fun x => Modular.Auto.extend_divisible (d x) (u x).val (mu x) (f x).val
  refine ⟨skyLift D b ⟨_,DG.joint_of_deg k (fun x => DG.iHom.deg_cut k (g x))⟩,
    sky_ext D b fun x a => ?_⟩
  rw [raw.comp_apply,DG.iHom.comp_apply,skyEval_lift]
  change DG.iHom.cut k (g x) (u x a) = f x a
  induction a using DG.induction with
  | add _ _ h j => rw [map_add,map_add,h,j,map_add]
  | deg i a da =>
    have df := (DG.prodAll.deg_iff _).mp ((skyAdj D b).deg₀ dt) x
    rw [DG.iHom.cut_apply _ _ ((raw.deg_iff.mp du x).graded da),
        show g x (u x a) = f x a from e x a]
    exact df.ofDeg da

theorem monic_skyLiftHom {D : X.Pt → DG} (b : FamBdd D) {A : Box X} {k}
    {u : ∀ x, (A.stalk x).Hom (D x) k} (m : ∀ x, Function.Injective (u x)) :
    (skyLiftHom D b u).Monic := by
  intro x a c e
  exact m x (by rw [← skyEval_liftHom _ b,← skyEval_liftHom _ b u,e])

/-- A complex embeds in a termwise injective complex, preserving
all lower bounds (on terms). -/
theorem exists_into_inj (A : Box X) :
    ∃ (I : Box X) (u : A.raw I),
      I.Inj ∧ u.Monic ∧ u.Closed 0 ∧ ∀ {i}, A.RawGE i → I.RawGE i := by
  let D x := Enlarge.enlarged (A.stalk x)
  have b : FamBdd D := A.bdd.imp fun _ h x => Enlarge.enlarged_ge (h x)
  exact ⟨sky D b, skyLiftHom D b (fun x => Enlarge.enlarge _),
    inj_sky b (fun _ => Enlarge.enlarged_divisible),
    monic_skyLiftHom b (fun _ => Enlarge.enlarge_injective),
    closed_skyLiftHom ..,
    fun h => rawGE_sky D b (fun x => Enlarge.enlarged_ge (h x))⟩

private theorem intoSingle {E : DG} {i} (a : E.Single i) :
    ∃ (D : DG) (u : E.Hom D), D.Single i ∧ Divisible D ∧ Function.Injective u := by
  refine ⟨DG.single (Enlarge.enlarged E) i,
    DG.Hom.mkZero (B:=DG.single (Enlarge.enlarged E) i) (Enlarge.enlarge E).toAddMonoidHom ?_ ?_,
    DG.single_single _ _, Enlarge.enlarged_divisible, Enlarge.enlarge_injective⟩
  · intro j x dx
    rcases a.deg_eq_or_zero dx with rfl | rfl
    · exact DG.single_deg ..
    rw [map_zero]
    exact DG.deg_zero ..
  · intro x
    rw [a.d x,map_zero]
    rfl

/-- A sheaf embeds in an injective product skyscraper sheaf
on divisible groups. -/
theorem RawSingle.sky_embed {A : Box X} {i} (a : A.RawSingle i) :
    ∃ (D : X.Pt → DG) (b : FamBdd D) (u : A.raw (sky D b)),
      (∀ x, (D x).Single i) ∧ (∀ x, Divisible (D x)) ∧
      (sky D b).Inj ∧ u.Monic ∧ u.Closed 0 := by
  choose D f s d m using fun x => intoSingle (a x)
  have b : FamBdd D := ⟨i,fun x => (s x).ge⟩
  exact ⟨D,b, skyLiftHom D b f, s, d, inj_sky b d, monic_skyLiftHom b m, closed_skyLiftHom ..⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

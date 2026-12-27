module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalRelCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs

/-!
Relative multiplicativity; trace additivity in pairs.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open BSD.Plate BSD.Plate.Sing BSD.Plate.QP

namespace BSD.Weight

variable {X Y U V : QP K}

section

variable (A : Type) [CommRing A] [GalTag A] {σ : K →+* K}
    {s : Step X.space σ} {t : Step Y.space σ}

lemma relMove_bRelCup (u : X ⟶ Y) (x y) :
    relMove A u σ (bRelCup _ A x y) =
      bRelCup _ A (relMove A u σ x) (move A Y σ y) :=
  u.relGal_bRelCup (.id K) cx (cx.comp σ) A x y

lemma relAct_bRelCup (u : X ⟶ Y) (h : s.Over t u.hom) (x y) :
    relAct A u h (bRelCup _ A x y) =
      bRelCup _ A (relAct A u h x) (act A Y t y) := by
  rw [relAct_apply, relMove_bRelCup, relBMap_bRelCup]
  rfl

end

private lemma finite (A : Type) [Field A] (X : QP K) :
    Module.Finite A (X.B cx A) := by
  exact (X.finiteType_pt cx).finite A A

private lemma pair (A : Type) [Field A] (u : X ⟶ Y)
    {f : (X.B cx A).Hom (X.B cx A)} (hf : f.Linear A)
    {g : (Y.B cx A).Hom (Y.B cx A)} (hg : g.Linear A)
    {h : (u.relB cx A).Hom (u.relB cx A)} (hh : h.Linear A)
    (hu : ∀ x, f (u.B cx A x) = u.B cx A (g x))
    (hi : ∀ x, h (bRelIn _ A x) = bRelIn _ A (f x))
    (ho : ∀ x, g (bRelOut (u.cont _) A x) = bRelOut _ A (h x)) :
    str A h = str A g - str A f := by
  have := finite A X
  have := finite A Y
  have ex := rel_les (u.cont cx) A
  have : Module.Finite A (u.relB cx A) :=
    Module.Finite.of_exact (f := (bRelIn_linear (u.cont cx) A A).map)
      (fun x => Subtype.ext_iff.trans (ex.left x))
      (bRelOut_linear (u.cont cx) A A).map.surjective_rangeRestrict
  exact eq_sub_of_add_eq (str_triangle hh hg hf
    (bRelOut_linear _ _ _) (u.B_linear _ _ _) (bRelIn_linear _ _ _)
    ex.middle ex.right ex.left
    (fun x => (ho x).symm) (fun x => (hu x).symm) (fun x => (hi x).symm)).symm

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem χ_triangle {σ : K →+* K}
    {s : Step X.space σ} {t : Step Y.space σ}
    (u : X ⟶ Y) (h : s.Over t u.hom) :
    str ℚ_[ℓ] (relAct ℚ_[ℓ] u h) = χ ℓ Y t - χ ℓ X s :=
  pair ℚ_[ℓ] u (act_linear _ _ _) (act_linear _ _ _) (relAct_linear _ _ _)
    (act_B _ u h) (relAct_bRelIn _ u h) (act_bRelOut _ u h)

open scoped _root_.Topology

theorem eventually_χlocal_triangle (u : X ⟶ Y) :
    ∀ᶠ g in 𝓝 (1 : GalAbs ℚ),
      str ℚ_[ℓ] (u.relGact (.id K) ℚ_[ℓ] g) = χlocal ℓ Y g - χlocal ℓ X g := by
  refine (eventually_seat (b := .id K) |>.mp ?_).1
  filter_upwards [eventually_gact_B (.id K) u, u.eventually_relGact_bRelIn _,
    u.eventually_gact_bRelOut _] with g hu hi ho
  exact pair ℚ_[ℓ] u (X.gact_linear (.id K) _ _) (Y.gact_linear (.id K) _ _) (u.relGact_linear (.id K) _ _)
    (hu _) (hi _) (ho _)

theorem χ_square {σ : K →+* K}
    {sX : Step X.space σ} {sY : Step Y.space σ} {sU : Step U.space σ} {sV : Step V.space σ}
    {a : X ⟶ Y} {b : X ⟶ U} {i : Y ⟶ V} {j : U ⟶ V} (w : a ≫ i = b ≫ j)
    (ha : sX.Over sY a.hom) (hb : sX.Over sU b.hom)
    (hi : sY.Over sV i.hom) (hj : sU.Over sV j.hom)
    (bij : Function.Bijective (relBMap w cx ℚ_[ℓ])) :
    χ ℓ V sV + χ ℓ X sX = χ ℓ Y sY + χ ℓ U sU := by
  rw [← sub_eq_sub_iff_add_eq_add]
  rw [← χ_triangle ℓ j hj, ← χ_triangle ℓ a ha]
  exact str_iso (relAct_linear _ _ _) (relAct_linear _ _ _) (relBMap_linear _ _ _ _) bij
    fun x => (relAct_relBMap _ ha hj w hb hi x).symm

end BSD.Weight

end OAI.NumberTheory.BirchSwinnertonDyer

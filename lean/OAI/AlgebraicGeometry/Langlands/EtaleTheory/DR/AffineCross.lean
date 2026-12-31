module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Climb
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Plot
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Coproduct
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FTensorGood

/-! # Cross product comparison on affines -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG

variable {K L : Type} [Field K] [Field L] {σ : K →+* L}
    {X : Over (spec K)} {Y Z : Over (spec L)}

def present (σ : K →+* L) (q : Plot Y.left) :
    Forms.Presentation ((q.base Y.hom).comp σ) (q.base Y.hom) ((bare Y).res σ).X where
  val _ := read Y.hom q.x
  inj _ := read_inj ..
  mem _ := read_graded ..
  range := read_range Y.hom q.x (Nat.zero_le _) trivial
  smul _ _ := read_smul Y.hom q.x _ _

def here (p : Plot X.left) :
    Forms.Presentation (p.base X.hom) (p.base X.hom) (bare X).X :=
  present (.id K) p

variable (a : Skew σ Z X) (b : Z ⟶ Y)
  (p : Plot X.left) (q : Plot Y.left) (r : Plot Z.left)

lemma allow :
    Forms.Allows (p.base X.hom) (r.base Z.hom) (p.ringMap r a.f) :=
  .of_comm σ _ (point_square σ a.f a.w p.x r.x (sp _) (p.w r a.f))

lemma read_low {i} (x) :
    read Z.hom r.x ((low a).f i x) =
      Forms.map _ (allow a p r) (read X.hom p.x x) :=
  read_across σ a.f a.w p.x r.x (sp _) (p.w r a.f) x

abbrev uplift (b : Z ⟶ Y) : Skew (.id L) Z Y := ⟨b.left,Over.w b⟩

lemma lit {n i j} (e : i+j=n) x y :
    (present σ r).val n ((inside a b).pair e x y) =
      Forms.map _ (allow a p r) ((here p).val i x) *
      Forms.map _ (allow (uplift b) q r) ((present σ q).val j y) :=
  (read_product (self full) Z.hom r.x e ((low a).f i x) ((lowY b).f j y) trivial).trans
    (congrArg₂ (· * ·) (read_low a p r x) (read_low (uplift b) q r y))

lemma affine_low (sq : IsPullback a.f b.left X.hom (Y.hom ≫ sp σ))
    (hx : IsAffine X.left) (hy : IsAffine Y.left) (hz : IsAffine Z.left) :
    (inside a b).desc.Good := by
  obtain ⟨p⟩ := Plot.exists_of hx
  obtain ⟨q⟩ := Plot.exists_of hy
  obtain ⟨r⟩ := Plot.exists_of hz
  refine FCx.good_stupid (bare_stupid X) (res_stupid σ Y) (res_stupid σ Z) _ ?_
  exact Forms.kun_prod σ
    (DFunLike.congr_fun (show r.base Z.hom = _ from
      (congrArg r.base (Over.w b).symm).trans (Plot.base_comp q r _ _)))
    (Plot.pushout p q r _ _ _ _ sq)
    (allow a p r) (allow (uplift b) q r)
    (here p) (present σ q) (present σ r) _ (lit a b p q r)

public theorem affine_cross (sq : IsPullback a.f b.left X.hom (Y.hom ≫ sp σ))
    (hx : IsAffine X.left) (hy : IsAffine Y.left) (hz : IsAffine Z.left)
    (ax : ∀ p, (aug (tail p) X).f.QI)
    (ay : ∀ p, (aug (tail p) Y).f.QI)
    (az : ∀ p, (aug (tail p) Z).f.QI) :
    (cross a b).desc.Good :=
  FCx.square_good (stair a b) (affine_low a b sq hx hy hz)
    ((climb_good X ax).tensor ((climb_good Y ay).res σ))
    ((climb_good Z az).res σ)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

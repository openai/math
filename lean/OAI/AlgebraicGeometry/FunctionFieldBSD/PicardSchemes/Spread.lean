module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Fiber
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Spread.Along
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective


noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits Filter Spread

variable {I : Type} [Preorder I] [OrderTop I] [Stages I]
  (S : Tower I) [S.Good]

private lemma spread_pic {B : Scheme.{0}} [IsAffine B]
    (f : S.obj ⊤ ⟶ B) [IsProjective f] (p : (S.obj ⊤).Pic) :
    ∀ᶠ i in stages I, ∃ q, (S.map (le_top (a := i))).picMap q = p := by
  obtain ⟨L,rfl⟩ := (S.obj ⊤).pic_surjective p
  obtain ⟨A,hA⟩ := IsProjective.exists_isAmple f
  have := IsProjective.isProper f
  obtain ⟨n,⟨a,_,g,-,hg⟩,⟨b,_,h,-,hh⟩⟩ :=
    ((hA.eventually_isVeryAmple_mul L f).and (hA.eventually_isVeryAmple_mul 1 f)).exists
  have := isFP_PSpace a
  have := isFP_PSpace b
  filter_upwards [S.descends_abs g, S.descends_abs h]
  rintro i ⟨g',rfl⟩ ⟨h',rfl⟩
  refine ⟨g'.picMap ((PSpace a).pic (PSpace.O1 a)) -
    h'.picMap ((PSpace b).pic (PSpace.O1 b)), ?_⟩
  rw [map_sub, ← AddMonoidHom.comp_apply, ← Scheme.Hom.comp_picMap, Scheme.Hom.picMap_pic,
    (Scheme.pic_eq _).mpr hg,
    ← AddMonoidHom.comp_apply, ← Scheme.Hom.comp_picMap, Scheme.Hom.picMap_pic,
    (Scheme.pic_eq _).mpr hh, mul_one, Scheme.pic_mul, add_sub_cancel_left]

private lemma spread_prod {J : Type} [Preorder J] [IsDirectedOrder J]
    {S : Tower (WithTop J)} [S.Good] {a : J}
    {X Y : ∀ r : Scope a, SFT (S.obj r.idx)}
    (U : Unif S X) (V : Unif S Y)
    (aff : IsAffine (S.obj (⊤ : Scope a).idx))
    (hx : IsProjective (X ⊤).π) (hy : IsProjective (Y ⊤).π)
    (p : ((X ⊤).prod (Y ⊤)).X.Pic) :
    ∀ᶠ r in stages (Scope a), IsProjective (Y r).π ∧
      ∃ q, ((U.cart (i := r) le_top).prod (V.cart le_top)).hom.picMap q = p := by
  have hp : IsProjective ((X ⊤).prod (Y ⊤)).π :=
    inferInstanceAs (IsProjective (pullback.fst (X ⊤).π (Y ⊤).π ≫ (X ⊤).π))
  exact (V.spread @IsProjective hy).and
    (@spread_pic _ _ _ _ (U.prod V).tower _ _ aff ((X ⊤).prod (Y ⊤)).π hp p)

public lemma spread_pair {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] (X : SchFT k) [IsProjective X.π]
    (Y : SchFT Ω) [IsProjective Y.π]
    (P : Lines (X.baseChange (Sp.map (algebraMap k Ω))) (over Y)) :
    ∃ (K : IntermediateField k Ω),
      let i := Sp.map (algebraMap k K)
      let j := Sp.map (algebraMap K Ω)
      let v := Sp.map (algebraMap k Ω)
      ∃ (W : SchFT K)
        (c : SFT.Cart j (X.baseChange v) (X.baseChange i))
        (d : SFT.Cart j Y W)
        (Q : Lines (X.baseChange i) (over W)),
        FiniteDimensional k K ∧ IsProjective W.π ∧
        c.hom ≫ (X.cart i).hom = (X.cart v).hom ∧ baseLine c d Q = P := by
  classical
  let S := (RingTower.alg k Ω).spec
  obtain ⟨a,y,⟨V⟩⟩ := (spread_obj S Y (sft_fp Y)).exists
  have base : FixedBase S (fun r : Scope a => algBase k Ω r.idx) :=
    fun _ _ _ => algBase_natural ..
  let xc (r : Scope a) := X.cart (algBase k Ω r.idx)
  let U := base.unif xc (sft_fp X)
  let v := Sp.map (algebraMap k Ω)
  have hp : IsProjective (X.baseChange v).π :=
    inferInstanceAs (IsProjective (pullback.snd X.π v))
  obtain ⟨d,ad,h⟩ :=
    (spread_prod U V (inferInstanceAs (IsAffine (Sp Ω))) hp (inferInstanceAs (IsProjective Y.π))
      P).from_scope.exists
  obtain ⟨pj,Q,e⟩ := h ⊥
  let r := (⊥ : Scope d).up ad
  exact ⟨IntermediateField.adjoin k (d : Set Ω), y.val r,
    U.cart (i := r) (j := ⊤) le_top, V.cart (i := r) (j := ⊤) le_top, Q,
    RingTower.finite_alg k Ω d, pj,
    base.unif_comp xc (sft_fp X) (i := r) (j := ⊤) le_top, e⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

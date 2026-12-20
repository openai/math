module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.FrobSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DescChar
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.BiAPI
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Cart
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Versch
import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Frobenius and Verschiebung on pair lines

Pulling back by F on both factors gives the corresponding tensor power,
by absolute Frobenius. To cancel F on one factor here, we use descent
characters and their detection by restriction to the axis.
-/

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

section
variable {S : Scheme.{0}} {A D E : AGp S}

private lemma prod_right {f : D ⟶ E} (h : Isogeny f) :
    Isogeny (prodMap (𝟙 A) f) := by
  have p : IsPullback (snd A D) (prodMap (𝟙 A) f) f (snd A E) := by
    refine .mk' (prodMap_snd ..).symm ?_ ?_
    · intro _ _ _ e j
      apply prod_ext _ e
      simpa using congrArg (· ≫ fst A E) j
    · intro _ x y w
      refine ⟨pair (y ≫ fst A E) x,pair_snd ..,prod_ext ?_ ?_⟩ <;> simp [w]
  have pb := SFT.isPullback_hom (isPullback_alg p)
  exact ⟨MorphismProperty.of_isPullback pb h.finite, MorphismProperty.of_isPullback pb h.flat,
    MorphismProperty.of_isPullback pb h.surj⟩

variable [RigidTheory] [IsLocallyNoetherian S]

private lemma cancel_right (hA : A.AbVar) (hD : D.AbVar)
    {f : D ⟶ E} (h : Isogeny f)
    {P Q : Bi A E} (hP : IsBi A E P) (hQ : IsBi A E Q)
    (e : P.pull (𝟙 A) f = Q.pull (𝟙 A) f) : P = Q := by
  let g := prodMap (𝟙 A) f
  obtain ⟨c,hc⟩ := DescChar.exists_of_pic (hA.prod hD) (kernel.condition g) (L := P - Q)
    (by rw [map_sub]; exact sub_eq_zero.mpr e)
  have k : kernel.ι g ≫ prodMap (0 : A ⟶ A) (𝟙 D) = kernel.ι g := by
    have k₀ : kernel.ι g ≫ fst A D = 0 := by
      rw [← Category.comp_id (fst A D), ← prodMap_fst (g := f)]
      exact (kernel.condition_assoc _ _).trans (zero_comp ..)
    exact prod_ext (by simp [k₀]) (by simp)
  have h' := hc.pull (i' := kernel.ι g) (f' := g) (𝟙 _) (prodMap (0 : A ⟶ A) (𝟙 D))
    (prodMap (0 : A ⟶ A) (𝟙 E)) (by rw [k,Category.id_comp]) (by simp [g, prodMap_comp])
  have p : P.pull (0 : A ⟶ A) (𝟙 E) = Q.pull (0 : A ⟶ A) (𝟙 E) :=
    Bi.ext fun _ _ => by rw [Bi.eval_pull,Bi.eval_pull,Sec.map_zeroHom,hP.zero_left,hQ.zero_left]
  unfold Bi.pull at p
  rw [id_alg,SFT.id_hom,Scheme.Hom.id_unitMap,map_sub,sub_eq_zero.mpr p] at h'
  rw [h'.eq_one (hA.prod hD) (kernel.condition g)] at hc
  obtain ⟨_,_,_⟩ : Isogeny g := prod_right h
  exact sub_eq_zero.mp (hc.eq_zero (isKernel_ι g))

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {h : (p : Γ(S, ⊤)) = 0}

omit [RigidTheory] [IsLocallyNoetherian S] in
private lemma sec_fr {X : Scheme} {s : X ⟶ S} (hx : (p : Γ(X, ⊤)) = 0)
    (a : Cart (S.iterateFrobenius p h n) E A) (x : Sec A s) :
    Sec.cart a rfl (Sec.map a.fr x) =
      Sec.pull _ (Scheme.iterateFrobenius_naturality p hx h n s).symm x := by
  ext1
  rw [Sec.cart_hom, Sec.map_hom, Category.assoc, Cart.fr_alg, a.alg.pb.relFrob_fst]
  exact Scheme.iterateFrobenius_naturality ..

private lemma fr_aux {A' D' : AGp S} (hA : A.AbVar) (hD : D.AbVar)
    {P : Bi A D} (hP : IsBi A D P)
    (a : Cart (S.iterateFrobenius p h n) A' A)
    (d : Cart (S.iterateFrobenius p h n) D' D) :
    P.pull (𝟙 _) d.versch = (P.base a d).pull a.fr (𝟙 _) := by
  have := hD.smooth
  have hf : Isogeny d.fr := ⟨inferInstance,inferInstance,inferInstance⟩
  apply cancel_right hA hD hf (hP.pull ..) ((hP.base ..).pull ..)
  apply Bi.ext
  intro X s x y
  have hx : (p : Γ(X, ⊤)) = 0 := by
    rw [← map_natCast s.appTop.hom, h,map_zero]
  simp only [Bi.eval_pull,Sec.map_id]
  rw [← Sec.map_comp, d.fr_comp_versch, Sec.map_nsmulHom, Sec.map_id, hP.nsmul_right,
    Bi.eval_base _ _ _ rfl, sec_fr hx, sec_fr hx, ← Bi.picMap_eval]
  obtain ⟨L,e⟩ := X.pic_surjective (P.eval x y)
  rw [← e, Scheme.Hom.picMap_pic, Scheme.iterateFrobenius_lineMap, Scheme.pic_pow]

end

public instance [RigidTheory] : FVAdjunction where
  fr := by
    intros
    apply fr_aux <;> assumption
  versch := by
    intro _ _ _ _ _ _ hA hD _ hP _ _ _ _ a d
    have e := (fr_aux hD hA hP.swap d a).symm
    rw [← Bi.swap_base] at e
    apply Bi.ext
    intro X s x y
    have h := congrArg (fun P => Bi.eval P y x) e
    simp only [Bi.eval_pull,Bi.eval_swap] at h ⊢
    exact h

end OAI.NumberTheory.Transcendence.AGp

module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealFormDensity
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RadicalMaps

/-!
# Exponentiating the plus group
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

open scoped RealApproximation Matrix.Norms.Operator

variable {G H : QGrp} {S : G.QSub} {T : H.QSub}

abbrev re (G : QGrp) := RealApproximation.re G.lieCc

lemma QSub.re_skin (S : G.QSub) {X} (hx : X ∈ S.skin) : G.re X ∈ S.skin := by
  rw [re,RealApproximation.re_eq]
  exact S.skin.smul_mem _ (S.skin.add_mem hx ((S.gal_skin ..).mpr hx))

lemma re_clear (G : QGrp) (X) : G.re X ∈ G.clear := RealApproximation.re_mem _ G.lieCc_invol _

lemma re_eq (G : QGrp) {X} (hx : X ∈ G.clear) : G.re X = X := RealApproximation.re_of_mem _ _ hx

namespace Hom

abbrev dR (f : G.Hom H) := f.d.toLinearMap.restrictScalars ℝ

lemma d_cc (f : G.Hom H) (X) : f.d (G.lieCc X) = H.lieCc (f.d X) := f.d_gal cc X

lemma d_re (f : G.Hom H) (X) : f.d (G.re X) = H.re (f.d X) := by
  simp only [re,RealApproximation.re_eq,map_smul,map_add,f.d_cc]

lemma map_clear (f : G.Hom H) : G.clear.map f.dR = H.clear ⊓ f.im.skin.restrictScalars ℝ := by
  rw [f.skin_im]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩; rw [← G.re_eq hx]
    exact ⟨show f.d _ ∈ H.clear from (f.d_re x).symm ▸ H.re_clear _,⟨_,rfl⟩⟩
  · rintro _ ⟨hy,x,rfl⟩
    exact ⟨_,G.re_clear x,(f.d_re x).trans (H.re_eq hy)⟩

end Hom

namespace QSub

def steamL (S : G.QSub) := G.clear ⊔ S.skin.restrictScalars ℝ

lemma clear_le (S : G.QSub) : G.clear ≤ S.steamL := le_sup_left

lemma steamL_skin (S : G.QSub) : S.skin.restrictScalars ℝ ≤ S.steamL := le_sup_right

lemma steamL_re (S : G.QSub) (X) : X ∈ S.steamL ↔ X - G.re X ∈ S.skin := by
  rw [steamL,Submodule.mem_sup]
  refine ⟨?_,fun h => ⟨_,G.re_clear _,_,h,add_sub_cancel _ _⟩⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  rw [map_add,G.re_eq hx,add_sub_add_left_eq_sub]
  exact S.skin.sub_mem hy (S.re_skin hy)

lemma mem_steamL (S : G.QSub) (X) : X ∈ S.steamL ↔ X - G.lieCc X ∈ S.skin := by
  have e : X - G.re X = (2⁻¹ : ℂ) • (X - G.lieCc X) := by
    rw [re,RealApproximation.re_eq]; module
  rw [S.steamL_re,e,S.skin.smul_mem_iff (by norm_num : (2⁻¹ : ℂ) ≠ 0)]

lemma steamL_bot : (⊥ : G.QSub).steamL = G.clear := by
  simp [steamL,skin_bot]

lemma Drop.steam (hs : S.Drop) : AnalyticSubgroup S.plus S.steamL := by
  obtain ⟨R,q,h⟩ := hs.normal.quotient
  have e : S.plus = (R.pts ℝ).comap q.hom :=
    Subgroup.ext fun g => (hs.mem_plus g).trans (h.real_iff g).symm
  have d : S.steamL = R.clear.comap q.dR := by
    refine Submodule.ext fun X => ?_
    rw [mem_steamL,← h.d_eq_zero,map_sub,sub_eq_zero,q.d_cc]
    exact eq_comm
  rw [e,d]
  exact R.steam_clear.comap q

end QSub

namespace Hom

lemma comap_steamL (f : G.Hom H) (T : H.QSub) :
    T.steamL.comap f.dR = (f.pull T).steamL := by
  refine Submodule.ext fun X => ?_
  change f.d X ∈ T.steamL ↔ _
  rw [T.mem_steamL,(f.pull T).mem_steamL,f.skin_pull,← f.d_cc,← map_sub]
  rfl

lemma map_steamL (f : G.Hom H) (h : f.push S = f.im ⊓ T) :
    S.steamL.map f.dR = T.steamL ⊓ f.im.skin.restrictScalars ℝ := by
  rw [QSub.steamL,Submodule.map_sup,map_clear,
    show (S.skin.restrictScalars ℝ).map f.dR =
      (f.push S).skin.restrictScalars ℝ from by rw [f.skin_push]; rfl,
    h,QSub.skin_inf]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · exact inf_le_inf T.clear_le le_rfl
    · exact fun _ e => ⟨T.steamL_skin e.2,e.1⟩
  · rintro X ⟨hx,hx'⟩
    have hr := f.im.re_skin hx'
    refine Submodule.mem_sup.mpr ⟨_,⟨H.re_clear _,hr⟩,_,
      ⟨f.im.skin.sub_mem hx' hr,(T.steamL_re _).mp hx⟩,add_sub_cancel _ _⟩

lemma map_warm_plus (f : G.Hom H) (hs : S.Drop) (ht : T.Drop) (h : f.push S = f.im ⊓ T) :
    (warm S.plus).map f.hom = warm (T.plus ⊓ f.im.inside) :=
  hs.steam.map_warm (ht.steam.inf f.im.steam) f (f.map_steamL h)

lemma onto_clear (f : G.Hom H) (hf : Function.Surjective f) : G.clear.map f.dR = H.clear := by
  rw [map_clear,f.im_top.mpr hf,QSub.skin_top]
  simp

lemma onto_real (f : G.Hom H) (hf : Function.Surjective f) :
    (warm (G.pts ℝ)).map f.hom = warm (H.pts ℝ) :=
  G.steam_clear.map_warm H.steam_clear f (f.onto_clear hf)

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieBaseImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Holo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SceneOps

/-!
Invariant differentials on analytified algebraic groups.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Plate Module
open scoped BSD.Common.Analytic

public noncomputable section

namespace BSD.Common.GS

/-- The scene of a group. -/
abbrev scene {k : Type} [CommRing k] (G : GS k) [G.IsSmooth] [G.FiniteType] [G.Separated]
    (b : k →+* ℂ) : Scene (G.pt b) := G.space.scene b

variable (G : GS ℂ) [G.IsSmooth] [G.FiniteType] [G.Separated]

lemma hol_exp :
    (Salon G.Lie).Hol (G.scene (.id ℂ)) G.exp :=
  fun z ↦ G.space.holAt_iff_analytic.mpr (G.analyticPtAt_exp z)


private lemma DTo_exp_zero (v : G.Lie) :
    (Room G.Lie).DTo (G.scene (.id ℂ)).toStage G.exp 0 0 v =
      (G.tangentLie (0 : G.pt (.id ℂ))).symm v := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (0 : G.pt (.id ℂ))
  apply c.dsplit_ext hc
  intro s
  change c.dcoord hc s _ = c.dlieAt hc s v
  have h := (G.hol_exp 0).smooth.dv_trans_of_eq
    (c.holAt_coord hc s).smooth (map_zero _)
  rw [c.dv_coord hc] at h
  calc
    _ = (Room G.Lie).dv _ 0 v := (LinearMap.congr_fun h v).symm
    _ = _ := by
      rw [Stage.dv,Stage.D_room]
      erw [(c.hasFDeriv_coord_exp hc s).restrictScalars ℝ |>.fderiv]
      rfl


lemma hol_exp_add (x : G.pt (.id ℂ)) :
    (Salon G.Lie).Hol (G.scene (.id ℂ)) (fun z ↦ G.exp z + x) := by
  have h := G.hol_exp.trans ((G.translate x).hol_app (.id ℂ))
  simp only [translate_app] at h
  erw [G.map_id x] at h
  exact h

omit [G.IsSmooth] [G.FiniteType] [G.Separated] in
private lemma tangentTo_translate (y : G.pt (.id ℂ)) (h : (G.translate y).app (.id ℂ) (0 : G.pt (.id ℂ)) = y)
    (v : G.Lie) :
    (G.translate y).tangentTo h ((G.tangentLie (0 : G.pt (.id ℂ))).symm v) = (G.tangentLie y).symm v := by
  apply Sch.Split.ext
  change ((G.tangentLie (0 : G.pt (.id ℂ))).symm v).gval + _ = ((G.tangentLie y).symm v).gval
  rw [tangentLie_zero_symm_gval,tangentLie_symm_gval]
  rfl


lemma DTo_exp_add (x : G.pt (.id ℂ)) (z : G.Lie) {y} (he : G.exp z + x = y)
    (v : G.Lie) :
    (Room G.Lie).DTo (G.scene (.id ℂ)).toStage (fun t ↦ G.exp t + x) z y v =
      (G.tangentLie y).symm v := by
  have ht : (G.translate y).app (.id ℂ) (0 : G.pt (.id ℂ)) = y := by
    erw [translate_app, G.map_id y,zero_add]
  have eq : (fun t ↦ G.exp t + x) =
      fun t ↦ (G.translate y).app (.id ℂ) (G.exp (t - z)) := by
    funext t
    erw [translate_app, G.map_id y,map_sub,← he,← add_assoc, sub_add_cancel]
  have hs : (Room G.Lie).SmoothAt (Room G.Lie) (fun t ↦ t-z) z :=
    Stage.smooth_room_iff.mpr (by fun_prop) z
  have hd : (Room G.Lie).DTo (Room G.Lie) (fun t ↦ t-z) z 0 v = v := by
    change fderiv ℝ (fun t ↦ t-z) z v = _
    rw [fderiv_sub_const,fderiv_fun_id]
    rfl
  have hf : (Room G.Lie).SmoothAt (G.scene (.id ℂ)).toStage G.exp 0 := (G.hol_exp 0).smooth
  have hok := ((G.translate y).hol_app (.id ℂ) (0 : G.pt (.id ℂ))).smooth
  rw [eq, hs.DTo_trans (hf.trans_of_eq hok (map_zero _)) (sub_self _)
      ((congrArg _ (map_zero G.exp)).trans ht),
    LinearMap.comp_apply,hd,hf.DTo_trans hok (map_zero _) ht, LinearMap.comp_apply,
    DTo_exp_zero,(G.translate y).DTo_app ht]
  exact G.tangentTo_translate y ht v


lemma D_exp (z v : G.Lie) :
    (Room G.Lie).D (G.scene (.id ℂ)).toStage G.exp z v =
      (G.tangentLie _).symm v := by
  simpa only [add_zero] using! G.DTo_exp_add 0 z (add_zero _) v

lemma localIso_exp_add (x : G.pt (.id ℂ)) (z : G.Lie) :
    ∃ g, (Salon G.Lie).LocalIso (G.scene (.id ℂ)) (fun t ↦ G.exp t + x) g z := by
  apply (G.hol_exp_add x z).localIso
  have h : (Salon G.Lie).D (G.scene (.id ℂ)).toStage (fun t ↦ G.exp t + x) z =
      (G.tangentLie (G.exp z + x)).symm.toLinearMap.restrictScalars ℝ := by
    ext v; exact G.DTo_exp_add x z rfl v
  rw [h]
  exact (G.tangentLie _).symm.bijective

lemma localIso_exp (z : G.Lie) :
    ∃ g, (Salon G.Lie).LocalIso (G.scene (.id ℂ)) G.exp g z := by
  simpa only [add_zero] using G.localIso_exp_add 0 z


/-- Invariant differential associated to a linear form. -/
def ensign : Dual ℂ G.Lie →ₗ[ℂ] (G.scene (.id ℂ)).Form where
  toFun ℓ x := Blade.of ((ℓ.comp (G.tangentLie x).toLinearMap).restrictScalars ℝ)
  map_add' _ _ := by
    funext x; rw [Pi.add_apply, ← map_add]; rfl
  map_smul' _ _ := by
    funext x; rw [Pi.smul_apply, ← map_smul]; rfl

variable (ℓ : Dual ℂ G.Lie)

lemma ensign_apply (x) :
    G.ensign ℓ x = Blade.of ((ℓ.comp (G.tangentLie x).toLinearMap).restrictScalars ℝ) :=
  by rfl

lemma deg_ensign : (G.scene (.id ℂ)).Deg 1 (G.ensign ℓ) :=
  (Stage.deg_iff_forall _).mpr fun x ↦ by rw [ensign_apply]; exact Blade.deg_of _


lemma pull_exp_add_ensign (x : G.pt (.id ℂ)) :
    (Room G.Lie).pull (G.scene (.id ℂ)).toStage (fun t ↦ G.exp t + x) (G.ensign ℓ) =
      (Room G.Lie).df ℓ := by
  change _ = (Room G.Lie).df (ℓ.restrictScalars ℝ)
  rw [Stage.df_linear]
  funext z
  erw [Stage.pull_apply, ensign_apply, Blade.pull_of]
  congr 1
  ext v
  change ℓ (G.tangentLie (G.exp z + x)
    ((Room G.Lie).DTo (G.scene (.id ℂ)).toStage (fun t ↦ G.exp t + x) z _ v)) = _
  rw [G.DTo_exp_add _ _ rfl,LinearEquiv.apply_symm_apply]
  rfl

lemma pull_exp_ensign :
    (Room G.Lie).pull (G.scene (.id ℂ)).toStage G.exp (G.ensign ℓ) =
      (Room G.Lie).df ℓ := by
  simpa only [add_zero] using G.pull_exp_add_ensign ℓ 0

lemma holo_ensign (x) :
    (G.scene (.id ℂ)).Holo (G.ensign ℓ) x := by
  obtain ⟨g,hg⟩ := G.localIso_exp_add x 0
  have h := hg.holo_iff (c := G.ensign ℓ)
  simp only [map_zero,zero_add] at h
  rw [h]
  erw [pull_exp_add_ensign]
  exact (Scene.hol_linear ℓ _).holo_df


lemma good_ensign (x) :
    (G.scene (.id ℂ)).Good (G.ensign ℓ) x :=
  (G.holo_ensign ℓ x).good

lemma high_ensign :
    (G.scene (.id ℂ)).High 1 (G.ensign ℓ) :=
  (Scene.high_iff_forall _).mpr fun x ↦
    (G.holo_ensign ℓ x).high_iff.mpr ((G.deg_ensign ℓ).apply x).high

lemma d_ensign :
    (G.scene (.id ℂ)).d (G.ensign ℓ) = 0 := by
  funext x
  obtain ⟨g,hg⟩ := G.localIso_exp_add x 0
  have h := hg.toLocalIso.pull_eq_iff (c := (G.scene (.id ℂ)).d (G.ensign ℓ)) (e := 0)
  simp only [map_zero] at h
  rw [map_zero,zero_add] at h
  rw [← h, ← (G.good_ensign ℓ _).d_pull hg.hol.smooth]
  erw [pull_exp_add_ensign]
  exact (Scene.hol_linear ℓ 0).smooth.d_df


open CategoryTheory

lemma pull_ensign {H : GS ℂ} [H.IsSmooth] [H.FiniteType] [H.Separated]
    (u : G ⟶ H) (m : Dual ℂ H.Lie) :
    (G.scene (.id ℂ)).pull (H.scene (.id ℂ)).toStage (u.app (.id ℂ)) (H.ensign m) =
      G.ensign (m.comp u.lie) := by
  funext x
  erw [Stage.pull_apply, ensign_apply, ensign_apply, Blade.pull_of]
  congr 1
  erw [u.space.D_app x]
  ext v
  exact congrArg m (u.tangentLie rfl v)


end BSD.Common.GS

end
end OAI.NumberTheory.BirchSwinnertonDyer

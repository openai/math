module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ensign

/-!
A smooth differential dual to a period on an elliptic curve,
vanishing near zero. Its class and pairing are computed separately.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Plate
open scoped BSD.Common.Analytic
open Filter Topology _root_.Matrix Matrix

noncomputable section

namespace BSD.Common.GS

-- Use space.scene in this file, as only privately importing Ensign.

variable (G : GS ℚ) [G.IsAV] (b : ℚ →+* ℂ)

public lemma hol_expB :
    (Salon (G.LieOver ℂ)).Hol (G.space.scene b) (G.expB b) := by
  rw [Subsingleton.elim b (algebraMap ℚ ℂ), expB_algebraMap_hom]
  exact (G.bc _).hol_exp

public lemma localIso_expB (z) :
    ∃ f, (Salon (G.LieOver ℂ)).LocalIso (G.space.scene b) (G.expB b) f z := by
  rw [Subsingleton.elim b (algebraMap ℚ ℂ), expB_algebraMap_hom]
  exact (G.bc _).localIso_exp z


public lemma pull_expB_injective :
    Function.Injective ((Room (G.LieOver ℂ)).pull (G.space.scene b).toStage (G.expB b)) := by
  intro a a' h
  funext x
  obtain ⟨z,rfl⟩ := G.expB_surjective b x
  obtain ⟨g,hg⟩ := G.localIso_expB b z
  exact hg.toLocalIso.pull_eq_iff.mp (congrFun h z)

public lemma exists_pull_expB (a : G.LieOver ℂ → Blade (G.LieOver ℂ))
    (ha : ∀ z x, a (z + G.perZ x) = a z) :
    ∃ ω, (Room (G.LieOver ℂ)).pull (G.space.scene b).toStage (G.expB b) ω = a := by
  obtain rfl := Subsingleton.elim b (algebraMap ℚ ℂ)
  let H := G.bc (algebraMap ℚ ℂ)
  have surj : Function.Surjective H.exp := by
    have h := G.expB_surjective (algebraMap ℚ ℂ)
    rw [expB_algebraMap_hom] at h
    exact h
  rw [expB_algebraMap_hom]
  change ∃ ω, (Room H.Lie).pull (H.scene _).toStage H.exp ω = a
  choose f hf using surj
  refine ⟨fun x ↦ Blade.pull ((H.tangentLie x).toLinearMap.restrictScalars ℝ) (a (f x)),?_⟩
  funext z
  rw [Stage.pull_apply]
  have hD :
      ((H.tangentLie (H.exp z)).toLinearMap.restrictScalars ℝ).comp
        ((Room H.Lie).D (H.scene _).toStage H.exp z) =
        (LinearMap.id : H.Lie →ₗ[ℝ] H.Lie) := by
    apply LinearMap.ext; intro v
    erw [LinearMap.comp_apply,H.D_exp]
    exact (H.tangentLie (H.exp z)).apply_symm_apply _
  erw [Blade.pull_pull,hD,Blade.pull_id]
  have ker : G.expB (algebraMap ℚ ℂ) (f (H.exp z) - z) = 0 := by
    rw [expB_algebraMap]
    change H.exp _ = 0
    rw [map_sub,hf,sub_self]
  obtain ⟨x,hx⟩ := G.exists_perZ _ ker
  exact (congrArg a ((eq_add_of_sub_eq' hx.symm))).trans (ha z x)

end BSD.Common.GS

namespace BSD.Common.EC

variable (E : EC ℚ) (b : ℚ →+* ℂ) (y : E.cofShape → ℤ)

public lemma smooth_bend_sheer :
    (Room (E.LieOver ℂ)).Smooth (Room ℂ) (fun z ↦ bend (E.sheer y z)) :=
  Stage.smooth_room_iff.mpr (Complex.ofRealCLM.contDiff.comp
    (bend_contDiff.comp (E.sheer y).toContinuousLinearMap.contDiff))

private lemma df_shift (x z) :
    (Room (E.LieOver ℂ)).df (fun t ↦ bend (E.sheer y t)) (z + E.perZ x) =
      (Room (E.LieOver ℂ)).df (fun t ↦ bend (E.sheer y t)) z := by
  have hs : (Room (E.LieOver ℂ)).Smooth (Room (E.LieOver ℂ))
      (fun z ↦ z + E.perZ x) := Stage.smooth_room_iff.mpr (by fun_prop)
  have h := congrFun (hs.pull_df (E.smooth_bend_sheer y)) z
  rw [Stage.pull_apply,Stage.D_room,fderiv_add_const,fderiv_fun_id] at h
  simp only [bend_sheer_add_perZ, Complex.ofReal_add] at h
  let k : ℂ := (((y ⬝ᵥ E.luff *ᵥ x : ℤ) : ℝ) : ℂ)
  let f : E.LieOver ℂ → ℂ := fun t ↦ bend (E.sheer y t)
  change Blade.pull LinearMap.id ((Room _).df f (z + E.perZ x)) =
    (Room _).df (f + fun _ ↦ k) z at h
  rw [Blade.pull_id,map_add,Stage.df_const,add_zero] at h
  exact h


public section

/-- A real differential dual to a period, vanishing near zero. -/
def flageta : (E.space.scene b).Form :=
  (E.exists_pull_expB b _ (fun z x ↦ E.df_shift y x z)).choose

lemma pull_expB_flageta :
    (Room (E.LieOver ℂ)).pull (E.space.scene b).toStage (E.expB b) (E.flageta b y) =
      (Room (E.LieOver ℂ)).df (fun z ↦ bend (E.sheer y z)) :=
  (E.exists_pull_expB b _ (fun z x ↦ E.df_shift y x z)).choose_spec

lemma good_flageta (x) : (E.space.scene b).Good (E.flageta b y) x := by
  obtain ⟨z,rfl⟩ := E.expB_surjective b x
  obtain ⟨g,hg⟩ := E.localIso_expB b z
  apply hg.toLocalIso.good_iff.mpr
  erw [pull_expB_flageta]
  exact (E.smooth_bend_sheer y z).good_df

lemma deg_flageta : (E.space.scene b).Deg 1 (E.flageta b y) := by
  rw [Stage.deg_iff]
  apply E.pull_expB_injective b
  rw [Stage.pull_part,pull_expB_flageta]
  exact (Stage.deg_iff _).mp (Stage.deg_df ..)

lemma d_flageta : (E.space.scene b).d (E.flageta b y) = 0 := by
  apply E.pull_expB_injective b
  rw [map_zero]
  funext z
  erw [← (E.good_flageta b y _).d_pull (E.hol_expB b z).smooth,pull_expB_flageta]
  exact (E.smooth_bend_sheer y z).d_df

lemma bar_flageta : (E.space.scene b).bar (E.flageta b y) = E.flageta b y := by
  apply E.pull_expB_injective b
  rw [Stage.pull_bar,pull_expB_flageta, Stage.bar_df]
  simp


lemma van_flageta :
    (E.space.scene b).Agree (0 : E.pt b) (E.flageta b y) 0 := by
  rw [← map_zero (E.expB b)]
  obtain ⟨g,hg⟩ := E.localIso_expB b 0
  apply hg.toLocalIso.agree_iff.mpr
  erw [map_zero,pull_expB_flageta]
  have ht : Tendsto (E.sheer y) (𝓝 0) (𝓝 0) := by
    simpa using (E.sheer y).continuous_of_finiteDimensional.tendsto 0
  have he : (fun z ↦ (bend (E.sheer y z):ℂ)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [ht.eventually bend_loc_zero] with z hz
    simp [show bend (E.sheer y z) = 0 from hz]
  filter_upwards [he.eventually_nhds] with z hz
  rw [Stage.df_congr _ hz,map_zero]

lemma pull_flageta_chart {X : Type} [TopologicalSpace X] {M : Stage X}
    {f : X → E.pt b} {u : X → E.LieOver ℂ} {x}
    (hu : M.SmoothAt (Room (E.LieOver ℂ)) u x)
    (h : f =ᶠ[𝓝 x] fun t ↦ E.expB b (u t)) :
    M.pull (E.space.scene b).toStage f (E.flageta b y) x =
      M.df (fun t ↦ bend (E.sheer y (u t))) x := by
  erw [M.pull_congr _ h, ← hu.pull_pull (E.hol_expB b _).smooth]
  rw [pull_expB_flageta, hu.pull_df (E.smooth_bend_sheer y _)]


lemma flageta_neg : E.flageta b (-y) = -E.flageta b y := by
  apply E.pull_expB_injective b
  rw [map_neg,pull_expB_flageta,pull_expB_flageta]
  simp only [map_neg,LinearMap.neg_apply,bend_neg,Complex.ofReal_neg]
  rw [← map_neg]; rfl

end
end BSD.Common.EC

end
end OAI.NumberTheory.BirchSwinnertonDyer

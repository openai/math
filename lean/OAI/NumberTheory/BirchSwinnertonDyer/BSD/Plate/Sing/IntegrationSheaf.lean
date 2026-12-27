module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GSSF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Unit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
Locality of integration gives a morphism of sheaves.
-/

open Shape _root_.Topology Topology Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Stage X} {B : Stage Y} {f : X → Y}

theorem exists_germ_dR (A : Stage X) (x : X) (s : A.deRham.stalk x) :
    ∃ a : A.dR, A.germ x a.val = s := by
  obtain ⟨u,h,rfl⟩ := A.exists_germ s
  obtain ⟨v,hv,e,-⟩ := h.exists_test univ_mem
  exact ⟨⟨v,hv.good⟩,e.symm.germ⟩

private theorem exists_integrateSheaf (A : Stage X) :
    ∃ w : A.deRham.Hom (SmCoSheaf A ℂ), ∀ (x : X) (a : A.dR),
      w x (A.germ x a.val) = (smShape A).germ ℂ x (integrate A a) := by
  let b : A.dR.BddBelow := ⟨_, A.dR_ge⟩
  let u := Sheaf.ofConst b (.id X) A.dRToΓ
  let v := Sheaf.ofConst b (.id X) (((smShape A).toΓ ℂ).comp (integrate A))
  have hu : u.Surjective := exists_germ_dR A
  have h (x : X) (a : A.dR) (e : u x a = 0) : v x a = 0 :=
    germ_eq_zero.mpr (integrate_zeroNear ((A.germ_eq_zero (A.dR_good a x)).mp e))
  exact ⟨u.desc v hu h, u.desc_apply v hu h⟩

@[no_expose]
def integrateSheaf (A : Stage X) : A.deRham.Hom (SmCoSheaf A ℂ) :=
  (exists_integrateSheaf A).choose

theorem integrateSheaf_germ (x : X) (a : A.dR) :
    integrateSheaf A x (A.germ x a.val) = (smShape A).germ ℂ x (integrate A a) :=
  (exists_integrateSheaf A).choose_spec x a

theorem integrateSheaf_Γ (a : A.dR) :
    (integrateSheaf A).Γ (A.dRToΓ a) = (smShape A).toΓ ℂ (integrate A a) := by
  ext x
  exact integrateSheaf_germ x a

theorem integrateSheaf_linear (A : Stage X) : (integrateSheaf A).Linear ℂ := by
  intro x c u
  obtain ⟨a,rfl⟩ := exists_germ_dR A x u
  suffices integrateSheaf A x (A.dRToΓ (c • a) x) =
      c • integrateSheaf A x (A.germ x a.val) by
    rw [A.dRToΓ_linear.map_smul] at this
    exact this
  rw [Stage.dRToΓ_apply, integrateSheaf_germ, integrateSheaf_germ,
    (integrate_linear A).map_smul, germ_smul]

theorem integrateSheaf_unit (A : Stage X) (x : X) (c : ℂ) :
    integrateSheaf A x (A.deRhamUnit x c) = (smShape A).sCnst ℂ x c := by
  rw [Stage.deRhamUnit_germ, sCnst_apply, ← integrate_const]
  exact integrateSheaf_germ (A := A) x (c • 1)

theorem integrateSheaf_pull (hf : A.Smooth B f) (x : X) (u : B.deRham.stalk (f x)) :
    integrateSheaf A x (A.deRhamPull B hf x u) =
      sPull (sm_cMap hf) ℂ x (integrateSheaf B (f x) u) := by
  obtain ⟨a,rfl⟩ := exists_germ_dR B _ u
  have e : A.deRhamPull B hf x (B.germ (f x) a.val) =
      A.germ x (A.dRPull B hf a).val :=
    A.deRhamPull_germ B hf (B.dR_good a _)
  rw [e, integrateSheaf_germ, integrateSheaf_germ, integrate_pull]
  exact (sPull_germ (sm_cMap hf) x (integrate B a)).symm

theorem integrateSheaf_bar (x : X) (u : A.deRham.stalk x) :
    integrateSheaf A x (A.deRhamBar x u) =
      (smShape A).sCoeff (starRingEnd ℂ).toAddMonoidHom x (integrateSheaf A x u) := by
  obtain ⟨a,rfl⟩ := exists_germ_dR A x u
  have e : A.deRhamBar x (A.germ x a.val) = A.germ x (A.dRBar a).val :=
    A.deRhamBar_germ (A.dR_good a _)
  rw [e, integrateSheaf_germ, integrateSheaf_germ, integrate_bar]
  exact (sCoeff_germ _ x (integrate A a)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

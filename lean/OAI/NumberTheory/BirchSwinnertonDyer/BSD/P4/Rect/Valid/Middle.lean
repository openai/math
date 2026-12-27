module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Comp.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PortExposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Stages

/-!
## The port is pro-pro

Elimination at a stage: after cancelling the tail observation
of the compact residues, only a bounded observation remains,
and the Laurent quotient at a fixed cutoff.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat P3.Stars _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Comp Truss

open scoped QuickProLimit

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
  {X : Raw p C} (x : Valid X)

lemma GL_project {i} (s : Scene) (h : i ⊆ s.face) :
    x.GL.app i ≫ project x.L s h = project x.G s h ≫ x.wGL s := by
  refine limit.hom_ext fun j ↦ ?_
  unfold wGL
  rw [assoc, assoc, limMap_π, project_π_assoc, project_π]
  exact x.GL_proj _ _ _

lemma wGL_mono (s : Scene) : Mono (x.wGL s) := by
  have : ∀ j, Mono ((x.bGL s).app j) := fun j ↦
    Pro.const.map_mono (x.gl.app (p.hand j))
  have := NatTrans.mono_of_mono_app (x.bGL s)
  exact lim.map_mono (x.bGL s)

variable [fl : Flooring p] {i : Finset ℝ} (d : Tableau p i)

abbrev portIn : x.wG d.s ⟶ x.wL d.s ⊞ x.Pc d :=
  biprod.lift (x.wGL d.s) (x.gpc d)

/-- Stage port formed with the observation stage of compact residues. -/
abbrev stagePort := cokernel (x.portIn d)

lemma stagePort_pro : PIP.ofPro.essImage (x.stagePort d) := by
  have := x.wGL_mono d.s
  obtain ⟨_, q⟩ := eliminate (x.wCG d.s d.y) (x.wGL d.s) (x.gpc d)
    (by rw [x.gpc_snd]; exact x.wGE_ses d.s d.y)
  obtain ⟨A, e⟩ := x.Early_const d
  exact ofPro_extension q ⟨Pro.const.obj A, e⟩ (x.w_fixed_laurent d.s d.y)

lemma V_app' (i : Finset ℝ) :
    IsSES (biprod.lift (x.GL.app i) (x.GR.app i)) (biprod.desc (x.LV.app i) (x.RV.app i)) :=
  (x.V_app i).biprod

lemma projectIn :
    biprod.lift (x.GL.app i) (x.GR.app i) ≫
      biprod.map (project x.L d.s d.face.ge) (x.pc d) =
    project x.G d.s d.face.ge ≫ x.portIn d := by
  unfold portIn
  apply biprod.hom_ext
  · rw [assoc, biprod.map_fst, biprod.lift_fst_assoc, x.GL_project,
      assoc _ (biprod.lift ..), biprod.lift_fst]
  · rw [assoc, biprod.map_snd, biprod.lift_snd_assoc, x.GR_pc,
      assoc _ (biprod.lift ..), biprod.lift_snd]

def port : x.V.obj i ⟶ x.stagePort d :=
  (x.V_app' i).desc
    (biprod.map (project x.L d.s d.face.ge) (x.pc d) ≫ cokernel.π (x.portIn d))
    (by rw [← assoc, x.projectIn, assoc, cokernel.condition, comp_zero])

lemma port_reel (i : Finset ℝ) :
    IsReel (fun d : Tableau p i ↦ x.port d) :=
  (project_reel x.G (x.g_tests.regular.post _) i).cok
    ((project_reel x.L (x.l_tests.regular.post _) i).biprod (x.pc_reel i))
    (x.V_app' i).toExactPair (x.V_app' i).epi _ _ (fun d ↦ .cokernel (x.portIn d))
    (fun _ ↦ inferInstance) x.projectIn (fun _ ↦ (x.V_app' i).g_desc _ _)

lemma middle_V (i) : IsIso ((middle C).app (x.V.obj i)) :=
  iso_limit _ (x.port_reel i).isLimit fun d ↦ (ofPro_iff.mp (x.stagePort_pro d)).1

lemma V_pp_impl (i : Finset ℝ) : (Pro.map Ind.yoneda).essImage (x.V.obj i) :=
  (Pro.isIso_ind_dup_iff _).mp (x.middle_V i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Spangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Stages


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
namespace BSD.P4.Rect
open SharedCat P3.Stars

universe v
variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C] {X : Raw p C}

namespace Valid
open Truss Gem
open scoped QuickProLimit

attribute [local instance_reducible] IP.const PIP.const PIP.ofPro

variable (x : Valid X)

def kγplus : x.k ⟶ x.γplus ⋙ embed := x.kγ ≫ x.γplusIso.inv
def KΓplus : x.K.diagram ⟶ x.Γplus.diagram ⋙ embed := x.KΓ ≫ x.ΓplusIso.inv

@[reassoc]
lemma KΓplus_proj {i} (s) (h : i ⊆ _) :
    x.KΓplus.app i ≫ embed.map (x.Γplus.proj s h) =
      x.K.proj s h ≫ x.kγplus.app s := by
  let B := x.Γplus.post embed
  change (x.KΓ.app i ≫ (x.Γ.map B x.γplusIso.inv).app i) ≫ B.proj s h =
    _ ≫ x.kγ.app s ≫ _
  rw [assoc, x.Γ.map_app_proj, ← assoc, KΓ, x.K.map_app_proj, assoc]

variable (s : Scene) (a : ℝ)

abbrev bγ := test x.γplus s
abbrev bHat := x.hatMove.stripe (p.crew s) a ⋙ Pro.const
abbrev bResid := test (x.z ⋙ Pro.const) s

def bγHat : x.bγ s ⟶ x.bHat s a where
  app j := x.pπ (p.hand j) a
  naturality _ _ f := x.γplus_inc (homOfLE f.le) _

abbrev bKγ : x.bK s ⟶ x.bγ s ⋙ embed := (restrict (p.crew s).ok).map x.kγplus
abbrev bγResid : x.bγ s ⋙ embed ⟶ x.bResid s :=
  (restrict (p.crew s).ok).map (x.γplusIso.hom ≫ x.γz)

abbrev hatIso :
    x.bHat s a ⋙ embed ≅ x.hatMove.stripe (p.crew s) a ⋙ PIP.ofPro :=
  Functor.isoWhiskerLeft _ (Pro.constCompMapIso Ind.yoneda)

def bEHat : x.bE s a ⟶ x.bHat s a ⋙ embed :=
  Functor.whiskerRight
    (show x.eMove.stripe (p.crew s) a ⟶ x.hatMove.stripe _ a ⋙ Ind.yoneda from
      ⟨fun j => (x.panel (p.hand j)).toHat a, fun _ _ _ => x.go_toHat _⟩)
    Pro.const ≫ (x.hatIso s a).inv

def bHatResid : x.bHat s a ⋙ embed ⟶ x.bResid s :=
  (x.hatIso s a).hom ≫ Functor.whiskerRight
    (show x.hatMove.stripe (p.crew s) a ⋙ Ind.yoneda ⟶ test x.z s from
      ⟨fun j => (x.panel (p.hand j)).residueπ a, fun _ _ f =>
        (x.residueπ_z_map (homOfLE f.le) _).symm⟩)
    Pro.const

lemma bγ_ses (j) : IsSES ((x.bKγ s).app j) ((x.bγResid s).app j) := by
  let i := (x.γplusIso.app (p.hand j))
  refine (x.γ_ses.app (p.hand j)).of_iso (.refl _) i.symm (.refl _) ?_ ?_
  · exact id_comp _
  · change i.inv ≫ i.hom ≫ _ = _ ≫ 𝟙 _
    rw [Iso.inv_hom_id_assoc, comp_id]
    rfl

lemma bHat_ses (j) : IsSES ((x.bEHat s a).app j) ((x.bHatResid s a).app j) := by
  let i := ((x.hatIso s a).app j)
  refine (((x.panel (p.hand j)).residue_ses a).map Pro.const).of_iso (.refl _) i.symm (.refl _) ?_ ?_
  · exact id_comp _
  · change i.inv ≫ i.hom ≫ _ = _ ≫ 𝟙 _
    rw [Iso.inv_hom_id_assoc, comp_id]
    rfl

lemma bSquare :
    x.bKγ s ≫ Functor.whiskerRight (x.bγHat s a) embed = x.bKE s a ≫ x.bEHat s a := by
  ext1
  funext j
  let t := p.hand j
  change ((x.panel t).germToHat ≫ (x.ppIso t).inv) ≫
    (Pro.map Ind.yoneda).map (x.pπ t a) =
    (x.panel t).inc a ≫ Pro.const.map ((x.panel t).toHat a) ≫ (Pro.mapConstIso _ _).inv
  rw [← assoc, Iso.eq_comp_inv, assoc, assoc, ← x.ppIso_inc,
    Iso.inv_hom_id_assoc, Panel.germToHat_inc]

lemma bResidSquare :
    Functor.whiskerRight (x.bγHat s a) embed ≫ x.bHatResid s a = x.bγResid s := by
  ext1
  funext j
  let t := p.hand j
  change (Pro.map Ind.yoneda).map (x.pπ t a) ≫ (Pro.mapConstIso _ _).hom ≫
    Pro.const.map ((x.panel t).residueπ a) =
    (x.ppIso t).hom ≫ (x.panel t).hatToResidue
  rw [Panel.hatToResidue_eq _ a, ppIso_inc_assoc]

abbrev wγ := limit (x.bγ s)
abbrev wHat := limit (x.bHat s a)
abbrev wγHat : x.wγ s ⟶ x.wHat s a := limMap (x.bγHat s a)
def wKγ : x.wK s ⟶ embed.obj (x.wγ s) :=
  limMap (x.bKγ s) ≫ (preservesLimitIso _ _).inv
def wEHat : x.wE s a ⟶ embed.obj (x.wHat s a) :=
  limMap (x.bEHat s a) ≫ (preservesLimitIso _ _).inv

lemma bγ_rich : Rich (x.bγ s) :=
  x.γplus_tests.rich_test s

lemma bHat_rich : Rich (x.bHat s a) :=
  (x.hat_stripe_rich s a).post Pro.const

lemma bResid_rich : Rich (x.bResid s) :=
  (x.z_tests.post Pro.const).rich_test s

lemma wPush : IsPushout (x.wKE s a) (x.wKγ s)
    (x.wEHat s a) (embed.map (x.wγHat s a)) := by
  let j := Functor.whiskerRight (x.bγHat s a) embed
  have h : IsSES (limMap (x.bKγ s)) (limMap (x.bγResid s)) :=
    (x.bK_rich s).ses ((x.bγ_rich s).post embed) (x.bResid_rich s) _ _ (x.bγ_ses s)
  have t : IsSES (limMap (x.bEHat s a)) (limMap (x.bHatResid s a)) :=
    (x.bE_rich s a).ses ((x.bHat_rich s a).post embed) (x.bResid_rich s) _ _ (x.bHat_ses s a)
  refine (push_of_SES (j := limMap j) (i := x.wKE s a) h t ?_ ?_).flip.of_iso
    (.refl _) (.refl _) (preservesLimitIso _ _).symm (preservesLimitIso _ _).symm
    (by simp) (id_comp _).symm (id_comp _).symm ?_
  · exact (Functor.map_commSq lim ⟨x.bSquare s a⟩).w
  · exact (lim.map_comp ..).symm.trans (congrArg lim.map (x.bResidSquare s a))
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, assoc, Iso.eq_inv_comp]
    change _ ≫ limMap _ = embed.map (limMap _) ≫ _
    refine limit.hom_ext fun i => ?_
    rw [assoc, assoc, limMap_π, preservesLimitIso_hom_π_assoc, preservesLimitIso_hom_π,
      ← Functor.map_comp, limMap_π, Functor.map_comp]
    rfl

@[reassoc] lemma project_KΓplus {i} (h : i ⊆ s.face) :
    x.KΓplus.app i ≫ embed.map (project x.Γplus s h) =
      project x.K s h ≫ x.wKγ s := by
  rw [wKγ, ← assoc, Iso.eq_comp_inv]
  refine limit.hom_ext fun j => ?_
  rw [assoc, assoc, assoc, limMap_π, project_π_assoc, preservesLimitIso_hom_π,
    ← Functor.map_comp, project_π]
  exact x.KΓplus_proj _ _

lemma up_pres : PreservesLimit (x.bγ s) up := (x.bγ_rich s).preserves up

lemma wDiamond : Diamond (x.wγHat s a) := by
  have := x.up_pres s
  exact Gem.lim (x.bγHat s a) (fun j => Gem.short_tail (x.panel (p.hand j)) a)
    (fun h => ((x.bγ_rich s).post up).ses
      ((x.bHat_rich s a).post S) ((x.bHat_rich s a).post T) _ _ h.app)

abbrev dustIso : wide (x.γplus ⋙ up) s ≅ up.obj (x.wγ s) :=
  letI := x.up_pres s
  (preservesLimitIso up (x.bγ s)).symm

abbrev dustProject {i} (h : i ⊆ s.face) :=
  project x.dust s h ≫ (x.dustIso s).hom

@[reassoc]
lemma spray_project {i} (h : i ⊆ s.face) :
    x.spray.app i ≫ S.map (project x.Γplus s h) =
      x.dustProject s h ≫ μ.app _ := by
  have := x.up_pres s
  refine (isLimitOfPreserves S (limit.isLimit (x.bγ s))).hom_ext fun j => ?_
  change _ ≫ S.map (limit.π (x.bγ s) j) =
    ((_ ≫ (preservesLimitIso up (x.bγ s)).inv) ≫ _) ≫ S.map (limit.π _ _)
  erw [assoc, ← Functor.map_comp, project_π, assoc, ← μ.naturality, assoc,
    preservesLimitIso_inv_π_assoc, project_π_assoc]
  exact x.spray_proj _ _

/-!
## Full stages; the kernel of duplication

The full stages, like compact but with step sum replaced by step product,
also exhibit the defining pushout relation. Thus these are really stages
for Full. The germ computes the duplication kernel stage by stage and on
the global face system.
-/

attribute [local instance] Abelian.hasFiniteBiproducts
variable [fl : Flooring p]
variable {i : Finset ℝ} (d : Tableau p i)

abbrev preCurtain : PP C := Pro.const.obj (Pro.const.obj (x.Early_const d).witness)
abbrev preCurtainIso : embed.obj (x.preCurtain d) ≅ x.Early d :=
  Pro.mapConstIso _ _ ≪≫ (x.Early_const d).getIso

abbrev fullStage := BinSum.std (x.preCurtain d) (x.wHat d.s d.y)
abbrev Pf := (x.fullStage d).pt

def γpf : x.wγ d.s ⟶ x.Pf d :=
  x.wγHat d.s d.y ≫ (x.fullStage d).inr

lemma pf_diamond : Diamond (x.γpf d) :=
  (x.wDiamond d.s d.y).adjoin _ (η_finite _)

abbrev castStage :=
  ((x.fullStage d).image embed).changeLegs (x.preCurtainIso d) (.refl _)

def calf : x.Pc d ⟶ embed.obj (x.Pf d) :=
  (BinSum.std _ _).map (x.castStage d) (𝟙 _) (x.wEHat d.s d.y)

lemma pf_push :
    IsPushout (x.wKE d.s d.y ≫ biprod.inr) (x.wKγ d.s)
      (x.calf d) (embed.map (x.γpf d)) := by
  have q : (x.castStage d).inr = embed.map (x.fullStage d).inr := id_comp _
  rw [γpf, embed.map_comp, ← q]
  exact (x.wPush ..).paste_horiz (Gem.push_inr (BinSum.std _ _) (x.castStage d) _)

abbrev plusF := x.ΓplusIso.hom ≫ x.ΓF

lemma plusPush : IsPushout x.KR x.KΓplus x.RF x.plusF :=
  x.F_square.of_iso (.refl _) (.refl _) x.ΓplusIso.symm (.refl _)
    (by simp) (id_comp _).symm (by simp) (by simp [plusF])

lemma plusPush_app (i) : IsPushout (x.KR.app i) (x.KΓplus.app i)
    (x.RF.app i) (x.plusF.app i) :=
  x.plusPush.map ((evaluation _ _).obj i)

abbrev ppD := project x.Γplus d.s d.face.ge

def pf : x.F.obj i ⟶ embed.obj (x.Pf d) :=
  (x.plusPush_app i).desc (x.pc d ≫ x.calf d)
    (embed.map (x.ppD d) ≫ embed.map (x.γpf d)) (by
      rw [x.KR_pc_assoc, project_KΓplus_assoc, ← (x.pf_push d).w, assoc])

lemma plusF_pf : x.plusF.app i ≫ x.pf d = embed.map (x.ppD d) ≫ embed.map (x.γpf d) :=
  (x.plusPush_app i).inr_desc ..

lemma pf_reel (i) : IsReel (fun d : Tableau p i => x.pf d) :=
  (project_reel x.K x.k_tests.regular i).pushout (x.pc_reel i)
    ((project_reel x.Γplus x.γplus_tests.regular i).map embed)
    (x.plusPush_app i) _ _ _ _ x.pf_push x.KR_pc (fun _ => x.project_KΓplus ..)
    (fun _ => (x.plusPush_app i).inl_desc ..) x.plusF_pf

open CategoryTheory.Functor

lemma pf_ess (i) : embed.essImage (x.F.obj i) :=
  embed.essImage.prop_of_isLimit (x.pf_reel i).isLimit fun d => ⟨x.Pf d, ⟨.refl _⟩⟩

abbrev encore := Functor.essImage.liftFunctor _ _ x.pf_ess
abbrev encoreIso : x.encore ⋙ embed ≅ x.F := Functor.essImage.liftFunctorCompIso ..

def starActor : x.Γplus.diagram ⟶ x.encore :=
  ((whiskeringRight _ _ _).obj embed).preimage (x.plusF ≫ x.encoreIso.inv)

lemma starActor_link : whiskerRight x.starActor embed ≫ x.encoreIso.hom = x.plusF := by
  change ((whiskeringRight _ _ _).obj embed).map (preimage _ _) ≫ _ = _
  rw [map_preimage, assoc, Iso.inv_hom_id, comp_id]

def encoreStage : x.encore.obj i ⟶ x.Pf d :=
  embed.preimage ((x.encoreIso.app i).hom ≫ x.pf d)

lemma encore_reel (i) : IsReel (fun d : Tableau p i => x.encoreStage d) := by
  refine .reflect embed ((x.pf_reel i).iso (x.encoreIso.app i).symm (fun _ => .refl _) fun d => ?_)
  rw [encoreStage, map_preimage, Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.refl_hom, comp_id]

lemma starActor_stage :
    x.starActor.app i ≫ x.encoreStage d = x.ppD d ≫ x.γpf d := by
  have e : embed.map (x.starActor.app i) ≫ (x.encoreIso.app i).hom = x.plusF.app i :=
    NatTrans.congr_app x.starActor_link i
  apply embed.map_injective
  rw [map_comp, map_comp, encoreStage, map_preimage, ← assoc, e, plusF_pf]

lemma dust_reel (i) :
    IsReel (fun d : Tableau p i => x.dustProject d.s d.face.ge) :=
  (project_reel x.dust (x.γplus_tests.post up).regular i).iso (.refl _)
    (fun d => x.dustIso d.s) (fun _ => id_comp _)

/-- The global duplication kernel, by the computation on full stages. -/
def theatre : x.Theatre where
  play := x.encore
  model := x.encoreIso
  actor := x.starActor
  link := x.starActor_link
  effect := .of_app fun i => by
    refine (x.dust_reel i).ses ((x.encore_reel i).map S) ((x.encore_reel i).map T)
      _ _ (fun d => x.pf_diamond d) (fun d => ?_) (fun d => (η.naturality _).symm)
    change (x.spray.app i ≫ S.map (x.starActor.app i)) ≫ _ = _
    rw [assoc, ← map_comp, starActor_stage, map_comp, spray_project_assoc]
    rw [dustProject, assoc]

end Valid
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer

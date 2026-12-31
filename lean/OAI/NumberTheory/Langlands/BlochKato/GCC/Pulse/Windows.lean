module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Calibration
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Ordinary
import OAI.NumberTheory.Langlands.BlochKato.GCC.RenderPlay
import OAI.NumberTheory.Langlands.PeterWeyl
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.WD.WDEuler

/-! # Every good quotient is realized by a good window -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false
open Module FRep Prolongation WeilDegree

variable {p : ℕ} [Fact p.Prime] [PeriodRings] [LocalWDData] {ι : QpBar p ≃+* ℂ}
  {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
  {D : Wall ι W}
  {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp}
  {L : Source v →ₜ* W}

variable [GeoAPI] [IndGeomAPI]

private abbrev q := ClosureHom.id ℚ

omit [LocalWDData] in
private theorem row_prod {U V : FRep (QpBar p) (AbsGal ℚ)} (hu : Eligible U) (hv : Eligible V) :
    (D.label.row q (U.prod V)).Iso ((D.label.row q U).prod (D.label.row q V)) := by
  rw [D.label_row _ (hu.prod hv), D.label_row _ hu, D.label_row _ hv]
  let a := slot ι U hu
  let b := slot ι V hv
  let c := slot ι _ (hu.prod hv)
  obtain ⟨f⟩ : c.val.Iso (a.val.prod b.val) := map_prod_iso ..
  refine ⟨.mk f.toLinearEquiv (fun k => LinearMap.ext fun x => ?_)⟩
  exact Prod.ext
    (D.natural q (s := c) (t := a) ((a.val.fst b.val).comp f.toIntertwiningMap) k x)
    (D.natural q (s := c) (t := b) ((a.val.snd b.val).comp f.toIntertwiningMap) k x)

variable {G : Type} [Group G] [TopologicalSpace G] {r : W →ₜ* G}
    (hr : Function.Surjective r)
    (full : Full D.label) (good : Good ι D.label r v)

private def Lifts (D : Wall ι W) (v : FinPlace ℚ) (r : W →ₜ* G) (Y : FRep ℂ G) : Prop :=
  ∃ X, Eligible X ∧ (X.wd v).Unramified ∧
    (D.label.row q X).Iso (Y.comp (r.comp (KF.subtype W q)).toMonoidHom)

omit [PeriodRings] [LocalWDData] [GeoAPI] [IndGeomAPI] in
private theorem kernel {H : Type} [Group H] {X Y : FRep ℂ H} (h : X.Iso Y) (a : H) :
    X.ρ a = 1 ↔ Y.ρ a = 1 := by
  suffices ∀ {V Z : FRep ℂ H}, V.Iso Z → Z.ρ a = 1 → V.ρ a = 1 from
    ⟨this h.symm,this h⟩
  rintro V Z ⟨e⟩ r
  refine LinearMap.ext fun x => e.injective ?_
  have hx := e.comm a x
  rw [r] at hx
  exact hx

include hr full good

omit [GeoAPI] [IndGeomAPI] in
private theorem lifts_simple {Y : FRep ℂ G} (hc : Y.IsContinuous) (hs : Y.Simple) :
    Lifts D v r Y := by
  let f := r.comp (KF.subtype W q)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨g,rfl⟩ := hr y
    exact ⟨⟨g,(mem_KF ..).mpr ⟨_,ClosureHom.id_galMap_apply _⟩⟩,rfl⟩
  obtain ⟨X,hx,ss,i⟩ := full.exists_iso q (Y.comp f.toMonoidHom)
    (hc.comp _ f.continuous) (hs.comp_of_surjective hf)
  refine ⟨X, ⟨hx,ss.semisimple⟩, ?_, i⟩
  have fac : Factors r (D.label.row q X) := by
    intro z hz
    rw [kernel i]
    change Y.ρ (r z) = 1
    rw [hz,map_one]
  have hu := good X hx ss fac
  rwa [localWd,wd_twist_unramified,wd_map_unramified] at hu

variable [LocalWDTheory]

private theorem lifts {Y : FRep ℂ G} (hs : Y.Semisimple) :
    Y.IsContinuous → Lifts D v r Y := by
  refine hs.induction (P := fun Y => Y.IsContinuous → Lifts D v r Y) ?_ ?_ ?_
  · intro _ _ i ih hc
    obtain ⟨X,hx,h,j⟩ := ih (i.isContinuous_iff.mpr hc)
    exact ⟨X,hx,h,j.trans (i.comp _)⟩
  · intro _
    refine ⟨0,eligible_zero,localWD_zero.unramified_iff.mpr WD.unramified_zero, ?_⟩
    rw [D.label_row _ eligible_zero]
    exact (iso_zero_iff _).mpr ((dim_map _ _).trans (dim_zero ..))
  · intro Y Z hs _ ih hc
    obtain ⟨X,hx,u,i⟩ := lifts_simple hr full good
      (hc.of_injective (Y.inl Z) (fun _ _ h => congrArg Prod.fst h)) hs
    obtain ⟨X',hx',u',i'⟩ := ih (hc.of_injective (Y.inr Z) (fun _ _ h => congrArg Prod.snd h))
    refine ⟨_,hx.prod hx',?_,(row_prod hx hx').trans (i.prod i')⟩
    exact ((hx.1.loc v).localWD_prod (hx'.1.loc v)).unramified_iff.mpr
      ((WD.unramified_prod ..).mpr ⟨u,u'⟩)

omit hr good
theorem supply : WindowSupply D v := by
  intro G _ _ _ r hr good
  obtain ⟨U,h⟩ := exists_urep_injective (G := G)
  let Y := ofMatrix U.ρ
  have hc : Y.IsContinuous := by
    rw [isContinuous_iff_matrix (ofMatrixBasis U.ρ)]
    change Continuous (⇑((ofMatrix U.ρ).toMatrix (ofMatrixBasis U.ρ)))
    rw [toMatrix_ofMatrixBasis]
    exact U.continuous_ρ
  have hf : Function.Injective Y.ρ := Matrix.toLin'.injective.comp h
  obtain ⟨X,hx,u,i⟩ := lifts hr full good hc.unitary.semisimple hc
  rw [D.label_row _ hx] at i
  refine ⟨X,hx,u,(slot ι X hx).property, fun g => ?_⟩
  let k : KF W q := ⟨g,(mem_KF ..).mpr ⟨_,ClosureHom.id_galMap_apply _⟩⟩
  change D.act (slot ι X hx) k = 1 ↔ _
  rw [← D.see_self]
  have ker := kernel i k
  change (D.see _ _ k).val = 1 ↔ Y.ρ (r g) = 1 at ker
  rw [← Y.ρ.map_one, hf.eq_iff] at ker
  exact ⟨fun h => ker.mp (by rw [h]; rfl), fun h => Units.ext (ker.mpr h)⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

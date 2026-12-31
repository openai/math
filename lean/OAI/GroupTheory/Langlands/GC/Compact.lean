module

public import OAI.GroupTheory.Langlands.GC.Cx.Pi
public import OAI.GroupTheory.Langlands.GC.Cx.Rel
public import OAI.GroupTheory.Langlands.GC.GMod.SES

/-!
# Compact cohomology for a family of localization maps
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

/-- A family of continuous homomorphisms into G. -/
structure Loc (G : Type) [Group G] [TopologicalSpace G] where
  I : Type
  J : I → Type
  [groups : ∀ v, Group (J v)]
  [spaces : ∀ v, TopologicalSpace (J v)]
  [top : ∀ v, IsTopologicalGroup (J v)]
  r : ∀ v, J v →ₜ* G

namespace Loc

attribute [instance] groups spaces top

variable {G : Type} [Group G] [TopologicalSpace G]
  (L : Loc G) (A : GMod G) {i : ℕ}

/-- Product complex of ordinary local cochains. -/
abbrev localCx : Cx := Cx.pi fun v ↦ (A.res (L.r v)).cx

/-- Localization on cochains. -/
def loc : Cx.Hom A.cx (L.localCx A) := Cx.Hom.pi fun v ↦ A.restrict (L.r v)

theorem loc_val (x) (v) :
    (L.loc A).f i x v = (A.restrict (L.r v)).f i x := rfl

/-- Fiber complex, differential (dx, loc x − dy). -/
abbrev compact : Cx := (L.loc A).rel

/-- "Compact support": relative to all localization maps; ordinary local cochains. -/
abbrev Hc := (L.compact A).H

/-- Product of local cohomology groups. -/
abbrev P (i) := ∀ v, (A.res (L.r v)).H i

abbrev piH (i) : (L.localCx A).H i ≃+ L.P A i := Cx.piH _ _

/-- Localization. -/
def locH (i) : A.H i →+ L.P A i :=
  AddMonoidHom.mk' (fun x v ↦ A.resH (L.r v) i x) fun _ _ ↦ funext fun _ ↦ map_add _ _ _

theorem locH_val (x) (v) :
    L.locH A i x v = A.resH (L.r v) i x := rfl

theorem piH_loc (x) : L.piH A i ((L.loc A).h i x) = L.locH A i x :=
  funext fun v ↦ Cx.Hom.pi_h _ _ v

abbrev forget (i) : L.Hc A i →+ A.H i := (L.loc A).relFst.h _

def bd (i) : L.P A i →+ L.Hc A (i+1) :=
  ((L.loc A).bd _).comp (L.piH A _).symm.toAddMonoidHom

theorem bd_piH (x) : L.bd A i (L.piH A i x) = (L.loc A).bd i x :=
  congrArg _ ((L.piH A i).symm_apply_apply x)

theorem bd_cls (x : (L.localCx A).X i) (hx : ∀ v, (A.res (L.r v)).cx.d i (x v) = 0) :
    L.bd A i (fun v ↦ (A.res (L.r v)).cx.cls (x v)) = (L.compact A).cls (0,x) := by
  have hy := (Cx.pi_cycle _).mpr hx
  rw [← show L.piH A i ((L.localCx A).cls x) = _ from funext (Cx.piH_cls hy), bd_piH]
  exact (L.loc A).bd_cls hy

theorem exact_loc (i) : Function.Exact (L.forget A i) (L.locH A i) := by
  intro x
  rw [← piH_loc, EmbeddingLike.map_eq_zero_iff]
  exact (L.loc A).rel_exact i x

theorem exact_bd (i) : Function.Exact (L.locH A i) (L.bd A i) := by
  intro x
  obtain ⟨x,rfl⟩ := (L.piH A i).surjective x
  rw [bd_piH, (L.loc A).rel_exact_bd i x]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,(L.piH_loc A y).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,(L.piH A i).injective ((L.piH_loc A y).trans hy)⟩

theorem exact_forget (i) : Function.Exact (L.bd A i) (L.forget A (i+1)) := by
  intro x
  rw [forget, (L.loc A).rel_exact_fst i x]
  exact ⟨fun ⟨y,hy⟩ ↦ ⟨_, (L.bd_piH A y).trans hy⟩, fun ⟨y,hy⟩ ↦ ⟨_,hy⟩⟩

theorem injective_forget_zero : Function.Injective (L.forget A 0) :=
  (L.loc A).relFst_inj_zero

end Loc

namespace GMod

variable {G : Type} [Group G] [TopologicalSpace G] {A B D : GMod G}
  (L : Loc G)

def Hom.mapLocal (f : Hom A B) : Cx.Hom (L.localCx A) (L.localCx B) :=
  Cx.Hom.piMap fun v ↦ (f.res (L.r v)).map

theorem Hom.mapLocal_f (f : Hom A B) (i x v) :
    (f.mapLocal L).f i x v = (f.res (L.r v)).map.f i (x v) := rfl

def Hom.mapCompact (f : Hom A B) : Cx.Hom (L.compact A) (L.compact B) :=
  (L.loc A).relMap (L.loc B) f.map (f.mapLocal L) fun _ _ ↦ rfl

theorem Hom.mapCompact_f (f : Hom A B) (i x) :
    (f.mapCompact L).f i x = (f.map.f i x.1, (f.mapLocal L).prev i x.2) := rfl

abbrev Hom.Hc (f : Hom A B) (i) : L.Hc A i →+ L.Hc B i :=
  (f.mapCompact L).h i

@[simp] theorem Hom.id_Hc (i x) : (id A).Hc L i x = x := by
  refine Cx.Hom.h_id _ ?_ x
  intro y
  exact Prod.ext rfl (by cases i <;> rfl)

@[simp] theorem Hom.comp_Hc (g : Hom B D) (f : Hom A B) (i x) :
    (g.comp f).Hc L i x = g.Hc L i (f.Hc L i x) := by
  symm
  refine Cx.Hom.h_comp _ _ _ ?_ x
  intro y
  exact Prod.ext rfl (by cases i <;> rfl)

theorem Hom.forget_Hc (f : Hom A B) (i x) :
    L.forget B i (f.Hc L i x) = f.H i (L.forget A i x) := by
  let s := f.map.comp (L.loc A).relFst
  exact (Cx.Hom.h_comp _ _ s (fun _ ↦ rfl) _).trans (Cx.Hom.comp_h _ _ _)

theorem Hom.Hc_bd (f : Hom A B) (i x) :
    f.Hc L (i+1) (L.bd A i x) =
      L.bd B i (fun v ↦ (f.res (L.r v)).H i (x v)) := by
  choose y hy hy' using fun v ↦ (A.res (L.r v)).cx.exists_cls (x v)
  rw [← funext hy', L.bd_cls A y hy]
  have h (v) := ((f.res (L.r v)).map.h_cls (hy v))
  have hz (v) := ((f.res (L.r v)).map.cycle (hy v))
  rw [funext h, L.bd_cls B _ hz]
  have h0 : (L.compact A).d (i+1) (0,y) = 0 := (L.loc A).cycle_relIn ((Cx.pi_cycle _).mpr hy)
  rw [Hom.Hc, (f.mapCompact L).h_cls h0, mapCompact_f, map_zero]
  rfl

variable [IsTopologicalGroup G]

theorem exact_mapCompact (f : Hom A B) (g : Hom B D) (inj : Function.Injective f.f)
    (exact : Function.Exact f.f g.f)
    (reflect : ∀ {X : Type} [TopologicalSpace X] (u : X → A),
      Continuous (f.f ∘ u) → Continuous u)
    (section' : ∃ u : D → B, Continuous u ∧ ∀ x, g.f (u x) = x) :
    Cx.Exact (f.mapCompact L) (g.mapCompact L) :=
  (exact_map f g inj exact reflect section').relMap
    (Cx.Exact.piMap fun v ↦ exact_map (f.res (L.r v)) (g.res (L.r v)) inj exact reflect section')
    _ _ _ _ _

theorem exact_mapCompact_discrete (f : Hom A B) (g : Hom B D)
    [DiscreteTopology B] [DiscreteTopology D] (inj : Function.Injective f.f)
    (exact : Function.Exact f.f g.f) (surj : Function.Surjective g.f) :
    Cx.Exact (f.mapCompact L) (g.mapCompact L) :=
  (exact_map_discrete f g inj exact surj).relMap
    (Cx.Exact.piMap fun v ↦ exact_map_discrete (f.res (L.r v)) (g.res (L.r v)) inj exact surj)
    _ _ _ _ _

end GMod

end OAI.GroupTheory.Langlands.GC

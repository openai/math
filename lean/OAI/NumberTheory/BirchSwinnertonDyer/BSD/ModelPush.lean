module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.PushTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.GlobalPush

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}
variable {D : Type*} [Category* D] [Preadditive D]
  [∀ a b : D, TopologicalSpace (a ⟶ b)] [IsTopCat D]
  (F : C ⥤ D) [F.Additive]



namespace Wide
namespace Band

variable {X Y : Band C} (hX : X.CanPush F) (hY : Y.CanPush F)
  (c : X.Coords) (d : Y.Coords)

abbrev Coords.push : (X.push F hX).Coords where
  incl k l := (c.incl k l).map F
  proj k l := (c.proj k l).map F
  proj_incl k l := by rw [← DSeq.Hom.map_comp,c.proj_incl,DSeq.Hom.map_mask]; rfl
  incl_proj_tr a b := by rw [← DSeq.Hom.map_comp,c.incl_proj_tr a b]; rfl
  incl_unit i := by rw [c.incl_unit,DSeq.Hom.map_ιCore]; rfl

lemma Coords.push_col {U} (x : X.Local U) :
    (c.push F hX).col (x.push F hX) = (c.col x).map F := by
  obtain ⟨_,hx⟩ := x.int_depth
  refine (c.push F hX).col_eq (hx.push F hX) ((c.col_allows.mpr hx).map F) fun l => ?_
  change _ ≫ (c.proj _ _).map F = _
  rw [← DSeq.Hom.map_comp,c.col_proj hx,Local.push_app _ _ hx]; rfl

lemma Hom.push_laurent (f : X ⟶ Y) :
    (f.push F hX hY).laurent (c.push F hX) (d.push F hY) = (f.laurent c d).map F := by
  apply hom_ext'
  intro j i
  obtain ⟨_,a⟩ := f.int_low i
  obtain ⟨_,b⟩ := f.int_high (j+1)
  rw [Hom.laurent_apply _ _ _ (a.push F hX hY) (b.push F hX hY) le_rfl (lt_add_one _),
      DSeq.Hom.map_apply F (f.laurent c d), f.laurent_apply c d a b le_rfl (lt_add_one _),
      f.push_app F hX hY a b, F.map_comp,F.map_comp]
  rfl

end Band

variable {X Y : Wide V C} (hX : X.CanPush F) (hY : Y.CanPush F)
  (c : X.Coords) (d : Y.Coords)

abbrev Coords.push : (X.push F hX).Coords :=
  ⟨fun v => (c.band v).push F (hX.band v)⟩

lemma Coords.push_expand (v) {b} (hb : X.High b) :
    (c.push F hX).expand v hb = (c.expand v hb).map F := by
  rw [expand, expand, ← (c.band v).push_col F (hX.band v), atBand_push F hX,F.map_id]; rfl

lemma Coords.push_expandAll (s) {b} (hb : X.High b) :
    (c.push F hX).expandAll s hb = (c.expandAll s hb).map F := by
  simp only [expandAll,DSeq.Hom.map_σlift, push_expand]

lemma Hom.AllowsOff.push {C : Type u₀} [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] {V : Type}
    {D : Type*} [Category* D] [Preadditive D] [∀ a b : D, TopologicalSpace (a ⟶ b)] [IsTopCat D]
    (F : C ⥤ D) [F.Additive] {X Y : Wide V C} (hX : X.CanPush F) (hY : Y.CanPush F)
    {f : X ⟶ Y} {s a b} (h : f.AllowsOff s a b) :
    (f.push F hX hY).AllowsOff s a b :=
  fun _ hv => (h hv).push F _ _

lemma Hom.push_LA (f : X ⟶ Y) (s) :
    (f.push F hX hY).LA (c.push F hX) (d.push F hY) s = (f.LA c d s).map F := by
  simp only [LA,DSeq.Hom.map_sigmaMap, localMap_push, Band.Hom.push_laurent]

end Wide

namespace Laurent
open Wide

variable {X X' : Wide V C} (hX : X.CanPush F) (hX' : X'.CanPush F) {s : Finset V} {a a' : Pole V}

abbrev Layout.push (L : Layout X s a) : Layout (X.push F hX) s a where
  nonempty := L.nonempty
  H := L.H
  pos := L.pos
  high := L.high
  low := L.low
  Γobj i := F.obj (L.Γobj i)
  Yobj i := F.obj (L.Yobj i)
  Γ_some x := congrArg F.obj (L.Γ_some x)
  Y_some x := congrArg F.obj (L.Y_some x)

namespace Model

variable {c : X.Coords} {c' : X'.Coords} (M : Model c s a) (N : Model c' s a')

abbrev push : Model (c.push F hX) s a where
  toLayout := M.toLayout.push F hX
  incl := M.incl.map F
  proj := M.proj.map F
  ret := M.ret.map F
  sec := M.sec.map F
  gen i := F.map (M.gen i)
  incl_proj := by rw [← DSeq.Hom.map_comp,M.incl_proj,DSeq.Hom.map_zero]
  incl_ret := by rw [← DSeq.Hom.map_comp,M.incl_ret,DSeq.Hom.map_id]
  sec_proj := by rw [← DSeq.Hom.map_comp,M.sec_proj,DSeq.Hom.map_id]
  total := by simpa using! congrArg (DSeq.Hom.map F) M.total
  ret_row x := by simpa [eqToHom_map] using! congrArg (DSeq.Hom.map F) (M.ret_row x)
  sec_col x := by simpa [eqToHom_map] using! congrArg (DSeq.Hom.map F) (M.sec_col x)
  expand_proj hb h := by rw [Coords.push_expandAll,← DSeq.Hom.map_comp,M.expand_proj hb h,DSeq.Hom.map_zero]
  gen_expand i := by
    rw [Coords.push_expandAll]
    simpa using congrArg (DSeq.Hom.map F) (M.gen_expand i)

lemma push_embed {b} (hb : X.High b) (h : Covers s a b) :
    (M.push F hX).embed hb h = (M.embed hb h).map F := by
  rw [embed,embed,Coords.push_expandAll,DSeq.Hom.map_comp]

lemma push_exp (v) : (M.push F hX).exp v = (M.exp v).map F := by
  apply (M.push F hX).embed_ext
  intro b hb h
  rw [embed_exp, push_embed, Coords.push_expand, ← DSeq.Hom.map_comp,embed_exp]

lemma push_read {v} (hv : v ∉ s) {k} (l) (hk : k ≤ -a v) :
    (M.push F hX).read hv l hk = (M.read hv l hk).map F := by
  apply (M.push F hX).embed_ext
  intro b hb h
  rw [embed_read, push_embed, ← DSeq.Hom.map_comp,embed_read]
  rfl

lemma push_actΓ (f : X ⟶ X') :
    (M.push F hX).actΓ (N.push F hX') (f.push F hX hX') = (M.actΓ N f).map F := by
  rw [actΓ,actΓ,f.push_LA F,DSeq.Hom.map_comp,DSeq.Hom.map_comp]

lemma push_actY (f : X ⟶ X') :
    (M.push F hX).actY (N.push F hX') (f.push F hX hX') = (M.actY N f).map F := by
  rw [actY,actY,f.push_LA F,DSeq.Hom.map_comp,DSeq.Hom.map_comp]

end Model
end Laurent

/-! ## Naturality -/

section
variable {F} {G : C ⥤ D} [G.Additive] (α : F ⟶ G)

/-- Diagonal on mapped sequences induced by a natural transformation. -/
abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DSeq.mapNat (X : DSeq C) : X.map F.obj ⟶ X.map G.obj :=
  DSeq.diag (fun i => α.app (X.obj i))

@[reassoc] lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DSeq.mapNat_naturality {X Y : DSeq C} (f : X ⟶ Y) :
    f.map F ≫ Y.mapNat α = X.mapNat α ≫ f.map G :=
  hom_ext' fun y x => by
    rw [mapNat, mapNat, comp_diag_apply,diag_comp_apply]
    exact α.naturality _

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DSeq.mapNat_core
    {C : Type u₀} [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] {D : Type*} [Category* D] [Preadditive D]
    [∀ a b : D, TopologicalSpace (a ⟶ b)] [IsTopCat D]
    {F : C ⥤ D} [F.Additive] {G : C ⥤ D} [G.Additive] (α : F ⟶ G) (U : C) :
    (core U).mapNat α = coreMap (α.app U) :=
  hom_ext' (by rintro ⟨⟩ ⟨⟩; simp [mapNat])

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DSeq.ext_map {X : DSeq C} {Y : DSeq D}
    {f g : X.map F.obj ⟶ Y}
    (h : ∀ {U : C} (ξ : core U ⟶ X), ξ.map F ≫ f = ξ.map F ≫ g) : f = g :=
  ιCore_ext fun i => by simpa using h (X.ιCore i)

open Wide

lemma Wide.Band.pushNat_laurent {X : Band C}
    (xf : X.CanPush F) (xg : X.CanPush G) (c : X.Coords) :
    (pushNat α xf xg).laurent (c.push F xf) (c.push G xg) = X.LA.mapNat α := by
  apply ext_map (X:=X.LA)
  intro U ξ
  obtain ⟨x,rfl⟩ := c.col.surjective ξ
  rw [mapNat_naturality,mapNat_core,
      ← c.push_col F xf, ← c.push_col G xg,
      Band.Hom.col_laurent, Band.Local.map_pushNat, Band.Coords.col_pre]

variable {X : Wide V C} (xf : X.CanPush F) (xg : X.CanPush G)

lemma Wide.pushNat_LA (c : X.Coords) (s : Finset V) :
    (pushNat α xf xg).LA (c.push F xf) (c.push G xg) s = (X.LA s).mapNat α := by
  apply σι_ext
  intro i
  have z := DSeq.mapNat_naturality α (σι (X.areas s) i)
  rw [DSeq.Hom.map_σι,DSeq.Hom.map_σι] at z
  rw [Wide.Hom.σι_LA]
  exact ((Band.pushNat_laurent α (xf.band i) (xg.band i) (c.band i)) =≫ _).trans z.symm

namespace Laurent.Model

variable {c : X.Coords} {s : Finset V} {a : Pole V} (M : Model c s a)

lemma pushNat_actΓ :
    (M.push F xf).actΓ (M.push G xg) (pushNat α xf xg) = M.Γ.mapNat α := by
  rw [actΓ,pushNat_LA]
  change M.incl.map F ≫ _ ≫ M.ret.map G = _
  rw [mapNat_naturality_assoc, ← DSeq.Hom.map_comp,M.incl_ret,
      DSeq.Hom.map_id,Category.comp_id]

lemma pushNat_actY :
    (M.push F xf).actY (M.push G xg) (pushNat α xf xg) = M.Y.mapNat α := by
  rw [actY,pushNat_LA]
  change M.sec.map F ≫ _ ≫ M.proj.map G = _
  rw [mapNat_naturality_assoc, ← DSeq.Hom.map_comp,M.sec_proj,
      DSeq.Hom.map_id,Category.comp_id]

end Laurent.Model
end

/-! ## Growth -/

variable {F} {T : TameSys C} [T.Law] {S : TameSys D}
  {I : Type} {u : I → ℝ} (p : T.Preserves S F)
include p

namespace Wide.Band.Coords

variable {X : I → Band C} {c : ∀ i, (X i).Coords} (xf : ∀ i, (X i).CanPush F)

lemma Test.push (hc : Test T u c) : Test S u (fun i => (c i).push F (xf i)) where
  obj := hc.obj.push p _
  incl mk ml := (hc.incl mk ml).map p
  proj mk ml := (hc.proj mk ml).map p

lemma Tame.push (hc : Tame T u c) : Tame S u (fun i => (c i).push F (xf i)) :=
  fun _ _ r e => (hc r e).push p _

end Wide.Band.Coords

variable {X : I → Wide V C} {c : ∀ i, (X i).Coords} (xf : ∀ i, (X i).CanPush F)
  {h : V → ℝ}

lemma Wide.Coords.Tame.push (hc : Tame T h u c) :
    Tame S h u (fun i => (c i).push F (xf i)) where
  obj := hc.obj.push p _
  bands _ _ r e _ mv := (hc.bands r e mv).push p _

namespace Laurent.Model

variable {s : I → Finset V} {a : I → Wide.Pole V} {M : ∀ i, Model (c i) (s i) (a i)}

lemma Tame.push (hm : Tame T h u M) : Tame S h u (fun i => (M i).push F (xf i)) where
  coords := hm.coords.push p _
  ms := hm.ms
  ma := hm.ma
  mH := hm.mH
  incl := hm.incl.map p
  ret := hm.ret.map p
  proj := hm.proj.map p
  sec := hm.sec.map p
  generators _ _ r e x mx := by
    have q := hm.test r e
    exact p.map (q.Γ.get x mx)
      (q.obj.here.E (q.genPole x mx) (fun _ => Layout.genHigh ..)) (q.gen x mx)

end Laurent.Model
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer

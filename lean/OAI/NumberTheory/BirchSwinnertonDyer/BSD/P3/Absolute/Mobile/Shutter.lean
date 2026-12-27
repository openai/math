module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Cascade
public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Pro-quotients

For a decreasing family indexed by thickness knobs, form
the limit of the quotients in the pro-category. Objectwise we
can now apply the absolute-simplex dévissage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open SharedCat

namespace Mobile
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J K R : Finset ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type}

structure Shutter (I : Type) (A : C) where
  level : Wind I → Subobject A
  anti : Antitone level

namespace Shutter
variable {A B : C} (S : Shutter I A) {T : Shutter I B} {d e : Wind I}
variable {Z : Pro C}

abbrev modAt (d) := (S.level d).quot
abbrev q (d) := (S.level d).proj

def drop (h : d ≤ e) : S.modAt e ⟶ S.modAt d :=
  Subobject.quotOfLE (S.anti h)

@[reassoc] lemma q_drop (h : d ≤ e) : S.q e ≫ S.drop h = S.q d :=
  Subobject.proj_quotOfLE _

def row : (Wind I)ᵒᵖ ⥤ C where
  obj d := S.modAt d.unop
  map h := S.drop (leOfHom h.unop)
  map_id d := by rw [← cancel_epi (S.q d.unop),q_drop,Category.comp_id]
  map_comp {d _ _} _ _ := by rw [← cancel_epi (S.q d.unop),q_drop,q_drop_assoc,q_drop]

def obj : Pro C := limit (S.row ⋙ Pro.const)

def atD (d) : S.obj ⟶ Pro.const.obj (S.modAt d) :=
  limit.π (S.row ⋙ Pro.const) (.op d)

@[reassoc] lemma at_drop (h : d ≤ e) :
    S.atD e ≫ Pro.const.map (S.drop h) = S.atD d :=
  limit.w (S.row ⋙ Pro.const) (homOfLE h).op

lemma obj_ext {f g : Z ⟶ S.obj}
    (h : ∀ d, f ≫ S.atD d = g ≫ S.atD d) : f = g :=
  limit.hom_ext (F := S.row ⋙ Pro.const) (fun _ => h _)

section
variable (f : ∀ d, Z ⟶ Pro.const.obj (S.modAt d))
    (h : ∀ ⦃d e⦄ (k : d ≤ e), f e ≫ Pro.const.map (S.drop k) = f d)

def lift : Z ⟶ S.obj :=
  limit.lift (S.row ⋙ Pro.const)
    ⟨Z,⟨fun d => f d.unop,fun _ _ g => (Category.id_comp _).trans (h (leOfHom g.unop)).symm⟩⟩

@[reassoc] lemma lift_at (d) : S.lift f h ≫ S.atD d = f d :=
  limit.lift_π ..

end

def emit : Pro.const.obj A ⟶ S.obj :=
  S.lift (fun d => Pro.const.map (S.q d)) (by intros; rw [← Functor.map_comp,q_drop])

@[reassoc] lemma emit_at (d) : S.emit ≫ S.atD d = Pro.const.map (S.q d) :=
  S.lift_at ..

lemma factor (f : S.obj ⟶ Pro.const.obj B) :
    ∃ d, ∃ g, S.atD d ≫ g = f := by
  obtain ⟨d,g,k⟩ := Pro.stage (limit.isLimit (S.row ⋙ Pro.const)) f
  exact ⟨d.unop,g,k⟩

lemma vanish (f : S.obj ⟶ Pro.const.obj B) (h : S.emit ≫ f = 0) : f = 0 := by
  obtain ⟨d,g,rfl⟩ := S.factor f
  have : g = 0 := by
    rw [← cancel_epi (Pro.const.map (S.q d)),← emit_at_assoc,h,comp_zero]
  rw [this,comp_zero]

instance epi_emit : Epi S.emit := by
  constructor
  intro Z f g h
  rw [← sub_eq_zero]
  apply (Pro.presentationIsLimit Z).hom_ext
  intro i
  change (f-g) ≫ Pro.presentationπ Z i = 0 ≫ _
  rw [zero_comp]
  exact S.vanish _ (by rw [← Category.assoc,Preadditive.comp_sub,h,sub_self,zero_comp])

def Continuous (f : A ⟶ B) : Prop :=
  ∃ d, S.level d ≤ kernelSubobject f

lemma factor_cont (f : A ⟶ B) (h : S.Continuous f) :
    ∃ g, S.emit ≫ g = Pro.const.map f := by
  obtain ⟨d,k⟩ := h
  refine ⟨S.atD d ≫ Pro.const.map (cokernel.desc _ f (Subobject.le_kernel_iff.mp k)), ?_⟩
  rw [emit_at_assoc,← Pro.const.map_comp,cokernel.π_desc]

def desc (f : A ⟶ B) (h : S.Continuous f) : S.obj ⟶ Pro.const.obj B :=
  (S.factor_cont f h).choose

@[reassoc] lemma emit_desc (f : A ⟶ B) (h) :
    S.emit ≫ S.desc f h = Pro.const.map f :=
  (S.factor_cont f h).choose_spec

def Fits (T : Shutter I B) (f : A ⟶ B) : Prop :=
  ∀ e, ∃ d, (S.level d).push f ≤ T.level e

lemma Fits.cont {f : A ⟶ B} (h : S.Fits T f) (e) :
    S.Continuous (f ≫ T.q e) := by
  obtain ⟨d,k⟩ := h e
  exact ⟨d,by rw [Subobject.kernel_comp,Subobject.kernel_proj]
              exact Subobject.push_le_iff_le_pull.mp k⟩

def map (f : A ⟶ B) (h : S.Fits T f) : S.obj ⟶ T.obj :=
  T.lift (fun e => S.desc _ (Fits.cont _ h e)) (by
    intro d e k
    rw [← cancel_epi S.emit,emit_desc_assoc,emit_desc,← Functor.map_comp,
        Category.assoc,q_drop])

@[reassoc] lemma emit_map (f : A ⟶ B) (h : S.Fits T f) :
    S.emit ≫ S.map f h = Pro.const.map f ≫ T.emit :=
  T.obj_ext (fun _ => by rw [Category.assoc,map,lift_at,emit_desc,Category.assoc,emit_at,Functor.map_comp])

lemma map_at (f : A ⟶ B) (h : S.Fits T f)
    (k : (S.level d).push f ≤ T.level e) :
    S.map f h ≫ T.atD e = S.atD d ≫ Pro.const.map (Subobject.quotMap f k) := by
  rw [← cancel_epi S.emit,emit_map_assoc,emit_at_assoc,emit_at,
    ← Functor.map_comp,← Functor.map_comp,Subobject.proj_quotMap]

lemma drop_iso (h : d ≤ e) (k : S.level d ≤ S.level e) :
    IsIso (S.drop h) :=
  ⟨Subobject.quotOfLE k,
   by rw [← cancel_epi (S.q e),q_drop_assoc,Subobject.proj_quotOfLE,Category.comp_id],
   by rw [← cancel_epi (S.q d),Subobject.proj_quotOfLE_assoc,q_drop,Category.comp_id]⟩

end Shutter

structure Darkroom (J : Finset ℝ) (T I : Type) (A : C) where
  raw : Wallpaper J T A
  sh (s a) : Shutter I (raw.obj s a)
  stable {s r a b} (u : s ≤ r) (h : Same s a b) (d) :
    ((sh s a).level d).push (raw.act u h) ≤ (sh r b).level d

namespace Darkroom
variable {A : C} {T : Type}
variable (D : Darkroom J T I A)
variable {s r : Faces J} {a b c : ℝ → T} {d e : Wind I}

lemma fits (u : s ≤ r) (h : Same s a b) :
    (D.sh s a).Fits (D.sh r b) (D.raw.act u h) :=
  fun d => ⟨d,D.stable ..⟩

open Shutter

abbrev paper : Wallpaper J T (Pro.const.obj A) where
  obj s a := (D.sh s a).obj
  act u h := Shutter.map _ _ (D.fits u h)
  self s a := by
    rw [← cancel_epi (D.sh s a).emit,emit_map,Wallpaper.self,Pro.const.map_id,
        Category.id_comp,Category.comp_id]
  two {s _ _ a _ _} _ _ _ _ := by
    rw [← cancel_epi (D.sh s a).emit,emit_map_assoc,emit_map,emit_map,← Category.assoc,
        ← Functor.map_comp,Wallpaper.two]
  leg s a := Pro.const.map (D.raw.leg s a) ≫ (D.sh s a).emit
  along _ _ := by
    rw [Category.assoc,emit_map,← Category.assoc,← Functor.map_comp,Wallpaper.along]

@[reassoc] lemma emit_act (u : s ≤ r) (h : Same s a b) :
    (D.sh s a).emit ≫ D.paper.act u h = Pro.const.map (D.raw.act u h) ≫ (D.sh r b).emit :=
  emit_map _ _ (D.fits u h)

abbrev stage (a : ℝ → T) (d : Wind I) : Diagram J C where
  obj s := (D.sh s a).modAt d
  map f := Subobject.quotMap _ (D.stable (leOfHom f) .refl d)
  map_id s := by rw [← cancel_epi ((D.sh s a).q d),Subobject.proj_quotMap,
      Wallpaper.self,Category.id_comp,Category.comp_id]
  map_comp {s _ _} _ _ := by
    rw [← cancel_epi ((D.sh s a).q d),Subobject.proj_quotMap,
      Subobject.proj_quotMap_assoc,Subobject.proj_quotMap,Wallpaper.two_assoc]

@[reassoc] lemma q_stage (f : s ⟶ r) :
    (D.sh s a).q d ≫ (D.stage a d).map f =
    D.raw.act (leOfHom f) .refl ≫ (D.sh r a).q d :=
  Subobject.proj_quotMap _ (D.stable ..)

def wire (a d) : Legs (D.stage a d) A where
  app s := D.raw.leg s a ≫ (D.sh s a).q d
  along _ := by rw [Category.assoc,q_stage,Wallpaper.along_assoc]

private def unroll (a : ℝ → T) : (Wind I)ᵒᵖ ⥤ Diagram J C where
  obj d := D.stage a d.unop
  map g := {
    app s := (D.sh s a).drop (leOfHom g.unop)
    naturality s _ f := by
      rw [← cancel_epi ((D.sh s a).q _),q_stage_assoc _ f,q_drop_assoc,q_drop,q_stage _ f]
  }
  map_id _ := NatTrans.ext (funext fun s => (D.sh s a).row.map_id _)
  map_comp f g := NatTrans.ext (funext fun s => (D.sh s a).row.map_comp f g)

private abbrev winding (a : ℝ → T) : (Wind I)ᵒᵖ ⥤ Diagram J (Pro C) :=
  D.unroll a ⋙ (Functor.whiskeringRight _ _ _).obj Pro.const

private def spool (a : ℝ → T) : Cone (D.winding a) where
  pt := D.paper.row a
  π := {
    app d := {
      app s := (D.sh s a).atD d.unop
      naturality _ _ f := Shutter.map_at _ _ (D.fits (leOfHom f) .refl) (D.stable (leOfHom f) .refl _)
    }
    naturality _ _ g := NatTrans.ext (funext fun s =>
      (Category.id_comp _).trans ((D.sh s a).at_drop (leOfHom g.unop)).symm)
  }

theorem expect {τ : Prop} {idx : ℝ → I} (inj : Set.InjOn idx J)
    (size : 4 ≤ J.card) {p : Fee C}
    (agree : ∀ a (s : Faces J) (d e : Wind I), (∀ i ∈ s.val, d (idx i) = e (idx i)) →
      (D.sh s a).level d ≤ (D.sh s a).level e)
    (good : ∀ a d, Rich τ (D.wire a d) p)
    {S} (suite : Wallpaper.Suites J S) :
    Expect τ (reach J) (D.paper.hang S) (p.post Pro.const) := by
  have : AB5StarOfSize.{0,0} (Pro C) := ⟨fun _ _ _ => inferInstance⟩
  have := AB4Star.of_AB5Star.{0} (Pro C)
  refine (Wallpaper.rich _ size ?_ suite).expect
  intro a
  refine rich_of_wind inj size ?_ (c := D.spool a) ?_ (b := fun d => (D.wire a d.unop).post Pro.const)
    ?_ (fun d => (good a d.unop).post _)
  · intro d e k s eq
    have := (D.sh s a).drop_iso k (agree a s d e eq)
    exact inferInstanceAs (IsIso (Pro.const.map ((D.sh s a).drop k)))
  · exact evaluationJointlyReflectsLimits _ (fun s => limit.isLimit ((D.sh s a).row ⋙ Pro.const))
  · intro s
    change (_ ≫ (D.sh s a).emit) ≫ (D.sh s a).atD ⊥ = Pro.const.map (_ ≫ _)
    rw [Category.assoc, emit_at, Functor.map_comp]

end Darkroom
end Mobile
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer

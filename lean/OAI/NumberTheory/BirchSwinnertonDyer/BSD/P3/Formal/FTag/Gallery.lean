module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Spool

/-!
# Describing a tag by ind-pro stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Formal

namespace FTag

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y V W U : C}

section
variable (t : FTag X) {x : U ⟶ X} (h : Feeds t.ba x)

/-- Arrows to bounded, and formal. -/
def bound : U ⟶ t.b := h.choose
def cert : U ⟶ t.f := t.bound h ≫ t.bf
@[reassoc] lemma bound_ba : t.bound h ≫ t.ba = x := h.choose_spec

lemma zero_cert (y : V ⟶ U) : y ≫ t.cert h = 0 ↔ Feeds t.ka (y ≫ x) := by
  unfold cert

  rw [← Category.assoc]
  conv_rhs => rw [← t.bound_ba h, ← Category.assoc, ← t.kb_ba]
  constructor
  · intro e; exact Feeds.post ⟨_, t.ses.lift_f _ e⟩ _
  · intro p
    obtain ⟨_,e⟩ := Feeds.strip t.ba p
    rw [← e, Category.assoc, t.ses.zero, comp_zero]

lemma cert_mono [Mono x] (k : IsZero t.k) : Mono (t.cert h) := by
  refine Preadditive.mono_of_cancel_zero _ (fun y e => ?_)
  obtain ⟨_,r⟩ := (t.zero_cert h y).mp e
  rw [← cancel_mono x, ← r, k.eq_of_src t.ka 0, comp_zero, zero_comp]

lemma cert_pre (i : V ⟶ U) {y : V ⟶ X} (k : Feeds t.ba y) (e : i ≫ x = y) :
    i ≫ t.cert h = t.cert k := by
  unfold cert
  rw [← Category.assoc]
  congr 1
  rw [← cancel_mono t.ba, Category.assoc, t.bound_ba, t.bound_ba, e]

lemma Maps.square {t : FTag X} {u : FTag Y} {f : X ⟶ Y} (m : t.Maps u f)
    (h : Feeds t.ba x) (i : U ⟶ V) {y : V ⟶ Y} (k : Feeds u.ba y) (e : x ≫ f = i ≫ y) :
    t.cert h ≫ m.f = i ≫ u.cert k := by
  unfold cert
  rw [Category.assoc, m.bf, ← Category.assoc, ← Category.assoc i]
  congr 1
  rw [← cancel_mono u.ba, Category.assoc, Category.assoc, m.ba,
    t.bound_ba_assoc, u.bound_ba, e]

section
variable [IsIso t.ba]

def total : X ⟶ t.f := t.cert (Feeds.of_isIso _ (𝟙 _))

lemma zero_total (y : V ⟶ X) : y ≫ t.total = 0 ↔ Feeds t.ka y := by
  rw [total, t.zero_cert, Category.comp_id]

lemma total_eq : t.total = inv t.ba ≫ t.bf := by
  unfold total cert; congr 1
  rw [← cancel_mono t.ba, t.bound_ba, IsIso.inv_hom_id]

instance : Epi t.total := by rw [total_eq]; infer_instance

lemma cert_total : t.cert h = x ≫ t.total :=
  (t.cert_pre _ x h (Category.comp_id _)).symm

end
end

namespace Maps
variable {t : FTag X} {u : FTag Y} [IsIso t.ba] {f : X ⟶ Y} (m : t.Maps u f)

lemma total_cert (k : Feeds u.ba f) : t.total ≫ m.f = u.cert k :=
  (m.square _ (𝟙 _) k rfl).trans (Category.id_comp _)

@[reassoc] lemma total [IsIso u.ba] : t.total ≫ m.f = f ≫ u.total :=
  (m.total_cert (Feeds.of_isIso ..)).trans (u.cert_total _)

end Maps

lemma mono_via_epi (q : U ⟶ X) [Epi q] (f : X ⟶ Y)
    (h : ∀ {Z} (y : Z ⟶ U), y ≫ q ≫ f = 0 → y ≫ q = 0) : Mono f := by
  refine Preadditive.mono_of_cancel_zero _ (fun g e => ?_)
  rw [← cancel_epi (pullback.fst g q), comp_zero, pullback.condition]
  apply h
  rw [← pullback.condition_assoc, e, comp_zero]

lemma Maps.mono_f {t : FTag X} {u : FTag Y} [IsIso t.ba]
    {f : X ⟶ Y} (m : t.Maps u f)
    (h : ∀ {Z} (y : Z ⟶ X), Feeds u.ka (y ≫ f) → Feeds t.ka y) :
    Mono m.f := by
  have k : Feeds u.ba f := by
    refine ⟨inv t.ba ≫ m.b, ?_⟩
    rw [Category.assoc, m.ba, IsIso.inv_hom_id_assoc]
  refine mono_via_epi t.total _ (fun y => ?_)
  rw [m.total_cert k,u.zero_cert,t.zero_total]
  exact h y

universe v u
variable {A : Type u} [Category.{v} A] [Abelian A]
variable {I : Type} [SmallCategory I]

attribute [local instance] IsFiltered.isConnected

/-- Present f as a filtered colimit of stages if bounded elements
are covered. -/
def colimit_cover {X : Ind A} (t : FTag X)
    [IsFiltered I] {F : I ⥤ Ind A} (g : F ⟶ (Functor.const I).obj t.f)
    (mono : ∀ i, Mono (g.app i))
    (cover : ∀ {P} (x : Ind.yoneda.obj P ⟶ X) (h : Feeds t.ba x),
      ∃ i, Feeds (g.app i) (t.cert h)) :
    IsColimit (Cocone.mk t.f g) := by
  let c := Cocone.mk t.f g
  let d : colimit F ⟶ t.f := colimit.desc F c
  have sq (i) : colimit.ι F i ≫ d = g.app i := colimit.ι_desc ..
  have md : Mono d :=
    (colimit.isColimit F).mono_of_mono_comp _ (fun i => (sq i).symm ▸ mono i)
  have fac : Feeds d t.bf := by
    refine Feeds.of_legs t.b.presentationIsColimit (fun i => ?_)
    let x := t.b.presentationCocone.ι.app i
    have h : Feeds t.ba (x ≫ t.ba) := ⟨x,rfl⟩
    obtain ⟨j,k⟩ := cover _ h
    have e : t.bound h = x := (cancel_mono t.ba).mp (t.bound_ba _)
    erw [cert,e] at k
    exact Feeds.trans ⟨_,sq j⟩ k
  have ed : Epi d := by
    obtain ⟨x,e⟩ := fac
    have : Epi (x ≫ d) := by rw [e]; infer_instance
    exact epi_of_epi x _
  have : IsIso ((colimit.isColimit F).desc c) := isIso_of_mono_of_epi d
  exact (colimit.isColimit F).ofPointIso

/-- A tower of quotients of X whose common kernel is k. -/
structure Tower {X : A} (t : FTag (Ind.yoneda.obj X)) (F : I ⥤ A) where
  π : (Functor.const I).obj X ⟶ F
  epi : ∀ i, Epi (π.app i)
  ker : ∀ {Z} (y : Z ⟶ Ind.yoneda.obj X), Feeds t.ka y ↔ ∀ i, y ≫ Ind.yoneda.map (π.app i) = 0

namespace Tower
set_option backward.isDefEq.respectTransparency false
variable {X : A} {t : FTag (Ind.yoneda.obj X)} [IsIso t.ba] {F : I ⥤ A} (d : Tower t F)
attribute [instance] epi

lemma ker_zero (i) : kernel.ι t.total ≫ Ind.yoneda.map (d.π.app i) = 0 :=
  (d.ker _).mp ((t.zero_total _).mp (kernel.condition _)) i

def proj (i) : t.f ⟶ Ind.yoneda.obj (F.obj i) :=
  (IsSES.kernel t.total).desc _ (d.ker_zero i)

@[reassoc] lemma total_proj (i) : t.total ≫ d.proj i = Ind.yoneda.map (d.π.app i) :=
  (IsSES.kernel t.total).g_desc _ _

abbrev cone : Cone (F ⋙ Ind.yoneda) := Cone.mk t.f {
  app := d.proj
  naturality := fun i j w => (Category.id_comp _).trans (by
    change d.proj j = _ ≫ Ind.yoneda.map (F.map w)
    rw [← cancel_epi t.total, d.total_proj, d.total_proj_assoc,
      ← Functor.map_comp, ← d.π.naturality]
    exact congrArg (Ind.yoneda.map ·) (Category.id_comp _).symm)
}

variable [IsCofiltered I] [HasLimitsOfShape I A] [HasExactLimitsOfShape I A]

def isLimit : IsLimit d.cone := by
  let h := isLimitOfPreserves Ind.yoneda (limit.isLimit F)
  let u : t.f ⟶ Ind.yoneda.obj (limit F) := h.lift d.cone
  have sq (i) : t.total ≫ u ≫ Ind.yoneda.map (limit.π F i) =
      Ind.yoneda.map (d.π.app i) :=
    (congrArg (t.total ≫ ·) (h.fac _ _)).trans (d.total_proj i)
  have : Mono u := by
    refine mono_via_epi t.total _ (fun y e => (t.zero_total y).mpr ((d.ker y).mpr (fun i => ?_)))
    rw [← sq, ← Category.assoc t.total, ← Category.assoc, e, zero_comp]
  have : Epi d.π := NatTrans.epi_of_epi_app _
  have : Epi (limMap d.π) := inferInstanceAs (Epi (lim.map d.π))
  have : Nonempty I := IsCofiltered.nonempty
  let B := (Functor.const I).obj X
  let p : limit B ⟶ X := limit.π B (Classical.arbitrary I)
  have pp (i) : p = limit.π B i := by
    have e {j k} (f : j ⟶ k) : limit.π B j = limit.π B k :=
      (Category.comp_id _).symm.trans (limit.w B f)
    exact (e (IsCofiltered.minToLeft _ i)).symm.trans (e (IsCofiltered.minToRight _ _))
  have e : (Ind.yoneda.map p ≫ t.total) ≫ u = Ind.yoneda.map (limMap d.π) := by
    refine h.hom_ext (fun i => ?_)
    change (_ ≫ u) ≫ Ind.yoneda.map (limit.π F i) = _ ≫ Ind.yoneda.map (limit.π F i)
    rw [Category.assoc, Category.assoc, sq, ← Functor.map_comp (f := limMap d.π), limMap_π]
    exact (congrArg (fun a => Ind.yoneda.map a ≫ _) (pp i)).trans (Ind.yoneda.map_comp ..).symm
  have : Epi ((Ind.yoneda.map p ≫ t.total) ≫ u) := by rw [e]; infer_instance
  have := epi_of_epi (Ind.yoneda.map p ≫ t.total) u
  have : IsIso (h.lift d.cone) := isIso_of_mono_of_epi u
  exact h.ofPointIso

end Tower
end FTag
end BSD.P3.Formal

end OAI.NumberTheory.BirchSwinnertonDyer

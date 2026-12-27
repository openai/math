module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Diptych
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo

/-!
# From full panel data to the bands
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex

namespace BSD.P3.Absolute.Mobile

open SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {J : Finset ℝ} {X Y Z : Diagram J C} {A : C} {τ : Prop} {p : Fee C}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Total filtration as a diagram of subobjects. -/
structure Scale (X : Diagram J C) where
  val (i : ℝ) (s : Faces J) : Subobject (X.obj s)
  anti {i j} : i ≤ j → ∀ s, val j s ≤ val i s
  along i {s t : Faces J} (f : s ⟶ t) : Subobject.MapsTo (X.map f) (val i s) (val i t)

namespace Scale
variable (S : Scale X) {i j : ℝ} {s t : Faces J}

abbrev layer (i : ℝ) : Diagram J C where
  obj s := S.val i s
  map f := (S.along i f).restrict
  map_id s := by rw [← cancel_mono (S.val i s).arrow]; simp
  map_comp {s t u} f g := by rw [← cancel_mono (S.val i u).arrow]; simp

abbrev fromLayer (i) : S.layer i ⟶ X where
  app s := (S.val i s).arrow
  naturality _ _ f := (S.along i f).restrict_arrow

abbrev down (h : i ≤ j) : S.layer j ⟶ S.layer i where
  app s := Subobject.ofLE _ _ (S.anti h s)
  naturality s t f := by
    rw [← cancel_mono (S.val i t).arrow]; simp [layer]

lemma down_fromLayer (h : i ≤ j) : S.down h ≫ S.fromLayer i = S.fromLayer j :=
  NatTrans.ext (funext fun _ => Subobject.ofLE_arrow _)

lemma mono_down (h : i ≤ j) : Mono (S.down h) :=
  (NatTrans.mono_iff_mono_app _).mpr (fun _ => inferInstance)

abbrev loft : Altitude J C where
  obj i := S.layer i.unop
  map f := S.down (leOfHom f.unop)
  map_id _ := NatTrans.ext (funext fun _ => Subobject.ofLE_refl _)
  map_comp _ _ := NatTrans.ext (funext fun _ => (Subobject.ofLE_comp_ofLE ..).symm)

abbrev drop (h : i ≤ j) := cokernel.π (S.down h)

lemma kernel_drop (h : i ≤ j) (s : Faces J) :
    kernelSubobject ((S.drop h).app s) = (S.val j s).pull (S.val i s).arrow := by
  have e := (ExactPair.cokernel (S.down h)).app s
  calc
    _ = imageSubobject ((S.down h).app s) :=
      ((e.sc.exact_iff_image_eq_kernel).mp e.exact).symm
    _ = _ := by
      apply Subobject.push_injective (S.val i s).arrow
      rw [Subobject.push_pull, Subobject.image_arrow,inf_eq_right.mpr (S.anti h s),
        ← Subobject.image_comp]
      simp [Subobject.image_arrow]

end Scale

namespace Lab
open Radial Mesh
open scoped Classical

variable [SubobjectComplete C] [LengthInf C]
variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]
variable {I : Type} [Fintype I] {τ : Prop} {L : C}
variable {s t : Faces J} {w : I → ℝ} {i j : ℝ}
variable (b : Lab J I τ L)

abbrev raised (i s) := b.room .full s ⊓ b.M.highPart i

lemma raised_le (i s) : b.raised i s ≤ b.room .full s := inf_le_left

lemma pane_room (i j s) : b.room (.band i j) s ≤ b.room .full s :=
  b.M.pane_room

lemma le_raised (i j s) : b.room (.band i j) s ≤ b.raised i s :=
  le_inf (b.pane_room ..) b.M.pane_hi

lemma cover (i j s) : b.raised i s ≤ b.room (.band i j) s ⊔ b.raised j s := by
  rw [raised, raised, inf_comm _ (b.M.highPart j), ← sup_inf_assoc_of_le _ (b.pane_room ..)]
  exact le_inf b.M.pane_cover inf_le_left

lemma rel_band (i j s) :
    b.rel (.band i j) w s = b.room (.band i j) s ⊓ (b.raised j s ⊔ b.rel .full w s) := by
  rw [raised,inf_sup_assoc_of_le _ b.rel_le,← inf_assoc,inf_eq_left.mpr (b.pane_room ..),
    sup_comm]
  rfl

lemma center : ∃ i j, i ≤ j ∧ slot τ b.P ∅ ≤ slab total i j := by
  obtain ⟨i,j,h⟩ := (bounded_empty (τ := τ) (P := b.P)).form total
  refine ⟨min i j,j,min_le_right ..,fun x hx => mem_slab.mpr ?_⟩
  exact ⟨(min_le_left ..).trans (h x hx).1, (h x hx).2⟩

lemma centered_init (k : slot τ b.P ∅ ≤ slab total i j) :
    b.init (.band i j) = b.init .full := by
  rw [init,page,pane,inf_eq_right.mpr k]
  rfl

namespace Panel
variable {b} {a : Legs X A}
variable (g : b.Panel .full w a)

/-- Filter by total. -/
def scale : Scale X where
  val i s := imageSubobject (g.read (b.raised_le i s))
  anti h s := by
    rw [← g.back_le, g.back_read, g.back_read]
    exact sup_le_sup (inf_le_inf le_rfl (b.M.highPart_anti h)) le_rfl
  along i {s t} f := by
    rw [Subobject.MapsTo,← Subobject.image_comp,g.to_read _ f
      (inf_le_inf (b.mono .full f) le_rfl) (b.raised_le i t),Subobject.image_comp]
    exact Subobject.push_le_image ..

lemma back_scale (i s) : g.back s (g.scale.val i s) = b.raised i s ⊔ b.rel .full w s :=
  g.back_read _

lemma scale_cover (i j s) :
    g.scale.val i s ≤ g.scale.val j s ⊔ imageSubobject (g.read (b.pane_room i j s)) := by
  have mono : Monotone (g.back s) := fun _ _ => g.back_le.mpr
  rw [← g.back_le,g.back_scale]
  refine le_trans ?_ (sup_le (mono le_sup_left) (mono le_sup_right))
  rw [g.back_scale,g.back_read]
  exact sup_le ((b.cover i j s).trans (sup_le
    (le_sup_left.trans le_sup_right) (le_sup_left.trans le_sup_left)))
    (le_sup_right.trans le_sup_left)

private def see (i j s) : (b.room (.band i j) s : C) ⟶ (g.scale.val i s : C) :=
  (g.scale.val i s).factorThru (g.read (b.pane_room i j s)) (by
    rw [← Subobject.image_le_iff,← g.back_le,g.back_scale,g.back_read]
    exact sup_le_sup (b.le_raised ..) le_rfl)

private lemma see_arrow (i j s) :
    g.see i j s ≫ (g.scale.val i s).arrow = g.read (b.pane_room i j s) :=
  Subobject.factorThru_arrow ..

private lemma see_along (i j) (f : s ⟶ t) :
    g.see i j s ≫ (g.scale.layer i).map f =
      Subobject.ofLE _ _ (b.mono (.band i j) f) ≫ g.see i j t := by
  rw [← cancel_mono (g.scale.val i t).arrow]
  dsimp only [Scale.layer]
  rw [Category.assoc, Category.assoc, Subobject.MapsTo.restrict_arrow,← Category.assoc,
    g.see_arrow,g.see_arrow,g.to_read _ f (b.mono _ f) (b.pane_room i j t)]

private lemma see_epi (h : i ≤ j) (s) : Epi (g.see i j s ≫ (g.scale.drop h).app s) := by
  rw [← Subobject.image_eq_top_iff,Subobject.image_comp,
    eq_top_iff, ← Subobject.pull_le_pull_iff ((g.scale.drop h).app s),
    Subobject.pull_top,Subobject.pull_push,g.scale.kernel_drop,
    ← Subobject.push_le_push_iff (g.scale.val i s).arrow,Subobject.push_arrow_top,
    Subobject.push_sup,Subobject.push_pull,Subobject.image_arrow,
    inf_eq_right.mpr (g.scale.anti h s),← Subobject.image_comp,g.see_arrow]
  exact g.scale_cover ..

private lemma see_kernel (h : i ≤ j) (s) :
    (kernelSubobject (g.see i j s ≫ (g.scale.drop h).app s)).push (b.room (.band i j) s).arrow =
      b.rel (.band i j) w s := by
  rw [Subobject.kernel_comp, g.scale.kernel_drop, ← Subobject.pull_comp, g.see_arrow,
    read,Subobject.pull_comp, ← Subobject.ofLE_arrow (b.pane_room i j s),Subobject.push_comp,
    Subobject.push_pull,Subobject.push_inf,← Subobject.image_comp,Subobject.ofLE_arrow,
    Subobject.image_arrow,b.rel_band,← g.back_scale]
  rfl

variable {B : C}

private def legs (u : B ≅ (b.init (.band i j) : C)) : Legs (g.scale.layer i) B where
  app s := u.hom ≫ Subobject.ofLE _ _ (b.include_room _ s) ≫ g.see i j s
  along f := by rw [Category.assoc,Category.assoc,g.see_along,Subobject.ofLE_comp_ofLE_assoc]

private def tiling (h : i ≤ j) (u : B ≅ (b.init (.band i j) : C)) :
    b.Panel (.band i j) w ((g.legs u).on (g.scale.drop h)) where
  q s := g.see i j s ≫ (g.scale.drop h).app s
  wide := g.wide
  epi s := g.see_epi h s
  kernel s := g.see_kernel h s
  along f := by rw [Category.assoc,← NatTrans.naturality,← Category.assoc,g.see_along,Category.assoc]
  unit := u
  leg s := by simp [Legs.on,legs]

private lemma clear (size : 4 ≤ J.card) (h : i ≤ j)
    (off : Disjoint (slab total i j) (slot τ b.P ∅)) :
    Clear (g.scale.down h) :=
  let g' := g.tiling h (Iso.refl _)
  ⟨g'.rooted,fun _ => g'.exterior size off⟩

include g

theorem seed (size : 4 ≤ J.card) :
    ∃ s : Seed τ fee g.scale.loft A,
      ∀ t, s.a.app t ≫ (g.scale.val s.l t).arrow = a.app t := by
  obtain ⟨i,j,h,e⟩ := b.center
  have c := b.centered_init e
  let u := g.unit ≪≫ Subobject.isoOfEq _ _ c.symm
  let t := g.tiling h u
  refine ⟨⟨i,j,h,g.legs u,⟨t.rooted,t.band size⟩,g.scale.mono_down h,
    fun k => g.clear size k ?_,fun k => g.clear size k ?_⟩,?_⟩
  · exact disjoint_zone.mpr fun _ a b =>
      (mem_slab.mp (e b)).2.not_ge (mem_slab.mp a).1
  · exact disjoint_zone.mpr fun _ a b =>
      (mem_slab.mp a).2.not_ge (mem_slab.mp (e b)).1
  · intro s
    change ((g.unit.hom ≫ Subobject.ofLE _ _ c.ge) ≫ _ ≫ g.see i j s) ≫ _ = _
    rw [g.leg, Category.assoc, Category.assoc, Category.assoc,g.see_arrow,read,
      Subobject.ofLE_comp_ofLE_assoc,Subobject.ofLE_comp_ofLE_assoc]

end Panel
end Lab
end BSD.P3.Absolute.Mobile

end OAI.NumberTheory.BirchSwinnertonDyer

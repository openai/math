module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Root
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Slide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation

/-!
# Stage slots and rooted concentration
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


open Radial Mesh
open scoped Classical
variable [SubobjectComplete C] [LengthInf C]
variable {I : Type} [Fintype I] {τ : Prop} {L : C}

variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

structure Lab (J : Finset ℝ) (I : Type) [Fintype I] (τ : Prop) (L : C) where
  M : Mesh I L
  h : M.steps.Injects
  P : I → Band
  e : ℝ → I
  inj : Set.InjOn e J
  card : 7 ≤ Fintype.card I

namespace Lab
variable (b : Lab J I τ L) {s t : Faces J} {i j : ℝ}
variable {w : I → ℝ} {X : Diagram J C} {A : C} {a : Legs X A}

abbrev axes (s : Faces J) := s.val.image b.e

/-- Whole slot or a finite band of totals. -/
inductive Range
| full
| band (lo hi : ℝ)

variable {z : Range}

abbrev page : Range → Finset I → Subobject L
  | .full => b.M.room τ b.P
  | .band c d => b.M.pane τ b.P c d

lemma page_mono : Monotone (b.page z) := by
  cases z
  · exact fun _ _ h => b.M.room_mono h
  · exact fun _ _ h => b.M.pane_mono h

abbrev room (z) (s : Faces J) := b.page z (b.axes s)

lemma mono (z) (f : s ⟶ t) : b.room z s ≤ b.room z t :=
  b.page_mono (Finset.image_subset_image (leOfHom f))

abbrev rel (z : Range) (w : I → ℝ) (s : Faces J) : Subobject L :=
  match z with
  | .full => b.M.rel w (b.axes s) (b.room z s)
  | .band _ d => b.room z s ⊓ b.M.deep τ b.P w d (b.axes s)

abbrev init (z) := b.page z ∅

lemma include_room (z) (s : Faces J) : b.init z ≤ b.room z s :=
  b.page_mono (Finset.empty_subset _)

structure Panel (z : Range) (w : I → ℝ) (a : Legs X A) where
  wide : Wide b.P w
  q (s : Faces J) : (b.room z s : C) ⟶ X.obj s
  epi (s : Faces J) : Epi (q s)
  kernel (s : Faces J) : (kernelSubobject (q s)).push (b.room z s).arrow = b.rel z w s
  along {s t : Faces J} (f : s ⟶ t) : q s ≫ X.map f = Subobject.ofLE _ _ (b.mono z f) ≫ q t
  unit : A ≅ (b.init z : C)
  leg (s : Faces J) : a.app s = unit.hom ≫ Subobject.ofLE _ _ (b.include_room z s) ≫ q s

def narrow (e : K ⊆ J) : Lab K I τ L :=
  { b with inj := b.inj.mono e }

variable {b} in
def Panel.narrow (g : b.Panel z w a) (e : K ⊆ J) :
    (b.narrow e).Panel z w (a.onBlock e) where
  wide := g.wide
  q s := g.q (face e s)
  epi s := g.epi (face e s)
  kernel s := g.kernel (face e s)
  along f := g.along ((sub e).map f)
  unit := g.unit
  leg s := g.leg (face e s)

open HomologicalComplex

/-! ## Painting on the rooted subcomplex -/

variable {Z Z' : Zone I} {n : ℤ}

abbrev ink (Z : Zone I) (s) := b.M.paint (Z ⊓ slot τ b.P (b.axes s))

lemma hue (Z : Zone I) (h : s ≤ t) : b.ink Z s ≤ b.ink Z t :=
  b.M.paint_mono (inf_le_inf le_rfl (slot_mono (Finset.image_subset_image h)))

abbrev scene (R) (Z : Zone I) : Core J R ⥤ C where
  obj s := b.ink Z s.val
  map f := Subobject.ofLE _ _ (b.hue Z (leOfHom f))
  map_id _ := Subobject.ofLE_refl _
  map_comp _ _ := (Subobject.ofLE_comp_ofLE ..).symm

abbrev showpiece (R Z) := (zone J R).cochain (b.scene R Z)

private def narrowInk (Z U : Zone I) (s : Faces J) :
    (b.ink Z s : C) ⟶ b.ink (Z ⊓ U) s :=
  (b.ink (Z ⊓ U) s).factorThru ((b.ink Z s).arrow ≫ b.M.cuts.P U) (by
    rw [← Subobject.image_le_iff, Subobject.image_comp,imageSubobject_mono,Subobject.mk_arrow,
      b.M.push_paint_cut, inf_right_comm])

private def project (R Z U) : b.scene R Z ⟶ b.scene R (Z ⊓ U) where
  app s := b.narrowInk Z U s.val
  naturality s t _ := by
    dsimp only [scene,narrowInk]
    rw [← cancel_mono (b.ink (Z ⊓ U) t.val).arrow, Category.assoc,Category.assoc,
      Subobject.ofLE_arrow,Subobject.factorThru_arrow,Subobject.factorThru_arrow,
      Subobject.ofLE_arrow_assoc]

private def embed (R Z U) : b.scene R (Z ⊓ U) ⟶ b.scene R Z where
  app _ := Subobject.ofLE _ _ (b.M.paint_mono (inf_le_inf inf_le_left le_rfl))
  naturality _ _ _ := by dsimp only [scene]; rw [Subobject.ofLE_comp_ofLE,Subobject.ofLE_comp_ofLE]

private lemma both (R Z U) :
    (b.project R Z U ≫ b.embed R Z U) + (b.project R Z Uᶜ ≫ b.embed R Z Uᶜ) = 𝟙 _ := by
  apply NatTrans.ext
  funext s
  change ((b.project R Z U).app s ≫ (b.embed R Z U).app s) +
      ((b.project R Z Uᶜ).app s ≫ (b.embed R Z Uᶜ).app s) = 𝟙 _
  dsimp only [project,narrowInk,embed,scene]
  rw [← cancel_mono (b.ink Z s.val).arrow, Preadditive.add_comp,
    Category.assoc,Category.assoc,Subobject.ofLE_arrow,Subobject.ofLE_arrow,
    Subobject.factorThru_arrow,Subobject.factorThru_arrow,← Preadditive.comp_add,
    Cuts.compl,add_sub_cancel,Category.comp_id,Category.id_comp]

private lemma fork_scene (U)
    (h : (b.showpiece R (Z ⊓ U)).ExactAt n)
    (k : (b.showpiece R (Z ⊓ Uᶜ)).ExactAt n) :
    (b.showpiece R Z).ExactAt n := by
  let H := (zone J R).cochainFunctor (C := C) ⋙ homologyFunctor _ _ n
  rw [exactAt_iff_isZero_homology]
  change IsZero (H.obj (b.scene R Z))
  have h' : IsZero (H.obj (b.scene R (Z ⊓ U))) := h.isZero_homology
  have k' : IsZero (H.obj (b.scene R (Z ⊓ Uᶜ))) := k.isZero_homology
  rw [IsZero.iff_id_eq_zero,← H.map_id,← b.both R Z U,H.map_add,H.map_comp,H.map_comp,
    h'.eq_of_tgt (H.map _) 0,k'.eq_of_tgt (H.map _) 0,zero_comp,zero_comp,zero_add]

lemma outside (hi : i ∈ J) (s : Faces J) (g : i ∉ s.val) :
    b.e i ∉ b.axes s := by
  intro k
  obtain ⟨j,h,e⟩ := Finset.mem_image.mp k
  exact g (b.inj (s.property.1 h) hi e ▸ h)

private lemma blank (s : Faces J) (h : Disjoint Z (slot τ b.P (b.axes s))) :
    IsZero (b.ink Z s : C) := by
  rw [ink,h.eq_bot,b.M.paint_bot,IsZero.iff_id_eq_zero, ← cancel_mono (⊥ : Subobject L).arrow]
  simp

private lemma free_scene (ne : R.Nonempty)
    (hi : i ∈ J) (d : i ∉ R) (l : Z ≤ stripe b.P (b.e i)) :
    (b.showpiece R Z).ExactAt n := by
  have blank (s : Core J R) (e : s.val.val = {i}) : IsZero (b.ink Z s.val : C) := by
    obtain ⟨r,k⟩ := ne
    exact False.elim (d ((Finset.mem_singleton.mp (e ▸ Core.root s k)) ▸ k))
  refine Core.free hi (fun s => ?_) blank d n
  suffices b.ink Z (Core.rise hi s).val ≤ b.ink Z s.val by
    exact ⟨Subobject.ofLE _ _ this,
      (Subobject.ofLE_comp_ofLE ..).trans (Subobject.ofLE_refl _),
      (Subobject.ofLE_comp_ofLE ..).trans (Subobject.ofLE_refl _)⟩
  apply b.M.paint_mono
  have eq : b.axes (Core.rise hi s).val = insert (b.e i) (b.axes s.val) :=
    Finset.image_insert ..
  rw [eq]
  by_cases k : b.e i ∈ b.axes s.val
  · rw [Finset.insert_eq_of_mem k]
  · exact le_inf inf_le_left ((le_inf inf_le_right (inf_le_left.trans l)).trans
      (slot_remove k).le)

private lemma scene_cover (ne : R.Nonempty)
    (h : ∀ s : Core J R, (s.val.val.card:ℤ) + -1 = n →
      ∀ x ∈ Z, x ∈ slot τ b.P (b.axes s.val) →
        ∃ i ∈ K, i ∈ J ∧ i ∉ R ∧ x ∈ stripe b.P (b.e i)) :
    (b.showpiece R Z).ExactAt n := by
  induction K using Finset.induction generalizing Z with
  | empty =>
    suffices z : IsZero ((b.showpiece R Z).X n) by
      rw [exactAt_iff_isZero_homology]
      exact (z.of_mono ((b.showpiece R Z).iCycles n)).of_epi ((b.showpiece R Z).homologyπ n)
    rw [IsZero.iff_id_eq_zero]
    apply Cell.π_ext
    intro s hs
    refine (b.blank s.val ?_).eq_of_tgt _ _
    exact disjoint_zone.mpr fun x a u => by simpa using h s hs x a u
  | @insert i K _ ih =>
    by_cases dhi : i ∈ J ∧ i ∉ R
    · refine b.fork_scene (stripe b.P (b.e i)) (b.free_scene
          ne dhi.1 dhi.2 inf_le_right)
        (ih (fun s k x z l => ?_))
      obtain ⟨j,m,a,d,r⟩ := h s k x z.1 l
      rcases Finset.mem_insert.mp m with rfl|m
      · exact (z.2 r).elim
      · exact ⟨j,m,a,d,r⟩
    · refine ih (fun s k x z l => ?_)
      obtain ⟨j,m,a,d,r⟩ := h s k x z l
      rcases Finset.mem_insert.mp m with rfl|m
      · exact (dhi ⟨a,d⟩).elim
      · exact ⟨j,m,a,d,r⟩

/-- Concentration for a painting. -/
theorem subtop (ne : R.Nonempty)
    (k : n < J.card-1) : (b.showpiece R Z).ExactAt n := by
  refine b.scene_cover (K := J) ne ?_
  intro s card x _ xt
  obtain ⟨i,hi,ns⟩ : ∃ i ∈ J, i ∉ s.val.val := by
    by_contra! u
    have := Finset.card_le_card (show J ⊆ s.val.val from fun i => u i)
    omega
  exact ⟨i,hi,hi,fun h => ns (Core.root s h),mem_stripe.mpr
    ((mem_slot.mp xt).2 _ (b.outside hi s.val ns))⟩

/-! ## Reading on a face -/

namespace Panel
variable {b}

section
variable (g : b.Panel z w a)
variable {U V : Subobject L}

def read (u : U ≤ b.room z s) : (U : C) ⟶ X.obj s :=
  Subobject.ofLE _ _ u ≫ g.q s

lemma to_read (u : U ≤ b.room z s) (f : s ⟶ t) (v : U ≤ V) (l : V ≤ b.room z t) :
    g.read u ≫ X.map f = Subobject.ofLE _ _ v ≫ g.read l := by
  rw [read,read,Category.assoc,g.along,← Category.assoc,← Category.assoc,
    Subobject.ofLE_comp_ofLE,Subobject.ofLE_comp_ofLE]

def back (s) (Z : Subobject (X.obj s)) : Subobject L :=
  (Z.pull (g.q s)).push (b.room z s).arrow

lemma back_le {D E : Subobject (X.obj s)} : g.back s D ≤ g.back s E ↔ D ≤ E :=
  letI := g.epi s
  (Subobject.push_le_push_iff _).trans (Subobject.pull_le_pull_iff _)

lemma back_bot : g.back s ⊥ = b.rel z w s := by rw [back,Subobject.pull_bot,g.kernel]

lemma back_top : g.back s ⊤ = b.room z s := by rw [back,Subobject.pull_top,Subobject.push_arrow_top]

lemma back_read (u : U ≤ b.room z s) :
    g.back s (imageSubobject (g.read u)) = U ⊔ b.rel z w s := by
  rw [back,read,Subobject.image_comp,Subobject.pull_push,Subobject.push_sup,
    g.kernel,← Subobject.image_comp,Subobject.ofLE_arrow,imageSubobject_mono,Subobject.mk_arrow]
  exact sup_comm ..

lemma mono_read (u : U ≤ b.room z s) (d : Disjoint U (b.rel z w s)) :
    Mono (g.read u) := by
  rw [← Subobject.kernel_eq_bot_iff,read,Subobject.kernel_comp]
  apply Subobject.push_injective U.arrow
  rw [Subobject.push_bot, ← Subobject.ofLE_arrow u, Subobject.push_comp,
    Subobject.push_pull,Subobject.push_inf,g.kernel,
    ← Subobject.image_comp,Subobject.ofLE_arrow,imageSubobject_mono,Subobject.mk_arrow]
  exact d.eq_bot

lemma iso_read (d : Parts (b.room z s) U (b.rel z w s)) :
    IsIso (g.read d.left) := by
  have := g.mono_read d.left d.disjoint
  have : Epi (g.read d.left) := by
    rw [← Subobject.image_eq_top_iff,eq_top_iff,← g.back_le,
      g.back_top,g.back_read,d.sup_eq]
  exact isIso_of_mono_of_epi _

end

/-! ## Window calculation -/

variable {r c d : ℝ}
variable (g : b.Panel (.band c d) w a)

private abbrev strip (r : ℝ) :=
  canvas τ g.wide (b.e r) (anchor g.wide (b.e r) c) ⊓ slab total c d

private lemma spans (h : r ∈ s.val) :
    Parts (b.room (.band c d) s) (b.ink (g.strip r) s) (b.rel (.band c d) w s) :=
  b.M.portraits_parts b.h b.card g.wide (Finset.mem_image_of_mem _ h)

private lemma filled (root : r ∈ R)
    (stage : (b.showpiece R (g.strip r)).ExactAt n) :
    (focus X R).ExactAt n := by
  let part (s : Core J R) := g.spans (Core.root s root)
  let f : b.scene R (g.strip r) ⟶ toFaces J R ⋙ X := {
    app := fun s => g.read (part s).left
    naturality := fun _ _ v => (g.to_read _ ((toFaces J R).map v) _ _).symm }
  have : IsIso f := (NatTrans.isIso_iff_isIso_app _).mpr fun s => g.iso_read (part s)
  rw [exactAt_iff_isZero_homology]
  exact stage.isZero_homology.of_iso
    (((zone J R).cochainFunctor ⋙ homologyFunctor _ _ n).mapIso (asIso f)).symm

include g

lemma finite (s : Faces J) : elen (X.obj s) < ⊤ := by
  obtain ⟨r,h⟩ := s.property.2
  have := g.iso_read (g.spans h)
  rw [← elen_iso (asIso (g.read (g.spans h).left))]
  have k := (Retained.box _).mono (show canvas τ g.wide (b.e r) (anchor g.wide (b.e r) c)
      ≤ (Shape.rays _).zone from inf_le_left)
  exact b.M.paint_finite (k.bdd.mono inf_le_left)

/-- Forgetting calculation throughout the ordinary rooted range. -/
theorem rooted : Rooted X := by
  intro R ne sub n k
  obtain ⟨r,hr⟩ := ne
  exact g.filled hr (b.subtop ⟨r,hr⟩ (by unfold reach at k; omega))

theorem critical (ne : R.Nonempty) (sub : R ⊆ J)
    (hi : i ∈ J) (hj : j ∈ J) (ei : i ∉ R) (ej : j ∉ R) (d : i ≠ j)
    (ci : w (b.e i) = (b.P (b.e i)).width) (cj : w (b.e j) = (b.P (b.e j)).width)
    (n) : (focus X R).ExactAt n := by
  obtain ⟨r,hr⟩ := ne
  refine g.filled hr (b.scene_cover (K := J) ⟨r,hr⟩ ?_)
  intro _ _ _ xc _
  have di : b.e i ≠ b.e r := fun e => ei ((b.inj hi (sub hr) e).symm ▸ hr)
  have dj : b.e j ≠ b.e r := fun e => ej ((b.inj hj (sub hr) e).symm ▸ hr)
  rcases canvas_critical g.wide di dj (fun e => d (b.inj hi hj e)) ci cj xc.1 with k|k
  · exact ⟨i,hi,hi,ei,k⟩
  · exact ⟨j,hj,hj,ej,k⟩

end Panel
end Lab
end Mobile
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer

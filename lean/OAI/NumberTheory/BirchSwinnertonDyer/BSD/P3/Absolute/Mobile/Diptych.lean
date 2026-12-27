module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Gallery
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# Calculation on the critical pair, and comparison to it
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


section
variable {X : Diagram J C} {i j : ℝ}
omit [SubobjectComplete C] [LengthInf C] [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

lemma iso_segment (hi : i ∈ J) (hj : j ∈ J) (e : i < j) (c : J.card = 2) :
    IsIso ((F J).π X 1 (segment hi hj)) := by
  let s := segment hi hj
  have hs := deg_segment hi hj e.ne
  refine ⟨(F J).ι X 1 s, ?_, (F J).ι_π X hs⟩
  apply Cell.π_ext
  intro t k
  have u (p : Faces J) (hp : (F J).deg p = 1) : p.val = J := by
    rw [deg] at hp
    exact Finset.eq_of_subset_of_card_le p.property.1 (by omega)
  have : t = segment hi hj := Subtype.ext ((u _ k).trans (u _ hs).symm)
  subst t
  rw [Category.assoc,(F J).ι_π X hs,Category.comp_id,Category.id_comp]

lemma image_segment (hi : i ∈ J) (hj : j ∈ J) (e : i < j) :
    imageSubobject ((chain X).d 0 1 ≫ (F J).π X 1 (segment hi hj)) =
      imageSubobject (X.map (homOfLE (left hi hj))) ⊔
      imageSubobject (X.map (homOfLE (right hi hj))) := by
  rw [d_segment hi hj e]
  apply le_antisymm
  · rw [← Subobject.push_top, sub_eq_add_neg]
    refine (Subobject.push_add_le ..).trans ?_
    rw [Subobject.push_neg,Subobject.push_comp,Subobject.push_comp]
    exact sup_le_sup (Subobject.push_le_image ..) (Subobject.push_le_image ..)
  · have aux {A B D : C} (x : A ⟶ D) (y : B ⟶ D) (z : A ⟶ B) (k : z ≫ y = x) :
        imageSubobject x ≤ imageSubobject y := by
      rw [← k,Subobject.image_comp]; exact Subobject.push_le_image ..
    refine sup_le (aux _ _ ((F J).ι X 0 (point hi)) ?_)
      (aux _ _ (- (F J).ι X 0 (point hj)) ?_)
    · rw [Preadditive.comp_sub,(F J).ι_π_assoc X (deg_point hi),
        (F J).ι_π_ne_assoc X 0 (point_ne hi hj e.ne),zero_comp,sub_zero]
    · rw [Preadditive.neg_comp,Preadditive.comp_sub,(F J).ι_π_assoc X (deg_point hj),
        (F J).ι_π_ne_assoc X 0 (point_ne hj hi e.ne'),zero_comp,
        zero_sub,neg_neg]

end

open HomologicalComplex
omit [SubobjectComplete C] [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
lemma cost_segment {X : Diagram J C} {i j} (hi : i ∈ J) (hj : j ∈ J) (e : i < j) (c : J.card = 2) :
    elen ((chain X).homology 1) =
    edefect (⊤ : Subobject (X.obj (segment hi hj)))
      (imageSubobject (X.map (homOfLE (left hi hj))) ⊔
        imageSubobject (X.map (homOfLE (right hi hj)))) := by
  have z : IsZero ((chain X).X 2) := high (by unfold reach; omega)
  have := iso_segment (X := X) hi hj e c
  let π := (F J).π X 1 (segment hi hj)
  have t : Subobject.push π ⊤ = ⊤ := by rw [Subobject.push_top,Subobject.image_eq_top_iff]; exact inferInstance
  rw [← t, ← image_segment hi hj e,Subobject.image_comp,edefect_push_of_mono]
  have := (chain X).isIso_homologyι 1 2 (by simp) (z.eq_of_tgt _ _)
  let S := ShortComplex.mk _ _ ((chain X).d_pOpcycles 0 1)
  have eq : imageSubobject ((chain X).d 0 1) = kernelSubobject ((chain X).pOpcycles 1) :=
    S.exact_iff_image_eq_kernel.mp (S.exact_of_g_is_cokernel
      ((chain X).opcyclesIsCokernel 0 1 (by simp)))
  rw [eq,← esize_push_eq_edefect,Subobject.push_top,esize_imageSubobject,erk_of_epi]
  exact elen_iso (asIso ((chain X).homologyι 1))

def fee : Fee C where
  test U V := elen U < ⊤ ∧ elen U = elen V
  iso i j := by rw [elen_iso i,elen_iso j]; exact id

omit [SubobjectComplete C] [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
lemma upgrade : (fee (C := C)).Upgrade :=
  fun _ _ h f _ => isIso_of_mono_of_elen_le f h.2.ge h.1.ne

namespace Lab
variable (b : Lab J I τ L) {s t : Faces J} {i j : ℝ}
variable {w : I → ℝ} {X : Diagram J C} {A : C} {a : Legs X A}
variable {l₀ l₁ : ℝ}

lemma axes_point (hi : i ∈ J) : b.axes (point hi) = {b.e i} := Finset.image_singleton ..

lemma axes_segment (hi : i ∈ J) (hj : j ∈ J) :
    b.axes (segment hi hj) = {b.e i,b.e j} := by simp [axes,segment]

lemma rel_point (hi : i ∈ J) : b.rel (.band l₀ l₁) w (point hi) = ⊥ := by
  simp only [rel,room,page,axes_point,Mesh.deep_single]
  exact b.M.pane_disjoint.eq_bot

lemma init_fin : elen (b.init (.band l₀ l₁) : C) < ⊤ := b.M.pane_fin

namespace Panel
variable {b}

lemma point_iso (g : b.Panel (.band l₀ l₁) w a) (hi : i ∈ J) : IsIso (g.q (point hi)) := by
  have := g.epi (point hi)
  have : Mono (g.q (point hi)) := by
    rw [← Subobject.kernel_eq_bot_iff]
    apply Subobject.push_injective (b.room (.band l₀ l₁) (point hi)).arrow
    rw [g.kernel,Subobject.push_bot,rel_point]
  exact isIso_of_mono_of_epi _

lemma aug_mono (g : b.Panel (.band l₀ l₁) w a) {i} (hi : i ∈ J) : Mono (aug a) := by
  let f := (chain X).iCycles 0 ≫ (F J).π X 0 (point hi)
  have := g.point_iso hi
  have : Mono (aug a ≫ f) := by
    unfold f
    rw [aug_i_assoc,start_point,g.leg]
    infer_instance
  exact mono_of_mono _ f

lemma back_face (g : b.Panel (.band l₀ l₁) w a) (f : s ⟶ t) :
    g.back t (imageSubobject (X.map f)) = b.room (.band l₀ l₁) s ⊔ b.rel (.band l₀ l₁) w t := by
  rw [← g.back_read (b.mono (.band l₀ l₁) f), read, ← g.along, Subobject.image_comp,
    Subobject.image_eq_top_iff.mpr (g.epi s),Subobject.push_top]

variable (g : b.Panel (.band l₀ l₁) (widths b.P) a)
variable (hi : i ∈ J) (hj : j ∈ J) (lt : i < j)

private lemma via_read {T : C}
    {U : Subobject L} (f : s ⟶ t)
    (l : b.room (.band l₀ l₁) s ≤ U) (u : U ≤ b.room (.band l₀ l₁) t)
    (x : T ⟶ (b.room (.band l₀ l₁) s : C)) :
    (x ≫ Subobject.ofLE _ _ l) ≫ g.read u = (x ≫ g.q s) ≫ X.map f := by
  rw [Category.assoc,Category.assoc,g.along,read,← Subobject.ofLE_comp_ofLE _ _ _ l u,
    Category.assoc]

private lemma factor {T : C} {y : T ⟶ (b.init (.band l₀ l₁) : C)}
    {x : T ⟶ (b.room (.band l₀ l₁) s : C)}
    (eq : y ≫ (b.init (.band l₀ l₁)).arrow = x ≫ (b.room (.band l₀ l₁) s).arrow) :
    (y ≫ g.unit.inv) ≫ a.app s = x ≫ g.q s := by
  rw [g.leg, Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc]
  congr 1
  rw [← cancel_mono (b.room (.band l₀ l₁) s).arrow, Category.assoc, Subobject.ofLE_arrow, eq]

include hi hj lt
include g

lemma glue {T : C}
    (u : T ⟶ X.obj (point hi))
    (v : T ⟶ X.obj (point hj))
    (agree : u ≫ X.map (homOfLE (left hi hj)) = v ≫ X.map (homOfLE (right hi hj))) :
    ∃ z : T ⟶ A, z ≫ a.app (point hi) = u ∧ z ≫ a.app (point hj) = v := by
  have := g.point_iso hi
  have := g.point_iso hj
  let U := b.room (.band l₀ l₁) (point hi)
  let V := b.room (.band l₀ l₁) (point hj)
  let x := u ≫ inv (g.q (point hi))
  let y := v ≫ inv (g.q (point hj))
  have xu : x ≫ g.q (point hi) = u := by simp [x]
  have yv : y ≫ g.q (point hj) = v := by simp [y]
  have n : b.e i ≠ b.e j := fun e => lt.ne (b.inj hi hj e)
  have eq : x ≫ U.arrow = y ≫ V.arrow := by
    let e : Edge I := ⟨b.e i,b.e j,n⟩
    let f := homOfLE (left hi hj)
    let h := homOfLE (right hi hj)
    have l := sup_le (b.mono (.band l₀ l₁) f) (b.mono (.band l₀ l₁) h)
    have : Mono (g.read l) := by
      refine g.mono_read _ ?_
      simp only [Lab.rel,Lab.room,axes_point,axes_segment]
      exact (b.M.pair_injects b.h b.card (e := e)).mono_right inf_le_right
    have k : x ≫ Subobject.ofLE U (U ⊔ V) le_sup_left =
        y ≫ Subobject.ofLE V (U ⊔ V) le_sup_right := by
      rw [← cancel_mono (g.read l),g.via_read f, g.via_read h,xu,yv]
      exact agree
    simpa only [Category.assoc,Subobject.ofLE_arrow] using
      congrArg (· ≫ (U ⊔ V).arrow) k
  have common : b.init (.band l₀ l₁) = U ⊓ V := by
    dsimp only [U,V,Lab.room,page]
    rw [Mesh.pane_inf, axes_point, axes_point]
    rw [Finset.singleton_inter_of_notMem (by simpa using n)]
  have factor : (b.init (.band l₀ l₁)).Factors (x ≫ U.arrow) := by
    rw [common, ← Subobject.image_le_iff]
    refine le_inf ?_ ?_
    · rw [Subobject.image_comp]; exact (Subobject.push_le_image ..).trans
        ((imageSubobject_mono _).trans (Subobject.mk_arrow _)).le
    · rw [eq,Subobject.image_comp]; exact (Subobject.push_le_image ..).trans
        ((imageSubobject_mono _).trans (Subobject.mk_arrow _)).le
  exact ⟨_ ≫ g.unit.inv, (g.factor ((b.init (.band l₀ l₁)).factorThru_arrow _ factor)).trans xu,
    (g.factor (((b.init (.band l₀ l₁)).factorThru_arrow _ factor).trans eq)).trans yv⟩

lemma aug_pair (card : J.card = 2) : IsIso (aug a) := by
  let y := (chain X).iCycles 0
  obtain ⟨z,h,k⟩ := g.glue hi hj lt
    (y ≫ (F J).π X 0 (point hi)) (y ≫ (F J).π X 0 (point hj)) (by
      rw [← sub_eq_zero,Category.assoc,Category.assoc,← Preadditive.comp_sub,
        ← d_segment hi hj lt,← Category.assoc,iCycles_d,zero_comp])
  have eq : J = {i,j} := (Finset.eq_of_subset_of_card_le (segment hi hj).property.1
    (by simp [segment,lt.ne,card])).symm
  have left : z ≫ aug a = 𝟙 _ := by
    rw [← cancel_mono y,Category.assoc,aug_i,Category.id_comp]
    apply point_ext
    intro p hp
    rw [Category.assoc,start_point]
    have : p = i ∨ p = j := by simpa [eq] using hp
    rcases this with rfl|rfl
    · exact h
    · exact k
  have := g.aug_mono hi
  exact ⟨z,by rw [← cancel_mono (aug a),Category.assoc,left,Category.comp_id,Category.id_comp],
    left⟩

lemma cost_pair (card : J.card = 2) :
    elen ((chain X).homology 1) = if τ then elen A else 0 := by
  have sup (U V : Subobject (X.obj (segment hi hj))) :
      edefect ⊤ (U ⊔ V) =
        edefect (b.room (.band l₀ l₁) (segment hi hj))
          (g.back _ U ⊔ g.back _ V) := by
    have := g.epi (segment hi hj)
    rw [← g.back_top]
    simp only [Panel.back, ← Subobject.push_sup, ← Subobject.pull_sup,
      edefect_push_of_mono, edefect_pull_of_epi]
  rw [cost_segment hi hj lt card, sup, g.back_face, g.back_face]
  rw [show ∀ x y z : Subobject L, x ⊔ z ⊔ (y ⊔ z) = x ⊔ y ⊔ z from fun x y z => by
    rw [sup_assoc,sup_left_comm z y z,sup_idem,sup_assoc]]
  let e : Edge I := ⟨b.e i,b.e j,fun h => lt.ne (b.inj hi hj h)⟩
  rw [elen_iso g.unit]
  simp only [Lab.room,Lab.rel,axes_point,axes_segment]
  exact b.M.pair_index (e := e) b.h b.card

lemma base (m : ℤ) (card : J.card = 2) : Expect τ m a fee where
  degree_zero := g.aug_pair hi hj lt card
  vanish n hn _ hne := by
    by_cases d : n = 1
    · subst n
      rw [← elen_eq_zero,g.cost_pair hi hj lt card, _root_.ite_eq_right (hne rfl)]
    · exact hom_high (by unfold reach; omega)
  price ht := ⟨by rw [elen_iso g.unit]; exact b.init_fin,
    by rw [g.cost_pair hi hj lt card, _root_.ite_eq_left ht]⟩

private lemma keep (m : ℤ) (pos : 1 < m) : Expect τ m a fee := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases e : J ⊆ {i,j}
    · exact g.base hi hj lt m (by rw [Finset.Subset.antisymm e (segment hi hj).property.1]; simp [lt.ne])
    obtain ⟨k,hk,d⟩ := Finset.not_subset.mp e
    have l := Finset.erase_subset k J
    rw [Finset.mem_insert,Finset.mem_singleton,not_or] at d
    apply Expect.put_back (i := k) _ pos
    · exact g.critical (Finset.singleton_nonempty k) (by simp [hk]) hi hj
        (by simp [Ne.symm d.1]) (by simp [Ne.symm d.2]) lt.ne rfl rfl
    · exact ih _ (Finset.erase_ssubset hk) (g.narrow l)
        (Finset.mem_erase.mpr ⟨Ne.symm d.1,hi⟩) (Finset.mem_erase.mpr ⟨Ne.symm d.2,hj⟩)

omit hi hj lt in
theorem basic (size : 2 ≤ J.card) (m) (pos : 1 < m) : Expect τ m a fee := by
  obtain ⟨i,j,hi,hj,n⟩ := Finset.one_lt_card_iff.mp size
  rcases lt_or_gt_of_ne n with l|l
  · exact g.keep hi hj l _ pos
  · exact g.keep hj hi l _ pos

end Panel

section Lower
variable {z : Range} {w' : I → ℝ}

lemma rel_mono (f : s ⟶ t) (k : ∀ i ∈ s.val, w' (b.e i) ≤ w (b.e i)) :
    b.rel z w s ≤ b.rel z w' t := by
  have h : b.rel .full w s ≤ b.rel .full w' t :=
    b.M.rel_mono (Finset.image_subset_image (leOfHom f)) (by
      intro i hi
      obtain ⟨i,e,rfl⟩ := Finset.mem_image.mp hi
      exact k i e) (b.mono .full f)
  cases z
  · exact h
  · exact inf_le_inf (b.mono _ f) (sup_le_sup h le_rfl)

lemma rel_le : b.rel z w s ≤ b.room z s := by
  cases z
  · exact b.M.rel_le
  · exact inf_le_left

private lemma build_panel (wide : Wide b.P w) (u : A ≅ (b.init z : C)) :
    ∃ (Y : Diagram J C) (ax : Legs Y A) (g : b.Panel z w ax), g.unit = u := by
  let Y : Diagram J C :=
    { obj := fun s => (b.rel z w s).grade (b.room z s)
      map := fun f => Subobject.gradeOfLE (b.rel_mono f (fun _ _ => le_rfl)) (b.mono z f)
      map_id := fun s => by simp
      map_comp := fun _ _ => by simp }
  let q (s) := (b.rel z w s).gradeπ (b.room z s)
  have along {s t} (f : s ⟶ t) :
      q s ≫ Y.map f = Subobject.ofLE _ _ (b.mono z f) ≫ q t :=
    Subobject.gradeπ_gradeOfLE (b.rel_mono f (fun _ _ => le_rfl)) _
  let ax : Legs Y A :=
    { app := fun s => u.hom ≫ Subobject.ofLE _ _ (b.include_room z s) ≫ q s
      along := fun f => by
        rw [Category.assoc,Category.assoc,along,Subobject.ofLE_comp_ofLE_assoc] }
  refine ⟨Y,ax,⟨wide,q,fun _ => inferInstance,fun s => ?_,along,u,fun _ => rfl⟩,rfl⟩
  unfold q
  rw [Subobject.kernel_gradeπ, Subobject.push_pull,Subobject.image_arrow,
    inf_eq_right.mpr b.rel_le]

omit [SubobjectComplete C] [LengthInf C]
  [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
private lemma factors {U V Z : C} (f : U ⟶ V) [Epi f] (g : U ⟶ Z)
    (k : kernelSubobject f ≤ kernelSubobject g) : ∃ l, f ≫ l = g := by
  refine ⟨Abelian.epiDesc f g ?_, Abelian.comp_epiDesc _ _ _⟩
  rw [← Subobject.image_le_kernel_iff, imageSubobject_mono]
  exact k

namespace Panel
variable {b} {Y : Diagram J C} {a' : Legs Y A}

attribute [local instance] epi

private lemma factor_face (g : b.Panel z w a) (g' : b.Panel z w' a')
    (k : ∀ i ∈ s.val, w' (b.e i) ≤ w (b.e i)) :
    ∃ f, g.q s ≫ f = g'.q s := by
  apply factors
  rw [← Subobject.push_le_push_iff (b.room z s).arrow,g.kernel,g'.kernel]
  exact b.rel_mono (𝟙 s) k

/-- Vary the width on one vertex. -/
private lemma lower (size : 4 ≤ J.card)
    (g : b.Panel (.band l₀ l₁) w a) (g' : b.Panel (.band l₀ l₁) w' a')
    (k : ∀ j ∈ J, w' (b.e j) ≤ w (b.e j))
    (o : ∀ j ∈ J, j ≠ i → w' (b.e j) = w (b.e j))
    (eq : g'.unit = g.unit)
    (h : Expect τ (reach J) a' fee) : Expect τ (reach J) a fee := by
  choose f fac using fun s : Faces J =>
    g.factor_face (s := s) g' (fun j hj => k j (s.property.1 hj))
  let m : X ⟶ Y :=
    { app := f
      naturality := fun s t u => by
        rw [← cancel_epi (g.q s), ← Category.assoc, g.along,
          Category.assoc,fac,← g'.along,← fac,Category.assoc] }
  refine h.mapped (reach_pos size) m ?_ (step g.rooted g'.rooted _ (i := i) ?_)
  · intro s; dsimp only [m]
    rw [g.leg,g'.leg,Category.assoc,Category.assoc,fac,eq]
  · intro s off
    obtain ⟨r,e⟩ := g'.factor_face (s := s) g (fun j hj =>
      (o j (s.property.1 hj) (ne_of_mem_of_not_mem hj off)).ge)
    change IsIso (f s)
    exact ⟨r,by rw [← cancel_epi (g.q s), ← Category.assoc,fac,e,Category.comp_id],
      by rw [← cancel_epi (g'.q s), ← Category.assoc,e,fac,Category.comp_id]⟩

variable (g : b.Panel (.band l₀ l₁) w a)
include g

theorem band (size : 4 ≤ J.card) : Expect τ (reach J) a fee := by
  suffices ∀ K : Finset I, (∀ i ∉ K, w i = widths b.P i) → Expect τ (reach J) a fee from
    this Finset.univ (by simp)
  intro K
  induction K using Finset.induction generalizing w X with
  | empty =>
    intro h
    have e : w = widths b.P := funext fun i => h i (Finset.notMem_empty _)
    subst w
    exact g.basic (by omega) _ (reach_pos size)
  | @insert i K _ ih =>
    intro h
    let w' := Function.update w i (widths b.P i)
    have k : Wide b.P w' := by
      intro j
      unfold w'
      by_cases e : j = i
      · rw [e,Function.update_self]; exact le_rfl
      · rw [Function.update_of_ne e]; exact g.wide j
    obtain ⟨Y,ax,g',eq⟩ := b.build_panel k g.unit
    obtain ⟨v,r⟩ : ∃ v, ∀ j ∈ J, j ≠ v → b.e j ≠ i := by
      by_cases e : ∃ v ∈ J, b.e v = i
      · obtain ⟨v,hv,e⟩ := e
        exact ⟨v,fun j hj ne f => ne (b.inj hj hv (f.trans e.symm))⟩
      exact ⟨0,fun j hj _ f => e ⟨j,hj,f⟩⟩
    refine lower (i := v) size g g' ?_ (fun j hj d => Function.update_of_ne (r j hj d) _ _)
      eq (ih g' ?_)
    · intro j _
      unfold w'
      by_cases e : b.e j = i
      · rw [e,Function.update_self]; exact g.wide i
      · rw [Function.update_of_ne e]
    · intro j hj
      unfold w'
      by_cases e : j = i
      · rw [e,Function.update_self]
      · rw [Function.update_of_ne e]; exact h j (by simp [e,hj])

theorem exterior (size : 4 ≤ J.card)
    (off : Disjoint (slab total l₀ l₁) (slot τ b.P ∅)) {n} (low : n ≤ reach J) :
    IsZero ((chain X).homology n) := by
  have z : elen A = 0 := by
    rw [elen_iso g.unit]
    change esize (b.M.paint _) = _
    rw [off.eq_bot,paint_bot,esize_bot]
  have h := g.band size
  rcases lt_trichotomy n 0 with neg |rfl|pos
  · exact ((Mobile.neg neg).of_mono ((chain X).iCycles n)).of_epi ((chain X).homologyπ n)
  · have := h.degree_zero
    exact ((elen_eq_zero.mp z).of_epi (aug a)).of_epi ((chain X).homologyπ 0)
  by_cases k : n = 1 ∧ τ
  · obtain ⟨rfl,t⟩ := k
    rw [← elen_eq_zero,← (h.price t).2,z]
  exact h.vanish _ pos low (fun e t => k ⟨e,t⟩)

end Panel
end Lower
end Lab
end Mobile
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import Mathlib.CategoryTheory.Limits.Connected

/-!
# Images of limits and colimits as lattice meets and joins

Used particularly in pro (which has small meets) and ind-pro (small joins).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute

variable {C D : Type*} [Category* C] [Category* D]
variable {X Y : C}
variable {ι κ : Type*}

structure Meet (T : Subobject X) (S : ι → Subobject X) : Prop where
  le i : T ≤ S i
  into {U} : (∀ i, U ≤ S i) → U ≤ T

structure Join (T : Subobject X) (S : ι → Subobject X) : Prop where
  le i : S i ≤ T
  out {U} : (∀ i, S i ≤ U) → T ≤ U

variable {T T' : Subobject X} {S : ι → Subobject X} {S' : κ → Subobject X}

lemma Meet.iff (h : Meet T S) : T' ≤ T ↔ ∀ i, T' ≤ S i :=
  ⟨fun k i => k.trans (h.le i),h.into⟩

lemma Join.iff (h : Join T S) : T ≤ T' ↔ ∀ i, S i ≤ T' :=
  ⟨fun k i => (h.le i).trans k,h.out⟩

lemma Meet.rel (h : Meet T S) (k : Meet T' S')
    (l : ∀ j, ∃ i, S i ≤ S' j) : T ≤ T' :=
  k.into fun j => (l j).elim fun i hi => (h.le i).trans hi

lemma Join.rel (h : Join T S) (k : Join T' S')
    (l : ∀ i, ∃ j, S i ≤ S' j) : T ≤ T' :=
  h.out fun i => (l i).elim fun j hj => hj.trans (k.le j)

lemma Meet.unique (h : Meet T S) (k : Meet T' S) : T = T' :=
  le_antisymm (k.into h.le) (h.into k.le)

lemma Join.unique (h : Join T S) (k : Join T' S) : T = T' :=
  le_antisymm (h.out k.le) (k.out h.le)

variable [Abelian C] [Abelian D]

lemma Join.push (h : Join T S) (f : X ⟶ Y) :
    Join (T.push f) (fun i => (S i).push f) where
  le i := Subobject.push_mono _ (h.le i)
  out k := Subobject.push_le_iff_le_pull.mpr (h.out (fun i => Subobject.push_le_iff_le_pull.mp (k i)))

section
variable [Category* ι] {F : ι ⥤ C}

lemma join_image {c : Cocone F} (h : IsColimit c) (u : c.pt ⟶ X) :
    Join (imageSubobject u) (fun i => imageSubobject (c.ι.app i ≫ u)) where
  le _ := imageSubobject_comp_le ..
  out {U} k := by
    rw [← U.kernel_proj, Subobject.image_le_kernel_iff]
    exact h.hom_ext fun i => by
      rw [← Category.assoc,comp_zero,← Subobject.image_le_kernel_iff,U.kernel_proj]
      exact k i

variable [IsConnected ι]

omit [Abelian C] in
lemma exits (c : Cone F) (u : F ⟶ (Functor.const _).obj X) :
    ∃ f : c.pt ⟶ X, ∀ i, c.π.app i ≫ u.app i = f := by
  refine ⟨(isLimitConstCone ι X).lift ((Cone.postcompose u).obj c), fun i => ?_⟩
  exact ((isLimitConstCone ι X).fac ((Cone.postcompose u).obj c) i).symm.trans (Category.comp_id _)

variable [HasLimitsOfShape ι C] [HasExactLimitsOfShape ι C]

private lemma le_iff {A B E : D} {f : A ⟶ B} {g : B ⟶ E}
    (h : ExactPair f g) {S : Subobject B} :
    S ≤ imageSubobject f ↔ S.arrow ≫ g = 0 := by
  have e : imageSubobject f = kernelSubobject g :=
    h.sc.exact_iff_image_eq_kernel.mp h.exact
  rw [e, Subobject.le_kernel_iff]

variable (P : C ⥤ D) [PreservesFiniteLimits P] [PreservesFiniteColimits P] [PreservesLimitsOfShape ι P]

lemma meet_image {c : Cone F} (h : IsLimit c) (u : F ⟶ (Functor.const _).obj X)
    (v : c.pt ⟶ X) (e : ∀ i, c.π.app i ≫ u.app i = v) :
    Meet (imageSubobject (P.map v)) (fun i => imageSubobject (P.map (u.app i))) where
  le i := by erw [← e i,P.map_comp]; exact imageSubobject_comp_le ..
  into {U} k := by
    let q := cokernel.π u
    let g : X ⟶ limit (cokernel u) := limit.lift _ ⟨_,q⟩
    have next i : g ≫ limit.π _ i = q.app i := limit.lift_π ⟨_,q⟩ i
    have stage i := (ExactPair.cokernel u).app i
    have block : ExactPair v g :=
      ExactPair.of_isLimit h (isLimitConstCone ι X) (limit.isLimit _) u q stage
        (fun i => (Category.comp_id _).trans (e i).symm)
        (fun i => (next i).trans (Category.id_comp _).symm)
    rw [le_iff (block.map P)]
    refine (isLimitOfPreserves P (limit.isLimit _)).hom_ext fun i => ?_
    change (U.arrow ≫ P.map g) ≫ P.map (limit.π _ i) = 0 ≫ _
    erw [zero_comp,Category.assoc,← P.map_comp,next]
    exact (le_iff ((stage i).map P)).mp (k i)

end

section
variable [HasCoproductsOfShape ι C]

def mergeSub (S : ι → Subobject X) :=
  imageSubobject (Sigma.desc (fun i => (S i).arrow))

lemma mergeSub_join (S : ι → Subobject X) : Join (mergeSub S) S where
  le i := by
    conv_lhs => rw [← Subobject.image_arrow (S i), ← _root_.CategoryTheory.Limits.Sigma.ι_comp_desc (fun i => (S i).arrow) i]
    exact imageSubobject_comp_le ..
  out {U} k := by
    rw [mergeSub,← U.kernel_proj,Subobject.image_le_kernel_iff]
    exact Sigma.hom_ext _ _ fun i => by
      rw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc,comp_zero,← Subobject.le_kernel_iff, U.kernel_proj]
      exact k i

end

section
variable [Preorder ι] [IsConnected ι] [HasLimitsOfShape ι C] [HasExactLimitsOfShape ι C]
variable (P : C ⥤ D) [PreservesFiniteLimits P] [PreservesFiniteColimits P] [PreservesLimitsOfShape ι P]

lemma stable_meet (h : Monotone S) :
    ∃ U, Meet U (fun i => (S i).fmap P) ∧
      ∀ {Y} (f : X ⟶ Y), Meet (U.push (P.map f)) (fun i => ((S i).fmap P).push (P.map f)) := by
  let F := Subobject.directedSystem h
  let u : F ⟶ (Functor.const _).obj X :=
    { app i := (S i).arrow
      naturality _ _ _ := (Subobject.ofLE_arrow _).trans (Category.comp_id _).symm }
  obtain ⟨v,e⟩ := exits (limit.cone F) u
  refine ⟨_,meet_image P (limit.isLimit _) u v e,fun {Y} f => ?_⟩
  simp only [Subobject.fmap_def,← Subobject.image_comp,← P.map_comp]
  exact meet_image P (limit.isLimit _) (u ≫ (Functor.const _).map f) (v ≫ f)
    (fun i => ((Category.assoc _ _ f).symm.trans (congrArg (· ≫ f) (e i))))

variable {A : Type*} [Category* A] [Abelian A]
variable (G : A ⥤ C) [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable {W Z : A} {R : ι → Subobject W} {M : Subobject (P.obj (G.obj W))}

omit [Abelian A] [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
lemma exists_meet_mapped (h : Monotone R) :
    ∃ U, Meet U (fun i => (R i).fmap (G ⋙ P)) := by
  simp only [Subobject.fmap_comp]
  exact (stable_meet P (fun _ _ e => Subobject.fmap_mono G (h e))).imp fun _ k => k.1

lemma Meet.push_mapped (h : Monotone R)
    (m : Meet M (fun i => (R i).fmap (G ⋙ P))) (f : W ⟶ Z) :
    Meet (M.push ((G ⋙ P).map f)) (fun i => ((R i).push f).fmap (G ⋙ P)) := by
  obtain ⟨U,q,l⟩ := stable_meet P (fun _ _ e => Subobject.fmap_mono G (h e))
  simp only [Subobject.fmap_comp, Subobject.fmap_push] at m ⊢
  rw [m.unique q]
  exact l (G.map f)

end

section
variable [Category* ι] [IsConnected ι]
  [HasColimitsOfShape ι C] [HasExactColimitsOfShape ι C]
variable {F : ι ⥤ C} {c : Cocone F}

lemma join_kernel (hc : IsColimit c) (u : (Functor.const _).obj X ⟶ F) (v : X ⟶ c.pt)
    (e : ∀ i, v = u.app i ≫ c.ι.app i) :
    Join (kernelSubobject v) (fun i => kernelSubobject (u.app i)) := by
  let p := kernel.ι u
  let a : colimit (kernel u) ⟶ X := colimit.desc _ ⟨_,p⟩
  have first i : colimit.ι _ i ≫ a = p.app i := colimit.ι_desc ⟨_,p⟩ i
  have step i := (ExactPair.kernel u).app i
  have full : ExactPair a v :=
    ExactPair.of_isColimit (colimit.isColimit _) (isColimitConstCocone ι X) hc p u step
      (fun i => (first i).trans (Category.comp_id _).symm)
      (fun i => (Category.id_comp _).trans (e i))
  have joined : Join (imageSubobject a) (fun i => imageSubobject (colimit.ι _ i ≫ a)) :=
    join_image (colimit.isColimit _) a
  have au {U V Z : C} {p : U ⟶ V} {q : V ⟶ Z} (h : ExactPair p q) :
      imageSubobject p = kernelSubobject q := h.sc.exact_iff_image_eq_kernel.mp h.exact
  rw [au full, show (fun i => imageSubobject (colimit.ι _ i ≫ a)) =
    (fun i => kernelSubobject (u.app i)) from funext fun i =>
      by erw [first]; exact au (step i)] at joined
  exact joined

lemma Join.pull (hS : ∀ {i j}, (i ⟶ j) → S i ≤ S j)
    (h : Join T S) (f : Y ⟶ X) :
    Join (T.pull f) (fun i => (S i).pull f) := by
  let G : ι ⥤ C :=
    { obj i := (S i).quot
      map e := Subobject.quotOfLE (hS e)
      map_id i := by simp [← cancel_epi (S i).proj]
      map_comp {i _ _} _ _ := by simp [← cancel_epi (S i).proj] }
  let q : (Functor.const _).obj X ⟶ G :=
    { app i := (S i).proj
      naturality _ _ e := (Category.id_comp _).trans (Subobject.proj_quotOfLE (hS e)).symm }
  let u : Cocone ((Functor.const _).obj X) := ⟨_,q ≫ (colimit.cocone G).ι⟩
  let v : X ⟶ colimit G := (isColimitConstCocone _ _).desc u
  have next i : v = q.app i ≫ colimit.ι G i :=
    (Category.id_comp _).symm.trans ((isColimitConstCocone _ _).fac u i)
  have j : Join (kernelSubobject v) (fun i => kernelSubobject (S i).proj) :=
    join_kernel (colimit.isColimit _) q v next
  simp only [Subobject.kernel_proj] at j
  rw [h.unique j,← Subobject.kernel_comp]
  have z : Join (kernelSubobject (f ≫ v))
      (fun i => kernelSubobject (f ≫ (S i).proj)) :=
    join_kernel (colimit.isColimit _) ((Functor.const _).map f ≫ q) _
      (fun i => (congrArg (f ≫ ·) (next i)).trans (Category.assoc ..).symm)
  rw [show (fun i => kernelSubobject (f ≫ (S i).proj)) =
    (fun i => (S i).pull f) by simp [Subobject.kernel_comp,Subobject.kernel_proj]] at z
  exact z

lemma Join.inf (hS : ∀ {i j}, (i ⟶ j) → S i ≤ S j)
    (h : Join T S) (U : Subobject X) :
    Join (U ⊓ T) (fun i => U ⊓ S i) := by
  simpa only [Subobject.push_pull, Subobject.image_arrow] using
    (h.pull hS U.arrow).push U.arrow

end

end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer

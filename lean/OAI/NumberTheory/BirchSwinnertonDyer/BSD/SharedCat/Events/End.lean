module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.AE
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Event projectors and ranges in abelian categories

Reconstruction of an event system from its Boolean algebra of ranges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.Events

attribute [-simp] End.one_def End.mul_def
open FM
open scoped symmDiff

variable {C : Type*} [Category* C] [Abelian C] {V W : C}
  {X Y : Type*} {m : MeasurableSpace X} [MeasurableSpace Y]
  (E : Events X (End V)) {s t : Set X}

/-- Range of an event projector. -/
def obj (s : Set X) : Subobject V := imageSubobject (E s).coeHom

theorem image_eq_obj (s : Set X) : imageSubobject (E s).coeHom = E.obj s := rfl

theorem obj_eq_bot : E.obj s = ⊥ ↔ E s = 0 :=
  Subobject.image_eq_bot_iff.trans (End.coeHom_injective.eq_iff (b := 0))

theorem obj_not_measurable (h : ¬MeasurableSet s) : E.obj s = ⊥ := by
  rw [obj_eq_bot, E.not_measurable h]


@[reassoc (attr := simp)]
theorem comp_self (s) : (E s).coeHom ≫ (E s).coeHom = (E s).coeHom :=
  congrArg End.coeHom (E.mul_self s)

theorem image_le_obj_iff (f : W ⟶ V) :
    imageSubobject f ≤ E.obj s ↔ f ≫ (E s).coeHom = f :=
  Subobject.image_le_image_idem_iff _ (E.comp_self s)

theorem le_obj_iff (U : Subobject V) :
    U ≤ E.obj s ↔ U.arrow ≫ (E s).coeHom = U.arrow := by
  rw [← E.image_le_obj_iff, Subobject.image_arrow]

@[reassoc (attr := simp)]
theorem arrow_comp (s) : (E.obj s).arrow ≫ (E s).coeHom = (E.obj s).arrow :=
  (E.le_obj_iff _).mp le_rfl

theorem obj_eq_top : E.obj s = ⊤ ↔ E s = 1 := by
  rw [← top_le_iff, ← Subobject.push_id (⊤ : Subobject V), Subobject.push_top,
    E.image_le_obj_iff, Category.id_comp]
  exact End.coeHom_injective.eq_iff

@[simp] theorem obj_empty : E.obj ∅ = ⊥ := E.obj_eq_bot.mpr E.empty

@[simp] theorem obj_univ : E.obj Set.univ = ⊤ := E.obj_eq_top.mpr E.univ

theorem obj_compl (hs : MeasurableSet s) :
    E.obj sᶜ = kernelSubobject (E s).coeHom := by
  rw [← E.image_eq_obj, E.compl hs, End.coeHom_sub, End.coeHom_one,
    Subobject.image_id_sub_of_idem (E.comp_self s)]

theorem isCompl_obj (hs : MeasurableSet s) : IsCompl (E.obj s) (E.obj sᶜ) := by
  rw [E.obj_compl hs]
  exact Subobject.isCompl_image_kernel (E.comp_self s)


theorem mem_obj (x : El V) : x ∈ E.obj s ↔ ap (E s).coeHom x = x := by
  rw [← E.image_eq_obj, ← Subobject.kernel_id_sub_of_idem (E.comp_self s),
    mem_kernelSubobject, ap_sub, ap_id, sub_eq_zero, eq_comm]

theorem ap_mem_obj (s) (x : El V) : ap (E s).coeHom x ∈ E.obj s :=
  (mem_imageSubobject ..).mpr ⟨_, rfl⟩

theorem obj_le_obj : E.obj s ≤ E.obj t ↔ E t * E s = E s :=
  (E.image_le_obj_iff _).trans End.coeHom_injective.eq_iff

theorem obj_mono (h : s ⊆ t) (ht : MeasurableSet t) : E.obj s ≤ E.obj t :=
  E.obj_le_obj.mpr (E.mul_of_subset' h ht)

theorem obj_le_iff_eventuallyLE (hs : MeasurableSet s) (ht : MeasurableSet t) :
    E.obj s ≤ E.obj t ↔ s ≤ᶠ[E.ae] t := by
  rw [E.eventuallyLE_iff hs ht, E.obj_le_obj, (E.commute _ _).eq]

theorem obj_eq_obj : E.obj s = E.obj t ↔ E s = E t := by
  rw [le_antisymm_iff, E.obj_le_obj, E.obj_le_obj, (E.commute t s).eq]
  exact ⟨fun h => h.1.symm.trans h.2, fun h => by rw [h, E.mul_self]; exact ⟨rfl,rfl⟩⟩


theorem push_of_le_obj {U : Subobject V} (h : U ≤ E.obj s) :
    U.push (E s).coeHom = U := by
  change imageSubobject (U.arrow ≫ (E s).coeHom) = U
  rw [ (E.le_obj_iff _).mp h, Subobject.image_arrow]

theorem inf_obj_le_push (U : Subobject V) (s) :
    U ⊓ E.obj s ≤ U.push (E s).coeHom :=
  (E.push_of_le_obj inf_le_right).ge.trans (Subobject.push_mono _ inf_le_left)

theorem push_obj (s t) :
    (E.obj s).push (E t).coeHom = E.obj s ⊓ E.obj t := by
  refine le_antisymm (le_inf ?_ (Subobject.push_le_image _ _)) (E.inf_obj_le_push _ _)
  rw [← E.image_eq_obj, ← Subobject.image_comp, ← End.coeHom_mul, (E.commute _ _).eq,
    End.coeHom_mul, Subobject.image_comp]
  exact Subobject.push_le_image _ _

theorem obj_inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    E.obj (s ∩ t) = E.obj s ⊓ E.obj t := by
  rw [← E.image_eq_obj, E.inter hs ht, End.coeHom_mul, Subobject.image_comp,
    E.image_eq_obj, E.push_obj, inf_comm]

theorem disjoint_obj_iff : Disjoint (E.obj s) (E.obj t) ↔ E s * E t = 0 := by
  rw [disjoint_iff, inf_comm, ← E.push_obj, ← E.image_eq_obj, ← Subobject.image_comp,
    Subobject.image_eq_bot_iff, ← End.coeHom_mul]
  exact End.coeHom_injective.eq_iff

theorem disjoint_obj (h : Disjoint s t) : Disjoint (E.obj s) (E.obj t) :=
  E.disjoint_obj_iff.mpr (E.mul_of_disjoint h)


theorem obj_union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    E.obj (s ∪ t) = E.obj s ⊔ E.obj t := by
  refine le_antisymm ?_ (sup_le (E.obj_mono subset_union_left (hs.union ht))
    (E.obj_mono subset_union_right (hs.union ht)))
  rw [← E.image_eq_obj, ← Subobject.push_top, ← (E.isCompl_obj hs).sup_eq_top,
    Subobject.push_sup, E.push_obj, E.push_obj, ← E.obj_inter hs.compl (hs.union ht)]
  exact sup_le (le_sup_of_le_left inf_le_left)
    (le_sup_of_le_right (E.obj_mono (fun _ h => h.2.resolve_left h.1) ht))

theorem obj_biUnion_finset {ι : Type*} (I : Finset ι) {s : ι → Set X}
    (hs : ∀ i ∈ I, MeasurableSet (s i)) :
    E.obj (⋃ i ∈ I, s i) = I.sup (fun i => E.obj (s i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I _ ih =>
    simp only [Finset.forall_mem_insert] at hs
    rw [Finset.sup_insert, ← ih hs.2, Finset.set_biUnion_insert,
      E.obj_union hs.1 (Finset.measurableSet_biUnion _ hs.2)]


theorem obj_biInter_finset {ι : Type*} (I : Finset ι) {s : ι → Set X}
    (hs : ∀ i ∈ I, MeasurableSet (s i)) :
    E.obj (⋂ i ∈ I, s i) = I.inf (fun i => E.obj (s i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I _ ih =>
    simp only [Finset.forall_mem_insert] at hs
    rw [Finset.inf_insert, ← ih hs.2, Finset.set_biInter_insert,
      E.obj_inter hs.1 (Finset.measurableSet_biInter _ hs.2)]

theorem obj_push (f : X → Y) (hf : Measurable f) {s} (hs : MeasurableSet s) :
    (E.push f hf).obj s = E.obj (f ⁻¹' s) := by
  rw [← image_eq_obj, push_apply _ _ _ hs, image_eq_obj]

section

variable {R : Type*} [Ring R] (F : Events X R)

theorem symmDiff_eq_mul (hs : MeasurableSet s) (ht : MeasurableSet t) :
    F (s ∆ t) = (F s - F t) * (F s - F t) := by
  have hd : Disjoint (s \ t) (t \ s) := Set.disjoint_left.mpr fun _ x y => x.2 y.1
  rw [Set.symmDiff_def, F.union_of_disjoint (hs.diff ht) (ht.diff hs) hd,
    F.sdiff hs ht, F.sdiff ht hs, F.inter hs ht, F.inter ht hs,
    sub_mul, mul_sub, mul_sub, F.mul_self, F.mul_self, sub_sub_eq_add_sub, add_sub_assoc]


theorem symmDiff_mul_sub (hs : MeasurableSet s) (ht : MeasurableSet t) :
    F (s ∆ t) * (F s - F t) = F s - F t := by
  have hh := hs.symmDiff ht
  suffices F (s ∆ t) * (F (s \ t) - F (t \ s)) = F (s \ t) - F (t \ s) by
    rwa [F.sdiff hs ht, F.sdiff ht hs, inter_comm, sub_sub_sub_cancel_right] at this
  rw [Set.symmDiff_def] at hh ⊢
  rw [mul_sub, F.mul_of_subset' subset_union_left hh, F.mul_of_subset' subset_union_right hh]

end

theorem image_sub (hs : MeasurableSet s) (ht : MeasurableSet t) :
    imageSubobject (E s - E t).coeHom = E.obj (s ∆ t) := by
  refine le_antisymm ((E.image_le_obj_iff _).mpr
    (congrArg End.coeHom (E.symmDiff_mul_sub hs ht))) ?_
  rw [← E.image_eq_obj, E.symmDiff_eq_mul hs ht, End.coeHom_mul, Subobject.image_comp]
  exact Subobject.push_le_image ..

theorem eq_of_obj_le {E F : Events X (End V)}
    (h : ∀ s, MeasurableSet s → E.obj s ≤ F.obj s) : E = F := by
  refine ext fun s hs => End.coeHom_injective ?_
  rw [Subobject.idem_eq_iff (E.comp_self s) (F.comp_self s), ← E.obj_compl hs, ← F.obj_compl hs]
  exact ⟨h _ hs, h _ hs.compl⟩


section Reconstruction

variable [m]

/-- Laws characterizing the range function on measurable sets. -/
structure IsRange (U : Set X → Subobject V) : Prop where
  univ : U Set.univ = ⊤
  disjoint ⦃s t : Set X⦄ : MeasurableSet s → MeasurableSet t → Disjoint s t → Disjoint (U s) (U t)
  union ⦃s t : Set X⦄ : MeasurableSet s → MeasurableSet t → Disjoint s t → U (s ∪ t) = U s ⊔ U t

theorem isRange_obj : IsRange E.obj where
  univ := E.obj_univ
  disjoint _ _ _ _ hd := E.disjoint_obj hd
  union _ _ hs ht _ := E.obj_union hs ht

namespace IsRange
variable {m} {U : Set X → Subobject V} (h : IsRange U)

include h

theorem isCompl (hs : MeasurableSet s) : IsCompl (U s) (U sᶜ) :=
  ⟨h.disjoint hs hs.compl disjoint_compl_right,
    codisjoint_iff.mpr (by rw [← h.union hs hs.compl disjoint_compl_right,
      union_compl_self, h.univ])⟩

theorem empty : U ∅ = ⊥ := by
  simpa using h.disjoint MeasurableSet.empty MeasurableSet.empty (by simp)

theorem mono (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) : U s ≤ U t := by
  rw [← union_eq_self_of_subset_left hst, ← union_sdiff_self,
    h.union hs (ht.diff hs) Set.disjoint_sdiff_right]
  exact le_sup_left


def proj (hs : MeasurableSet s) : V ⟶ V :=
  Subobject.splitProj (h.isCompl hs)

theorem image_proj (hs : MeasurableSet s) : imageSubobject (h.proj hs) = U s :=
  Subobject.image_splitProj _

theorem ap_proj (hs : MeasurableSet s) {x} (hx : x ∈ U s) : ap (h.proj hs) x = x := by
  obtain ⟨x,rfl⟩ := hx
  rw [← ap_comp, proj, Subobject.arrow_splitProj_left]

theorem ap_proj_compl (hs : MeasurableSet s) {x} (hx : x ∈ U sᶜ) : ap (h.proj hs) x = 0 := by
  obtain ⟨x,rfl⟩ := hx
  rw [← ap_comp, proj, Subobject.arrow_splitProj_right, ap_zero]

theorem proj_univ : h.proj MeasurableSet.univ = 𝟙 V := by
  apply ap_ext
  intro x
  rw [ap_id, h.ap_proj _ (by rw [h.univ]; exact mem_top x)]

theorem proj_compl (hs : MeasurableSet s) : h.proj hs.compl = 𝟙 V - h.proj hs := by
  rw [proj, proj, ← Subobject.splitProj_symm]
  congr 1
  rw [compl_compl]


theorem proj_inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    h.proj (hs.inter ht) = h.proj ht ≫ h.proj hs := by
  apply ap_ext
  intro x
  rw [ap_comp]
  have hx : x ∈ U t ⊔ U tᶜ := by rw [(h.isCompl ht).sup_eq_top]; exact mem_top x
  rw [FM.mem_sup] at hx
  obtain ⟨x,hx,y,hy,rfl⟩ := hx
  have hy' := mem_of_le (h.mono ht.compl (hs.inter ht).compl
    (compl_subset_compl.mpr inter_subset_right)) hy
  rw [map_add, map_add (ap (h.proj ht)), h.ap_proj ht hx, h.ap_proj_compl ht hy,
    h.ap_proj_compl _ hy', add_zero, add_zero]
  have hd : Disjoint (s ∩ t) (t \ s) := Set.disjoint_sdiff_right.mono_left inter_subset_left
  have hup := h.union (hs.inter ht) (ht.diff hs) hd
  rw [show s ∩ t ∪ t \ s = t by rw [inter_comm, inter_union_sdiff]] at hup
  rw [hup, FM.mem_sup] at hx
  obtain ⟨x,hx,y,hy,rfl⟩ := hx
  have hx' := mem_of_le (h.mono (hs.inter ht) hs inter_subset_left) hx
  have hy' := mem_of_le (h.mono (ht.diff hs) hs.compl fun _ h => h.2) hy
  have hy'' := mem_of_le (h.mono hs.compl (hs.inter ht).compl
    (compl_subset_compl.mpr inter_subset_left)) hy'
  rw [map_add, map_add, h.ap_proj _ hx, h.ap_proj hs hx',
    h.ap_proj_compl hs hy', h.ap_proj_compl _ hy'']


def events : Events X (End V) :=
  ofMeasurable (fun _ hs => End.coeEnd (h.proj hs)) (congrArg End.coeEnd h.proj_univ)
    (fun _ hs => congrArg End.coeEnd (h.proj_compl hs))
    (fun _ _ hs ht => congrArg End.coeEnd (h.proj_inter hs ht))

@[simp] theorem obj_events (hs : MeasurableSet s) : h.events.obj s = U s := by
  rw [← image_eq_obj, events, ofMeasurable_apply _ _ _ _ hs, End.coeHom_coeEnd, h.image_proj]

theorem existsUnique : ∃! E : Events X (End V), ∀ s, MeasurableSet s → E.obj s = U s :=
  ⟨h.events, fun _ hs => h.obj_events hs, fun _ hE =>
    eq_of_obj_le fun s hs => (hE s hs).le.trans (h.obj_events hs).ge⟩

end IsRange

end Reconstruction


section Intertwining

variable {Z : C} (F : Events X (End W)) {G : Events X (End Z)}

/-- Intertwining morphism of event systems. -/
def Intertwines (f : V ⟶ W) : Prop :=
  ∀ s, (E s).coeHom ≫ f = f ≫ (F s).coeHom

theorem intertwines_iff_commutesWith (f : End V) :
    E.Intertwines E f.coeHom ↔ E.CommutesWith f := by
  simp only [Intertwines, ← End.coeHom_mul, End.coeHom_injective.eq_iff]
  exact forall_congr' fun _ => eq_comm

@[simp] theorem intertwines_id : E.Intertwines E (𝟙 _) := by intro; simp

@[simp] theorem intertwines_zero : E.Intertwines F 0 := by intro; simp

variable {E F} {f : V ⟶ W}

theorem intertwines_of_measurable
    (h : ∀ s, MeasurableSet s → (E s).coeHom ≫ f = f ≫ (F s).coeHom) :
    E.Intertwines F f := by
  intro s
  by_cases hs : MeasurableSet s
  · exact h s hs
  · simp [hs]

namespace Intertwines

variable (hf : E.Intertwines F f)
include hf

@[reassoc] theorem comm (s) : (E s).coeHom ≫ f = f ≫ (F s).coeHom := hf _

theorem comp {g : W ⟶ Z} (hg : F.Intertwines G g) : E.Intertwines G (f ≫ g) := by
  intro s
  rw [hf.comm_assoc, hg.comm, Category.assoc]

theorem add {g : V ⟶ W} (hg : E.Intertwines F g) : E.Intertwines F (f + g) := by
  intro s
  rw [Preadditive.comp_add, Preadditive.add_comp, hf.comm, hg.comm]


theorem neg : E.Intertwines F (-f) := by
  intro s
  rw [Preadditive.comp_neg, Preadditive.neg_comp, hf.comm]

theorem of_mono [Mono f] {g : Z ⟶ V} (hg : G.Intertwines F (g ≫ f)) :
    G.Intertwines E g := by
  intro s
  rw [← cancel_mono f, Category.assoc, hg.comm, Category.assoc, Category.assoc, hf.comm]

theorem of_epi [Epi f] {g : W ⟶ Z} (hg : E.Intertwines G (f ≫ g)) :
    F.Intertwines G g := by
  intro s
  rw [← cancel_epi f, ← hf.comm_assoc, hg.comm, Category.assoc]

theorem inv [IsIso f] : F.Intertwines E (CategoryTheory.inv f) := by
  apply hf.of_mono
  simp

theorem push (g : X → Y) (hg : Measurable g) :
    (E.push g hg).Intertwines (F.push g hg) f :=
  intertwines_of_measurable fun s hs => by
    rw [push_apply _ _ _ hs, push_apply _ _ _ hs, hf.comm]

theorem push_le (s) : (E.obj s).push f ≤ F.obj s :=
  ((Subobject.comm_idem_iff (E.comp_self _) (F.comp_self _) f).mp (hf s)).1

theorem push_obj (s) : (E.obj s).push f = imageSubobject f ⊓ F.obj s := by
  refine le_antisymm (le_inf (Subobject.push_le_image _ _) (hf.push_le s)) ?_
  rw [← image_eq_obj E, ← Subobject.image_comp, hf.comm, Subobject.image_comp]
  exact F.inf_obj_le_push _ _

theorem push_obj_of_epi [Epi f] (s) : (E.obj s).push f = F.obj s := by
  rw [hf.push_obj, Subobject.image_eq_top_iff.mpr inferInstance, top_inf_eq]


theorem pull_obj (s) : (F.obj s).pull f = kernelSubobject f ⊔ E.obj s := by
  rw [← Subobject.pull_push, hf.push_obj, Subobject.pull_inf,
    Subobject.pull_eq_top_iff.mpr le_rfl, top_inf_eq]

theorem pull_obj_of_mono [Mono f] (s) : (F.obj s).pull f = E.obj s := by
  rw [hf.pull_obj, Subobject.kernel_eq_bot_iff.mpr inferInstance, bot_sup_eq]

theorem ae_le_of_epi [Epi f] : F.ae ≤ E.ae := by
  intro s hs
  rw [mem_ae] at hs ⊢
  obtain ⟨t,ht,h,k⟩ := hs
  refine ⟨t,ht,?_,k⟩
  rw [← obj_eq_top, ← hf.push_obj_of_epi, E.obj_eq_top.mpr h,
    Subobject.push_top, Subobject.image_eq_top_iff]
  infer_instance

theorem ae_le_of_mono [Mono f] : E.ae ≤ F.ae := by
  intro s hs
  rw [mem_ae] at hs ⊢
  obtain ⟨t,ht,h,k⟩ := hs
  exact ⟨t,ht,by rw [← obj_eq_top, ← hf.pull_obj_of_mono, F.obj_eq_top.mpr h,
    Subobject.pull_top],k⟩

end Intertwines

theorem intertwines_iff_push_le :
    E.Intertwines F f ↔ ∀ s, MeasurableSet s → (E.obj s).push f ≤ F.obj s :=
  ⟨fun h s _ => h.push_le s, fun h => intertwines_of_measurable fun s hs => by
    rw [Subobject.comm_idem_iff (E.comp_self _) (F.comp_self _),
      ← E.obj_compl hs, ← F.obj_compl hs]
    exact ⟨h s hs, h _ hs.compl⟩⟩

end Intertwining


section Invariant

variable {U T : Subobject V}

/-- Invariant under all events. -/
def Invariant (U : Subobject V) : Prop := ∀ s, U.push (E s).coeHom ≤ U

theorem invariant_bot : E.Invariant ⊥ := by intro; simp

theorem invariant_top : E.Invariant ⊤ := fun _ => le_top

theorem invariant_obj (s) : E.Invariant (E.obj s) :=
  fun _ => (E.push_obj _ _).le.trans inf_le_left

variable {E} {F : Events X (End W)}

theorem invariant_of_measurable (h : ∀ s, MeasurableSet s → U.push (E s).coeHom ≤ U) :
    E.Invariant U := by
  intro s
  by_cases hs : MeasurableSet s
  · exact h s hs
  · simp [hs]

theorem Invariant.push_eq (h : E.Invariant U) (s) :
    U.push (E s).coeHom = U ⊓ E.obj s :=
  le_antisymm (le_inf (h s) (Subobject.push_le_image _ _)) (E.inf_obj_le_push _ _)

theorem Invariant.pull_eq (h : E.Invariant U) (s) :
    U.pull (E s).coeHom = kernelSubobject (E s).coeHom ⊔ U := by
  rw [← Subobject.pull_push, h.push_eq, Subobject.pull_inf,
    Subobject.pull_eq_top_iff.mpr (le_refl (E.obj s)), inf_top_eq]

theorem Invariant.sup (h : E.Invariant U) (k : E.Invariant T) : E.Invariant (U ⊔ T) :=
  fun s => (Subobject.push_sup ..).le.trans (sup_le_sup (h s) (k s))

theorem Invariant.inf (h : E.Invariant U) (k : E.Invariant T) : E.Invariant (U ⊓ T) :=
  fun s => le_inf ((Subobject.push_mono _ inf_le_left).trans (h s))
    ((Subobject.push_mono _ inf_le_right).trans (k s))


theorem invariant_iSup [SubobjectComplete C] {ι : Sort*} {u : ι → Subobject V}
    (h : ∀ i, E.Invariant (u i)) : E.Invariant (⨆ i, u i) :=
  fun s => (Subobject.push_iSup ..).le.trans (iSup_mono fun i => h i s)

theorem invariant_iInf [SubobjectComplete C] {ι : Sort*} {u : ι → Subobject V}
    (h : ∀ i, E.Invariant (u i)) : E.Invariant (⨅ i, u i) :=
  fun s => le_iInf fun i => (Subobject.push_mono _ (iInf_le _ i)).trans (h i s)

theorem Invariant.map (h : E.Invariant U) {f : V ⟶ W} (hf : E.Intertwines F f) :
    F.Invariant (U.push f) := by
  intro s
  rw [← Subobject.push_comp, ← hf.comm, Subobject.push_comp]
  exact Subobject.push_mono _ (h s)

theorem Invariant.comap (h : E.Invariant U) {f : W ⟶ V} (hf : F.Intertwines E f) :
    F.Invariant (U.pull f) := by
  intro s
  rw [← Subobject.push_le_iff_le_pull, ← Subobject.push_comp, hf.comm, Subobject.push_comp]
  exact (Subobject.push_mono _ (Subobject.push_pull_le _ _)).trans (h s)

theorem Intertwines.invariant_image {f : V ⟶ W} (hf : E.Intertwines F f) :
    F.Invariant (imageSubobject f) :=
  Subobject.push_top f ▸ E.invariant_top.map hf

theorem Intertwines.invariant_kernel {f : V ⟶ W} (hf : E.Intertwines F f) :
    E.Invariant (kernelSubobject f) :=
  Subobject.pull_bot f ▸ F.invariant_bot.comap hf

end Invariant


section Induced

/-- Event structure by restriction along a mono. -/
def ofMono (f : W ⟶ V) [Mono f] (g : Set X → (W ⟶ W))
    (h : ∀ s, g s ≫ f = f ≫ (E s).coeHom) : Events X (End W) where
  toFun s := End.coeEnd (g s)
  not_measurable' hs := End.coeHom_injective <| (cancel_mono f).mp (by simp [h,hs])
  univ' := End.coeHom_injective <| (cancel_mono f).mp (by simp [h])
  compl' hs := End.coeHom_injective <| (cancel_mono f).mp (by
    simp [h, E.compl hs, Preadditive.sub_comp, Preadditive.comp_sub])
  inter' hs ht := End.coeHom_injective <| (cancel_mono f).mp (by
    rw [End.coeHom_coeEnd, End.coeHom_mul, End.coeHom_coeEnd, End.coeHom_coeEnd, h,
      E.inter hs ht, End.coeHom_mul, Category.assoc, h, ← Category.assoc, ← h, Category.assoc])

/-- Event structure by descent along an epi. -/
def ofEpi (f : V ⟶ W) [Epi f] (g : Set X → (W ⟶ W))
    (h : ∀ s, (E s).coeHom ≫ f = f ≫ g s) : Events X (End W) where
  toFun s := End.coeEnd (g s)
  not_measurable' hs := End.coeHom_injective <| (cancel_epi f).mp (by simp [← h,hs])
  univ' := End.coeHom_injective <| (cancel_epi f).mp (by simp [← h])
  compl' hs := End.coeHom_injective <| (cancel_epi f).mp (by
    simp [← h, E.compl hs, Preadditive.sub_comp, Preadditive.comp_sub])
  inter' hs ht := End.coeHom_injective <| (cancel_epi f).mp (by
    rw [End.coeHom_coeEnd, End.coeHom_mul, End.coeHom_coeEnd, End.coeHom_coeEnd, ← h,
      E.inter hs ht, End.coeHom_mul, Category.assoc, h, ← Category.assoc, h, Category.assoc])

theorem intertwines_ofMono (f : W ⟶ V) [Mono f] (g : Set X → (W ⟶ W)) (h) :
    (E.ofMono f g h).Intertwines E f := h

theorem intertwines_ofEpi (f : V ⟶ W) [Epi f] (g : Set X → (W ⟶ W)) (h) :
    E.Intertwines (E.ofEpi f g h) f := h

variable {U : Subobject V}

def restrict (h : E.Invariant U) : Events X (End (U : C)) :=
  E.ofMono U.arrow (fun s => Subobject.subRestrict _ (h s)) fun _ =>
    Subobject.subRestrict_arrow ..

def quot (h : E.Invariant U) : Events X (End U.quot) :=
  E.ofEpi U.proj (fun s => Subobject.quotMap _ (h s)) fun _ =>
    (Subobject.proj_quotMap ..).symm


theorem intertwines_restrict (h : E.Invariant U) : (E.restrict h).Intertwines E U.arrow :=
  E.intertwines_ofMono _ _ _

theorem intertwines_quot (h : E.Invariant U) : E.Intertwines (E.quot h) U.proj :=
  E.intertwines_ofEpi _ _ _

theorem obj_restrict (h : E.Invariant U) (s) :
    (E.restrict h).obj s = (E.obj s).pull U.arrow :=
  ((E.intertwines_restrict h).pull_obj_of_mono s).symm

theorem obj_quot (h : E.Invariant U) (s) :
    (E.quot h).obj s = (E.obj s).push U.proj :=
  ((E.intertwines_quot h).push_obj_of_epi s).symm

/-- Conditioning on an event. -/
def cond (s) : Events X (End (E.obj s : C)) := E.restrict (E.invariant_obj s)

theorem intertwines_cond (s) : (E.cond s).Intertwines E (E.obj s).arrow :=
  E.intertwines_restrict _

theorem cond_obj (s t) : (E.cond s).obj t = (E.obj t).pull (E.obj s).arrow :=
  E.obj_restrict ..

theorem cond_obj_push (s t) :
    ((E.cond s).obj t).push (E.obj s).arrow = E.obj s ⊓ E.obj t := by
  rw [(E.intertwines_cond s).push_obj, Subobject.image_arrow]

theorem cond_apply_eq_one (s t) : E.cond s t = 1 ↔ E.obj s ≤ E.obj t := by
  rw [← obj_eq_top, cond_obj, Subobject.pull_eq_top_iff, Subobject.image_arrow]

theorem cond_apply_self (s) : E.cond s s = 1 := (E.cond_apply_eq_one s s).mpr le_rfl


theorem ae_cond (hs : MeasurableSet s) : (E.cond s).ae = E.ae ⊓ 𝓟 s := by
  refine le_antisymm (le_inf (E.intertwines_cond s).ae_le_of_mono (le_principal_iff.mpr
    ((mem_ae_iff _ hs).mpr (E.cond_apply_self s)))) ?_
  intro t ht
  obtain ⟨u, hu, h, hut⟩ := (mem_ae _).mp ht
  rw [E.cond_apply_eq_one, E.obj_le_iff_eventuallyLE hs hu] at h
  exact mem_of_superset (mem_inf_principal.mpr h) hut

end Induced

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.SubobjectFill
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.TowerFill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerFinite
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Transferring finite lattice calculations through inverse limits

A `Thread` identifies a subobject in the limit by levelwise tests.
In a replete category with continuous extended length and exact
countable products, the limit on towers of finite-length objects
is exact; thus we can transfer even joins (finite) and images.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite

namespace BSD.P3.Absolute
open SharedCat

universe v u

namespace FastTower
variable {C : Type u} [Category.{v} C] [HasCountableLimits C]

scoped instance (priority := high) : HasLimitsOfShape ℕᵒᵖ C := inferInstance
scoped instance (priority := high) (X : ℕᵒᵖ ⥤ C) : HasLimit X := inferInstance

end FastTower
open scoped FastTower
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableLimits C]
  [SubobjectComplete C]
  {X Y : ℕᵒᵖ ⥤ C}

abbrev Bits (X : ℕᵒᵖ ⥤ C) := ∀ n, Subobject (X.obj n)

@[expose] def meetLimit (X : ℕᵒᵖ ⥤ C) (s : Bits X) : Subobject (limit X) :=
  ⨅ n, (s n).pull (limit.π X n)

structure Thread (X : ℕᵒᵖ ⥤ C) (S : Subobject (limit X)) (s : Bits X) : Prop where
  compat {i j : ℕᵒᵖ} (g : i ⟶ j) : (s i).push (X.map g) ≤ s j
  eq : S = meetLimit X s

namespace Thread
variable {S T : Subobject (limit X)} {s t : Bits X}

lemma le_iff (h : Thread X S s) :
    T ≤ S ↔ ∀ n, T.push (limit.π X n) ≤ s n := by
  simp only [h.eq, meetLimit, le_iInf_iff, Subobject.push_le_iff_le_pull]

lemma proj (h : Thread X S s) (n) : S.push (limit.π X n) ≤ s n :=
  h.le_iff.mp le_rfl n

lemma le (h : Thread X S s) (k : Thread X T t) (he : ∀ n, s n ≤ t n) : S ≤ T :=
  k.le_iff.mpr fun n => (h.proj n).trans (he n)

lemma ext (h : Thread X S s) (k : Thread X T t) (he : ∀ n, s n = t n) : S = T := by
  rw [h.eq,k.eq,funext he]

lemma bot (X : ℕᵒᵖ ⥤ C) : Thread X ⊥ (fun _ => ⊥) := by
  refine ⟨fun g => by rw [Subobject.push_bot], bot_unique ?_ |>.symm⟩
  set U := meetLimit X _
  rw [← Subobject.image_arrow U, le_bot_iff, Subobject.image_eq_bot_iff]
  apply limit.hom_ext
  intro n
  rw [zero_comp, ← Subobject.le_kernel_iff, ← Subobject.pull_bot]
  exact iInf_le (fun n => Subobject.pull (limit.π X n) ⊥) n

lemma top (X : ℕᵒᵖ ⥤ C) : Thread X ⊤ (fun _ => ⊤) :=
  ⟨fun _ => le_top, by simp [meetLimit,Subobject.pull_top]⟩

lemma inf (h : Thread X S s) (k : Thread X T t) :
    Thread X (S ⊓ T) (fun n => s n ⊓ t n) :=
  ⟨fun g => le_inf ((Subobject.push_mono _ inf_le_left).trans (h.compat g))
    ((Subobject.push_mono _ inf_le_right).trans (k.compat g)),
    by simp only [h.eq,k.eq,meetLimit,Subobject.pull_inf,iInf_inf_eq]⟩

lemma pull (h : Thread X S s) (f : Y ⟶ X) :
    Thread Y (S.pull (limMap f)) (fun n => (s n).pull (f.app n)) := by
  constructor
  · intro i j g
    rw [Subobject.push_le_iff_le_pull, ← Subobject.pull_comp, f.naturality,
      Subobject.pull_comp]
    exact Subobject.pull_mono _ (Subobject.push_le_iff_le_pull.mp (h.compat g))
  · simp only [h.eq,meetLimit,Subobject.pull_iInf, ← Subobject.pull_comp, limMap_π]

lemma kernel (f : X ⟶ Y) :
    Thread X (kernelSubobject (limMap f)) (fun n => kernelSubobject (f.app n)) := by
  simpa only [Subobject.pull_bot] using (bot Y).pull f

private def sub (h : Thread X S s) : ℕᵒᵖ ⥤ C where
  obj n := s n
  map g := Subobject.subRestrict _ (h.compat g)
  map_id n := by rw [← cancel_mono (s n).arrow]; simp
  map_comp {i j k} _ _ := by rw [← cancel_mono (s k).arrow]; simp

private def inc (h : Thread X S s) : h.sub ⟶ X where
  app n := (s n).arrow
  naturality _ _ g := Subobject.subRestrict_arrow _ (h.compat g)

private lemma image_inc (h : Thread X S s) :
    imageSubobject (limMap h.inc) = S := by
  refine le_antisymm (h.le_iff.mpr fun n => ?_) ?_
  · rw [← Subobject.image_comp, limMap_π, Subobject.image_comp]
    exact (Subobject.push_le_image ..).trans (Subobject.image_arrow (s n)).le
  let c : Cone h.sub :=
    { pt := S
      π :=
        { app := fun n => Subobject.subRestrict _ (h.proj n)
          naturality := by
            intro i j g
            change 𝟙 (S : C) ≫ Subobject.subRestrict _ (h.proj j) =
              Subobject.subRestrict _ (h.proj i) ≫ Subobject.subRestrict _ (h.compat g)
            rw [← cancel_mono (s j).arrow]
            simp } }
  have e : limit.lift h.sub c ≫ limMap h.inc = S.arrow := by
    apply limit.hom_ext
    intro i
    rw [Category.assoc, limMap_π, limit.lift_π_assoc]
    exact Subobject.subRestrict_arrow _ (h.proj i)
  calc
    S = imageSubobject (limit.lift h.sub c ≫ limMap h.inc) := by rw [e,Subobject.image_arrow]
    _ ≤ _ := by rw [Subobject.image_comp]; exact Subobject.push_le_image ..

lemma onto [Replete C] (h : Thread X S s) (he : ∀ {i j} (g : i ⟶ j),
    (s i).push (X.map g) = s j) (n) : S.push (limit.π X n) = s n := by
  have he' : Epi (limit.π h.sub n) := Replete.epi_π
    (fun _ => (Subobject.epi_subRestrict_iff _ (h.compat _)).mpr (he _)) n
  rw [← h.image_inc, ← Subobject.image_comp, limMap_π, Subobject.image_comp,
    Subobject.image_eq_top_iff.mpr he', Subobject.push_top]
  exact Subobject.image_arrow _

private def quo (h : Thread X S s) : ℕᵒᵖ ⥤ C where
  obj n := (s n).quot
  map g := Subobject.quotMap _ (h.compat g)
  map_id n := by rw [← cancel_epi (s n).proj]; simp
  map_comp {i j k} _ _ := by rw [← cancel_epi (s i).proj]; simp

private def out (h : Thread X S s) : X ⟶ h.quo where
  app n := (s n).proj
  naturality _ _ g := (Subobject.proj_quotMap _ (h.compat g)).symm

private def subMap (h : Thread X S s) {V : Subobject (limit Y)} {v' : Bits Y}
    (k : Thread Y V v') (f : X ⟶ Y)
    (he : ∀ n, (s n).push (f.app n) = v' n) : h.sub ⟶ k.sub where
  app n := Subobject.subRestrict _ (he n).le
  naturality i j g := by
    change Subobject.subRestrict _ (h.compat g) ≫ Subobject.subRestrict _ (he j).le =
      Subobject.subRestrict _ (he i).le ≫ Subobject.subRestrict _ (k.compat g)
    rw [← cancel_mono (v' j).arrow]
    simp

end Thread

section
variable [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]

abbrev FinTower (X : ℕᵒᵖ ⥤ C) : Prop :=
  ∀ n, elen (X.obj n) ≠ ⊤

lemma FinTower.epi (hx : FinTower X) (f : X ⟶ Y) (hf : ∀ n, Epi (f.app n)) :
    Epi (limMap f) := by
  have hs : (ShortComplex.kernelSequence f).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact f
      mono_f := inferInstanceAs (Mono (kernel.ι f))
      epi_g := NatTrans.epi_of_epi_app f }
  have hk : FinTower (kernel f) := fun n =>
    ne_top_of_le_ne_top (hx n) (show elen (((evaluation _ C).obj n).obj (kernel f)) ≤
      elen (((evaluation _ C).obj n).obj X) from
      elen_le_of_mono (((evaluation _ C).obj n).map (kernel.ι f)))
  exact (Tower.shortExact_lim hs (Tower.acyclic_of_finite (fun _ => hk _))).epi_g

namespace Thread
variable {S T : Subobject (limit X)} {s t : Bits X}

private lemma sub_push (h : Thread X S s) {V : Subobject (limit Y)} {v' : Bits Y}
    (k : Thread Y V v') (hx : FinTower X) (f : X ⟶ Y)
    (he : ∀ n, (s n).push (f.app n) = v' n) :
    S.push (limMap f) = V := by
  let g := h.subMap k f he
  have hx' : FinTower h.sub := fun n =>
    show elen (s n : C) ≠ ⊤ from ne_top_of_le_ne_top (hx n) (elen_le_of_mono (s n).arrow)
  have hg : Epi (limMap g) := hx'.epi g fun n =>
    (Subobject.epi_subRestrict_iff _ (he n).le).mpr (he n)
  have eq : h.inc ≫ f = g ≫ k.inc :=
    NatTrans.ext (funext fun n => (Subobject.subRestrict_arrow _ (he n).le).symm)
  have eql : limMap h.inc ≫ limMap f = limMap g ≫ limMap k.inc := by
    change lim.map _ ≫ lim.map _ = lim.map _ ≫ lim.map _
    rw [← Functor.map_comp, eq, Functor.map_comp]
  calc
    _ = imageSubobject (limMap h.inc ≫ limMap f) := by rw [Subobject.image_comp, h.image_inc]
    _ = V := by rw [eql, Subobject.image_comp, Subobject.image_eq_top_iff.mpr hg,
      Subobject.push_top, k.image_inc]

lemma push (h : Thread X S s) (hx : FinTower X) (f : X ⟶ Y) :
    Thread Y (S.push (limMap f)) (fun n => (s n).push (f.app n)) := by
  let t : Bits Y := fun n => (s n).push (f.app n)
  have k : Thread Y (meetLimit Y t) t :=
    ⟨fun g => by
      dsimp [t]
      rw [← Subobject.push_comp, ← f.naturality, Subobject.push_comp]
      exact Subobject.push_mono _ (h.compat g), rfl⟩
  exact ⟨k.compat, h.sub_push k hx f (fun _ => rfl)⟩

lemma image (hx : FinTower X) (f : X ⟶ Y) :
    Thread Y (imageSubobject (limMap f)) (fun n => imageSubobject (f.app n)) := by
  simpa only [Subobject.push_top] using (top X).push hx f


lemma sup (h : Thread X S s) (k : Thread X T t) (hx : FinTower X) :
    Thread X (S ⊔ T) (fun n => s n ⊔ t n) := by
  have kr (n) : kernelSubobject (h.out.app n) = s n := Subobject.kernel_proj _
  have eq : kernelSubobject (limMap h.out) = S :=
    (kernel h.out).ext h kr
  simpa only [Subobject.pull_push, kr, eq] using ((k.push hx h.out).pull h.out)

lemma finset {α : Type*} {U : α → Subobject (limit X)} {u : α → Bits X}
    (hx : FinTower X) (hu : ∀ i, Thread X (U i) (u i)) (F : Finset α) :
    Thread X (⨆ i ∈ F, U i) (fun n => ⨆ i ∈ F, u i n) := by
  classical
  induction F using Finset.induction with
  | empty => simpa using bot X
  | insert a _ _ ih => simpa only [Finset.iSup_insert] using (hu a).sup ih hx

lemma iSup {α : Type*} [Finite α] {U : α → Subobject (limit X)} {u : α → Bits X}
    (hx : FinTower X) (hu : ∀ i, Thread X (U i) (u i)) :
    Thread X (⨆ i, U i) (fun n => ⨆ i, u i n) := by
  let := Fintype.ofFinite α
  simpa using finset hx hu Finset.univ

lemma iSup₂ {α : Type*} [Finite α] {p : α → Prop}
    {U : ∀ i, p i → Subobject (limit X)} {u : ∀ i, p i → Bits X}
    (hx : FinTower X) (hu : ∀ i hi, Thread X (U i hi) (u i hi)) :
    Thread X (⨆ i, ⨆ hi, U i hi) (fun n => ⨆ i, ⨆ hi, u i hi n) := by
  simpa only [iSup_subtype] using
    iSup (U := fun i : Subtype p => U i.1 i.2) (u := fun i => u i.1 i.2) hx (fun i => hu _ _)

lemma compl (h : Thread X S s) (k : Thread X T t) (hx : FinTower X)
    (he : ∀ n, IsCompl (s n) (t n)) : IsCompl S T :=
  ⟨disjoint_iff.mpr ((h.inf k).ext (bot X) fun n => (he n).inf_eq_bot),
   codisjoint_iff.mpr ((h.sup k hx).ext (top X) fun n => (he n).sup_eq_top)⟩

end Thread
end

omit [SubobjectComplete C] [HasCountableLimits C] in
lemma fill_of_bot {A : C} {U : ℕ → Subobject A} (h : Antitone U) (n : ℕ) (he : U n = ⊥) :
    Subobject.Fill U := by
  have mono : Mono (U n).proj :=
    Subobject.kernel_eq_bot_iff.mp ((Subobject.kernel_proj _).trans he)
  have iso : IsIso (U n).proj := isIso_of_mono_of_epi _
  refine Subobject.Fill.of_lift h (fun k => (cancel_mono _).mp (k n)) ?_
  intro Y f hf
  refine ⟨f n ≫ inv (U n).proj, fun m => ?_⟩
  rcases le_total m n with k|k
  · rw [← Subobject.proj_quotStep (h k)]
    rw [Category.assoc, IsIso.inv_hom_id_assoc, hf k]
  · have eq : Subobject.quotStep (h k) ≫ inv (U n).proj ≫ (U m).proj = 𝟙 _ := by
      rw [← cancel_epi (U m).proj]; simp
    rw [← hf k, Category.assoc, Category.assoc, eq, Category.comp_id]

namespace Thread

lemma fill {U : ℕ → Subobject (limit X)} {s : ℕ → Bits X}
    (h : ∀ i, Thread X (U i) (s i))
    (k : ∀ n, Subobject.Fill fun i => s i n) :
    Subobject.Fill U :=
  Subobject.Fill.of_limit (limit.isLimit X) k
    (fun _ _ g i => ⟨i, (h i).compat g⟩) (fun i _ => (h i).le_iff)

lemma bot_of_late {S : Subobject (limit X)} {s : Bits X}
    (h : Thread X S s)
    (k : ∀ n, ∃ m, ∃ g : m ⟶ n, s m ≤ kernelSubobject (X.map g)) :
    S = ⊥ := by
  refine le_bot_iff.mp ((bot X).le_iff.mpr fun n => ?_)
  obtain ⟨m,g,hm⟩ := k n
  rw [← limit.w X g, Subobject.push_comp, Subobject.push_le_iff_le_pull, Subobject.pull_bot]
  exact (h.proj m).trans hm

end Thread
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Absolute
import Mathlib.CategoryTheory.Idempotents.HomologicalComplex


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open HomologicalComplex

namespace BSD.SharedCat

variable {C : Type*} [Category* C] [Preadditive C] (K : CochainComplex C ℤ)

open Preadditive

private lemma square_idem {Y : C} (e f p : Y ⟶ Y)
    (he : e ≫ e = e) (hf : f ≫ f = f) (h : f ≫ e = 0) (hp : p = 𝟙 _ - (e + f)) :
    (p ≫ p) ≫ (p ≫ p) = p ≫ p := by
  have h₁ : p ≫ e = 0 := by simp [hp,sub_comp,add_comp,he,h]
  have h₂ : f ≫ p = 0 := by simp [hp,comp_sub,comp_add,hf,h]
  have h₃ : p ≫ p ≫ p = p ≫ p := by
    calc
      _ = p ≫ (𝟙 _ - (e + f)) ≫ p := by rw [← hp]
      _ = _ := by rw [sub_comp,add_comp,h₂,add_zero,comp_sub,← Category.assoc p e,h₁]; simp
  rw [Category.assoc,h₃,h₃]

private lemma exists_idem :
    ∃ P : K ⟶ K, P ≫ P = P ∧ Nonempty (Homotopy P (𝟙 K)) ∧
      ∀ i j, HasGInv (K.d i j) → P.f i ≫ K.d i j = 0 := by
  have : ∀ i j, ∃ g : K.X j ⟶ K.X i,
      (HasGInv (K.d i j) → K.d i j ≫ g ≫ K.d i j = K.d i j) ∧
      (K.d i j ≫ g) ≫ K.d i j ≫ g = K.d i j ≫ g ∧
      (g ≫ K.d i j) ≫ g ≫ K.d i j = g ≫ K.d i j := by
    intro i j
    by_cases h : HasGInv (K.d i j)
    · obtain ⟨g,hg⟩ := h
      refine ⟨g,fun _ => hg,?_,by rw [Category.assoc,hg]⟩
      rw [← Category.assoc _ (K.d i j),Category.assoc (K.d i j),hg]
    · exact ⟨0,by simp [h]⟩
  choose g hg he hf using this
  let p : K ⟶ K := 𝟙 K - Homotopy.nullHomotopicMap' (fun i j _ => g j i)
  have pf (i : ℤ) :
      p.f i = 𝟙 _ - ((K.d i (i+1) ≫ g i (i+1)) + (g (i-1) i ≫ K.d (i-1) i)) := by
    simp only [p,sub_f_apply,id_f]
    rw [Homotopy.nullHomotopicMap'_f (show i-1+1=i by lia) (show i+1=i+1 by rfl)]
  let ep : Homotopy (𝟙 K) p := Homotopy.equivSubZero.symm (by
    rw [show 𝟙 K - p = Homotopy.nullHomotopicMap' (fun i j _ => g j i) by
      exact sub_sub_cancel _ _]
    exact Homotopy.nullHomotopy' _)
  refine ⟨p ≫ p, ?_, ⟨(ep.symm.comp ep.symm).trans (.ofEq (Category.id_comp _))⟩, ?_⟩
  · ext i
    rw [comp_f,comp_f]
    exact square_idem _ _ _ (he ..) (hf ..) (by simp) (pf i)
  intro i j h
  have z : p.f i ≫ K.d i j = 0 := by
    by_cases w : i+1=j
    · subst j
      simp [pf,sub_comp,add_comp,hg _ _ h]
    · rw [K.shape _ _ w,comp_zero]
  rw [comp_f,Category.assoc,z,comp_zero]

variable [IsIdempotentComplete C]

/-- Simultaneously remove all split differentials and all absolutely exact terms.
We can choose the homotopy equivalence to be a retraction. -/
lemma exists_trim :
    ∃ (L : CochainComplex C ℤ) (e : HomotopyEquiv K L),
      e.inv ≫ e.hom = 𝟙 L ∧
      (∀ i j, HasGInv (K.d i j) → L.d i j = 0) ∧
      (∀ i, AbsoluteExactAt K i → IsZero (L.X i)) := by
  obtain ⟨P,hP,⟨h⟩,z⟩ := exists_idem K
  obtain ⟨L,i,p,w,w'⟩ := IsIdempotentComplete.idempotents_split K P hP
  let e : HomotopyEquiv K L :=
    ⟨p,i,(Homotopy.ofEq w').trans h, Homotopy.ofEq w⟩
  have a (n) : i.f n ≫ p.f n = 𝟙 _ := congrArg (fun f => f.f n) w
  have b (n) : i.f n ≫ P.f n = i.f n := by rw [← w',comp_f,← Category.assoc,a,Category.id_comp]
  have zero (n m) (h : HasGInv (K.d n m)) : L.d n m = 0 := by
    calc
      _ = i.f n ≫ K.d n m ≫ p.f m := by rw [← p.comm,← Category.assoc,a,Category.id_comp]
      _ = 0 := by rw [← b n,Category.assoc,← Category.assoc (P.f n),z _ _ h]; simp
  refine ⟨L,e,w,zero,fun n hn => ?_⟩
  obtain ⟨u,v,w⟩ := (hn.of_equiv e.symm).weak
  rw [IsZero.iff_id_eq_zero,w,zero _ _ hn.hasGInv_left,zero _ _ hn.hasGInv_right]
  simp

/-- Amplitude is detected termwise. -/
lemma amplitude_iff (s) : Amplitude K s ↔ ∀ i ∉ s, AbsoluteExactAt K i := by
  refine ⟨fun h _ hi => h.absoluteExactAt hi, fun h => ?_⟩
  obtain ⟨L,e,_,_,z⟩ := exists_trim K
  exact ⟨L,fun i hi => z i (h i hi),⟨e⟩⟩

namespace Amplitude

variable {K} {s t : Set ℤ}

lemma of_absoluteExactAt (h : ∀ i ∉ s, AbsoluteExactAt K i) : Amplitude K s :=
  (amplitude_iff ..).mpr h

lemma inter (hs : Amplitude K s) (ht : Amplitude K t) : Amplitude K (s ∩ t) := by
  refine .of_absoluteExactAt (fun i hi => ?_)
  by_cases h : i ∈ s
  · exact ht.absoluteExactAt (fun h' => hi ⟨h,h'⟩)
  · exact hs.absoluteExactAt h

variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

lemma of_map [F.Faithful] (hF : ReflectsGInv F)
    (h : Amplitude ((F.mapHomologicalComplex _).obj K) s) : Amplitude K s :=
  .of_absoluteExactAt fun _ hi => .of_map F hF (h.absoluteExactAt hi)

lemma of_map_below
    (hF : ∀ ⦃X Y⦄ (f : X ⟶ Y), IsSplitMono (F.map f) → IsSplitMono f)
    (hb : ∃ a, ∀ i < a, IsZero (K.X i))
    (hs : IsUpperSet s)
    (h : Amplitude ((F.mapHomologicalComplex _).obj K) s) : Amplitude K s :=
  .of_absoluteExactAt fun _ hi =>
    .of_map_below F hF hb fun _ hj => h.absoluteExactAt (mt (hs hj) hi)

lemma of_map_above
    (hF : ∀ ⦃X Y⦄ (f : X ⟶ Y), IsSplitEpi (F.map f) → IsSplitEpi f)
    (hb : ∃ a, ∀ i > a, IsZero (K.X i))
    (hs : IsLowerSet s)
    (h : Amplitude ((F.mapHomologicalComplex _).obj K) s) : Amplitude K s :=
  .of_absoluteExactAt fun _ hi =>
    .of_map_above F hF hb fun _ hj => h.absoluteExactAt (mt (hs hj) hi)

/-- Split reflection version for bounded complexes. -/
lemma of_map_interval
    (hm : ∀ ⦃X Y⦄ (f : X ⟶ Y), IsSplitMono (F.map f) → IsSplitMono f)
    (he : ∀ ⦃X Y⦄ (f : X ⟶ Y), IsSplitEpi (F.map f) → IsSplitEpi f)
    (hl : ∃ a, ∀ i < a, IsZero (K.X i))
    (hu : ∃ a, ∀ i > a, IsZero (K.X i))
    (hs : s.OrdConnected)
    (h : Amplitude ((F.mapHomologicalComplex _).obj K) s) : Amplitude K s := by
  refine .of_absoluteExactAt (fun i hi => ?_)
  by_cases w : ∀ j ≤ i, j ∉ s
  · exact .of_map_below F hm hl fun j hj => h.absoluteExactAt (w j hj)
  push Not at w
  obtain ⟨j,hj,hj'⟩ := w
  exact .of_map_above F he hu fun _ hk =>
    h.absoluteExactAt (fun hk' => hi (hs.out hj' hk' ⟨hj,hk⟩))

end Amplitude

omit [IsIdempotentComplete C] in
lemma contractible_iff_absoluteExactAt :
    Nonempty (Homotopy (𝟙 K) 0) ↔ ∀ i, AbsoluteExactAt K i := by
  constructor
  · rintro ⟨h⟩ i
    exact WeakNullAt.id_iff.mp (WeakNullAt.zero.homotopy h.symm)
  intro h
  obtain ⟨P,hP,⟨e⟩,z⟩ := exists_idem K
  have : P = 0 := by
    rw [← hP]
    ext i
    exact (h i).orthogonal (P.f i) (P.f i)
      (z _ _ (h i).hasGInv_right)
      (by rw [← P.comm]; exact z _ _ (h i).hasGInv_left)
  exact ⟨e.symm.trans (.ofEq this)⟩

omit [IsIdempotentComplete C] in
lemma Amplitude.contractible {K : CochainComplex C ℤ} (h : Amplitude K ∅) :
    Nonempty (Homotopy (𝟙 K) 0) :=
  (contractible_iff_absoluteExactAt K).mpr (fun i => h.absoluteExactAt (Set.notMem_empty i))

lemma amplitude_empty_iff : Amplitude K ∅ ↔ Nonempty (Homotopy (𝟙 K) 0) := by
  rw [amplitude_iff,contractible_iff_absoluteExactAt]
  simp

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer

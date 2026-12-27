module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestObj

/-!
# Reading flags in total-space coordinates

Suppose we have a finite ordered family of coordinates through which an object
embeds. Restrict the a-th coordinate to elements with all later coordinates zero.
An image computation for this restricted coordinate gives a filtration,
including the naturality in tests, twists, and chart variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space

section

variable {D : Type*} [Category* D] [Abelian D] {s : Type}

/-- A filtration with given list of subquotients (unordered). -/
inductive LayersOn (F : s → D) : Finset s → D → Prop where
  | empty {X} : IsZero X → LayersOn F ∅ X
  | step {J K : Finset s} {a : s} {X Y} (h : a ∉ J) (e : J.cons a h = K) (f : Y ⟶ X) (g : X ⟶ F a) :
      LayersOn F J Y → IsSES f g → LayersOn F K X

abbrev Layers [Fintype s] (F : s → D) : D → Prop := LayersOn F Finset.univ


theorem Layers.of_unique [Fintype s] [Subsingleton s] (a : s)
    {F : s → D} {X : D} (h : Layers F X) : Nonempty (X ≅ F a) := by
  have h0 {Y} (h : LayersOn F ∅ Y) : IsZero Y := by
    cases h with
    | empty h => exact h
    | step _ e => exact absurd e (by simp)
  unfold Layers at h
  generalize he : (Finset.univ : Finset s) = K at *
  cases h with
  | empty => exact False.elim (Finset.notMem_empty a (he ▸ Finset.mem_univ _))
  | @step J _ b _ Y hj e f g h s =>
    obtain rfl : a = b := Subsingleton.elim ..
    obtain rfl : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun z => Subsingleton.elim a z ▸ hj)
    have : IsIso g := by
      have := s.epi
      have : Mono g := s.toExactPair.mono_iff.mpr ((h0 h).eq_of_src ..)
      exact isIso_of_mono_of_epi _
    exact ⟨asIso g⟩

end


open BSD.P2

variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {P : Type*} [Category* P] [Preadditive P]
variable {F G H : T ⥤ C ⥤ Obj P}
variable {s : Type} {d e : T} {a : Cut T}

theorem testKer_asNat (g : Sat F G d) (r : TestAb P) :
    Exact (testNat (kernel.ι g.asNat) (Obj.eval r)) (testMap g (Obj.eval r)) := by
  rw [← testMap_ofNat, exact_testMap_iff]
  rintro t u _ h rfl i
  obtain rfl : t = u := by simpa using h
  rw [Sat.ofNat_app, show @homOfLE T _ t t _ = 𝟙 t from rfl,F.map_id,Category.comp_id]
  exact ((((ExactPair.kernel g.asNat).app t).app i).map (Obj.eval r))


theorem divide_surj (z : Sat G F d) (he : e+a.val=d)
    (hi : ∀ r, Injective ((test F (Obj.eval r)).shift a))
    (h : ∀ r, Set.range (testMap z (Obj.eval r)) = Set.range ((test F (Obj.eval r)).shift a)) :
    ∃ g : Sat G F e, Epi g.asNat ∧ ∀ r y, testMap g (Obj.eval r) y = 0 ↔
      testMap z (Obj.eval r) y = 0 := by
  have hg : TestDegree (fun r => (test F (Obj.eval r)).shift a) a :=
    ⟨fun r => degree_shift .., fun _ _ => (Map.map_shift ..).symm⟩
  subst d
  let g := ofTestMap _ (hg.lift hi (testDegree_map z) (fun r y =>
    show _ ∈ Set.range ((test F (Obj.eval r)).shift a) by rw [← h]; exact ⟨y,rfl⟩))
  have eq r y : (test F (Obj.eval r)).shift a (testMap g (Obj.eval r) y) =
      testMap z (Obj.eval r) y := by simp [g]
  have hs r : Surjective (testMap g (Obj.eval r)) := by
    intro x
    obtain ⟨y,hy⟩ := (Set.ext_iff.mp (h r) _).mpr ⟨x,rfl⟩
    exact ⟨y,hi r ((eq ..).trans hy)⟩
  exact ⟨g,(NatTrans.epi_iff_epi_app _).mpr (fun t =>
    (NatTrans.epi_iff_epi_app _).mpr fun i =>
      (epi_iff_eval _).mpr fun r =>
        (surjective_testMap_iff ..).mp (hs r) t _ rfl i),
    fun r y => by rw [← eq]; exact (map_eq_zero_iff _ (hi r)).symm⟩


variable [LinearOrder s] (δ : s → T)

private theorem layers_aux (J : Finset s) (z : s → Sat G F d)
    (hi : ∀ r y, (∀ b ∈ J, testMap (z b) (Obj.eval r) y = 0) → y = 0)
    (ht : ∀ a ∈ J, ∃ q : Cut T, δ a + q.val = d ∧
      (∀ r, Injective ((test F (Obj.eval r)).shift q)) ∧
      ∀ r x,
        (∃ y, testMap (z a) (Obj.eval r) y = x ∧
          ∀ b ∈ J, a < b → testMap (z b) (Obj.eval r) y = 0) ↔
        x ∈ Set.range ((test F (Obj.eval r)).shift q)) :
    LayersOn (fun b => Sat.translate (δ b) ⋙ F) J G := by
  induction J using Finset.induction_on_max generalizing G with
  | empty =>
    exact .empty ((IsZero.iff_id_eq_zero G).mpr (testNat_ext fun r => by
      rw [testNat_id,testNat_zero]
      exact Map.ext fun y => hi r y (by simp)))
  | insert a J hj ih =>
    have ha := Finset.mem_insert_self a J
    obtain ⟨q,he,hq,ha'⟩ := ht a ha
    obtain ⟨g,hg,zker⟩ := divide_surj (z a) he hq (fun r => Set.ext fun x => by
      rw [← ha']
      exact exists_congr fun y => (and_iff_left (by
        intro b hb h
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact absurd h (lt_irrefl _)
        · exact absurd h (hj b hb).not_gt)).symm)
    have ne : a ∉ J := fun h => (lt_irrefl a) (hj a h)

    let f := kernel.ι g.asNat
    have ex r : Exact (testNat f (Obj.eval r)) (testMap (z a) (Obj.eval r)) :=
      fun y => (zker r y).symm.trans (testKer_asNat g r y)
    refine .step ne (Finset.cons_eq_insert ..) f g.asNat
      (ih (fun b => (z b).prepend f) ?_ ?_) (.kernel _)
    · intro r y hy
      apply injective_testNat f (Obj.eval r)
      rw [map_zero]
      apply hi
      intro b hb
      rcases Finset.mem_insert.mp hb with e | hb
      · rw [e]
        exact (ex r _).mpr ⟨_,rfl⟩
      · rw [← Map.comp_apply, ← testMap_prepend]
        exact hy b hb
    · intro b hb
      obtain ⟨q',he',hq',ht'⟩ := ht b (Finset.mem_insert_of_mem hb)
      refine ⟨q',he',hq',fun r x => ?_⟩
      rw [← ht']
      simp only [testMap_prepend,Map.comp_apply]
      constructor
      · rintro ⟨y,h,hy⟩
        refine ⟨_,h,fun c hc => ?_⟩
        rcases Finset.mem_insert.mp hc with e | hc
        · rw [e]
          exact fun _ => (ex r _).mpr ⟨y,rfl⟩
        · exact hy c hc
      · rintro ⟨y,h,hy⟩
        obtain ⟨y,rfl⟩ := (ex r y).mp (hy a ha (hj b hb))
        exact ⟨y,h,fun c hc => hy c (Finset.mem_insert_of_mem hc)⟩


open scoped ZeroObject
/-- A total-space coordinate criterion for a filtration of translates. -/
theorem layers_of_column [Fintype s] (z : s → Sat G F d)
    (hi : ∀ r y, (∀ b, testMap (z b) (Obj.eval r) y = 0) → y = 0)
    (ht : ∀ r a, ∃ q : Cut T, δ a + q.val = d ∧
      Injective ((test F (Obj.eval r)).shift q) ∧
      ∀ x, (∃ y, testMap (z a) (Obj.eval r) y = x ∧
        ∀ b, a < b → testMap (z b) (Obj.eval r) y = 0) ↔
        x ∈ Set.range ((test F (Obj.eval r)).shift q)) :
    Layers (fun b => Sat.translate (δ b) ⋙ F) G := by
  apply layers_aux δ _ z (by simpa)
  simp only [Finset.mem_univ,true_implies]
  intro a
  choose q he hq hd using fun r => ht r a
  have e r : q 0 = q r := Subtype.ext (add_left_cancel ((he 0).trans (he r).symm))
  exact ⟨q 0,he 0,fun r => e r ▸ hq r, fun r => e r ▸ hd r⟩

end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer

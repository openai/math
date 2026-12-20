module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedBasic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Defs

/-!
# Mixed domains as pencil domains
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.mixedDom
open Pen

variable {m u n v : Finset ℕ} {t s : HMat ℕ}

theorem domain (m u) (t) : Domain (m ∪ u) (mixedDom m u t) where
  width h := h.1
  upper := upper
  lower := lower

theorem cofinal (m u) (t) : Cofinal (m ∪ u) (mixedDom m u t) := by
  intro A hA
  obtain ⟨_, h, hle⟩ := ((eventually_diagId m u t).and (eventually_le_diagId hA.on)).exists
  exact ⟨_, h, h.1, hle⟩

theorem empty_left (u) (t) : mixedDom ∅ u t = Pen.all u :=
  Set.ext fun _ => mem_empty_left

theorem empty_right_zero (m) : mixedDom m ∅ 0 = pdDom m := by
  refine Set.ext fun _ => ?_
  rw [mem_empty_right, sub_zero, mem_pdDom]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.width,h.pd⟩⟩

theorem hull_eq {D : Set (HMat ℕ)} (h : D ⊆ mixedDom m u t)
    (hlo : ∀ A ∈ mixedDom m u t, ∃ B ∈ D, B ≤ A) :
    hull (m ∪ u) D = mixedDom m u t :=
  Set.Subset.antisymm
    (fun _ ⟨ha,_,hb,hle⟩ => upper (h hb) ha hle)
    (fun _ ha => ⟨ha.1,hlo _ ha⟩)

theorem hull_eq_of_tail {D : Set (HMat ℕ)} (h : D ⊆ mixedDom m u t)
    (ht : t.On (m ∪ u))
    (hlo : ∀ q r : ℚ, 0 < q → 0 < r → t + q • HMat.diagId m - r • HMat.diagId u ∈ D) :
    hull (m ∪ u) D = mixedDom m u t := by
  refine hull_eq h fun A ha => ?_
  obtain ⟨_,_,hq,hr,hle⟩ := exists_tail_minus_le ha ht
  exact ⟨_,hlo _ _ hq hr,hle⟩

theorem product (hd : Disjoint (m ∪ u) (n ∪ v))
    (hmu : Disjoint m u) (hnv : Disjoint n v)
    (ht : t.Width (m ∪ u)) (hs : s.Width (n ∪ v)) :
    hull ((m ∪ u) ∪ (n ∪ v)) (boxDom (mixedDom m u t) (mixedDom n v s)) =
      mixedDom (m ∪ n) (u ∪ v) (t+s) := by
  rw [Finset.union_union_union_comm]
  apply hull_eq
  · rintro _ ⟨_,ha,_,hb,rfl⟩
    exact add_union hd ht.on hs.on ha hb
  · intro A ha
    obtain ⟨_,hb,_,hc,hle⟩ := exists_add_union_le hd hmu hnv ht hs ha
    exact ⟨_,mem_boxDom hb hc,hle⟩

theorem product_all (hd : Disjoint (m ∪ u) v) (hmu : Disjoint m u)
    (ht : t.Width (m ∪ u)) :
    hull ((m ∪ u) ∪ v) (boxDom (mixedDom m u t) (Pen.all v)) =
      mixedDom m (u ∪ v) t := by
  simpa only [Finset.empty_union, Finset.union_empty, add_zero, empty_left] using
    product (n := ∅) (v := v) (by simpa using hd) hmu (by simp) ht HMat.Width.zero

theorem product_pd (hd : Disjoint (m ∪ u) n) (hmu : Disjoint m u)
    (ht : t.Width (m ∪ u)) :
    hull ((m ∪ u) ∪ n) (boxDom (mixedDom m u t) (pdDom n)) =
      mixedDom (m ∪ n) u t := by
  simpa only [Finset.union_empty, add_zero, empty_right_zero] using
    product (n := n) (v := ∅) (by simpa using hd) hmu (by simp) ht HMat.Width.zero

theorem product_pd_all (hd : Disjoint m u) :
    hull (m ∪ u) (boxDom (pdDom m) (Pen.all u)) = mixedDom m u 0 := by
  simpa only [Finset.union_empty, Finset.empty_union, empty_right_zero] using
    product_all (m := m) (u := ∅) (v := u) (by simpa) (by simp) HMat.Width.zero

section Slice

variable {T : Tower} {C : Sheet} {F : Pen T C}

theorem slice_free (h : F.dom = mixedDom m u t)
    (hd : Disjoint m u) {A} (ha : A ∈ mixedDom m u t) :
    (F.slice u A).dom = Pen.all u := by
  refine Set.ext fun B => ?_
  change _ ∧ B + A ∈ F.dom ↔ _
  rw [h, add_comm]
  exact ⟨fun hh => hh.1,fun hb => ⟨hb,add_free ha hd hb⟩⟩

theorem slice_product (h : F.dom = mixedDom (m ∪ n) (u ∪ v) (t+s))
    (hd : Disjoint (m ∪ u) (n ∪ v))
    (ht : t.On (m ∪ u)) (hs : s.On (n ∪ v))
    {B} (hb : B ∈ mixedDom n v s) :
    (F.slice (m ∪ u) B).dom = mixedDom m u t := by
  refine Set.ext fun A => ?_
  change _ ∧ A + B ∈ F.dom ↔ _
  rw [h]
  exact ⟨fun hh => ((add_union_iff hd ht hs hh.1.on hb.1.on).mp hh.2).1,
    fun ha => ⟨ha.1,add_union hd ht hs ha hb⟩⟩

theorem slice_fewer_free (h : F.dom = mixedDom m u t)
    (hv : v ⊆ u)
    {B} (hb : B.Width (m ∪ u)) (hz : B.onSet m = 0) :
    (F.slice (m ∪ v) B).dom = mixedDom m v t := by
  refine Set.ext fun A => ?_
  change _ ∧ A + B ∈ F.dom ↔ _
  rw [h, twist_iff hb hz]
  exact ⟨fun hh => ⟨hh.1,hh.2.2⟩,fun ha => ⟨ha.1,mono_free hv ha⟩⟩

end Slice
end OAI.NumberTheory.BSD.RADCOM.mixedDom

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Fresh

/-! Local prescriptions extend to tag-preserving permutations. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cardinal

variable {I : Type}

/-- Extend a prescribed matching between families of copies. -/
private theorem copy_match (hi : #I ≤ 𝔠) {u v : I → Copy}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ g : Equiv.Perm Copy, ∀ i, g (u i) = v i := by
  classical
  have := copy_infinite
  let e := (Equiv.ofInjective u hu).symm.trans (Equiv.ofInjective v hv)
  obtain ⟨c⟩ := Cardinal.eq.mp (mk_compl_eq_mk_compl_infinite (s := Set.range u) (t := Set.range v)
    ((mk_range_le.trans hi).trans_lt continuum_lt_copy)
    ((mk_range_le.trans hi).trans_lt continuum_lt_copy))
  obtain ⟨g, hg⟩ := (Equiv.Set.compl e).symm c
  exact ⟨g, fun i => by simpa [e] using hg (Equiv.ofInjective u hu i)⟩

theorem exists_sym (hi : #I ≤ 𝔠) {u v : I → Wire}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (htag : ∀ i, (v i).tag = (u i).tag) :
    ∃ g : Sym, ∀ i, g • u i = v i := by
  have exists_perm (t : Tag) :
      ∃ g : Equiv.Perm Copy, ∀ i, (u i).tag = t → g (u i).copy = (v i).copy := by
    let J := {i // (u i).tag = t}
    have hu' : Function.Injective (fun i : J => (u i).copy) := fun i j h =>
      Subtype.ext (hu (Wire.ext (i.property.trans j.property.symm) h))
    have hv' : Function.Injective (fun i : J => (v i).copy) := fun i j h =>
      Subtype.ext (hv (Wire.ext (by rw [htag, htag, i.property, j.property]) h))
    obtain ⟨g,hg⟩ := copy_match ((mk_subtype_le _).trans hi) hu' hv'
    exact ⟨g, fun i hi' => hg ⟨i, hi'⟩⟩
  choose g hg using exists_perm
  exact ⟨g, fun i => Wire.ext (htag i).symm (hg _ i rfl)⟩

namespace Local

variable {s t : Set Wire}

theorem extend (hs : Local s) (f : s → Wire) (hinj : Function.Injective f)
    (htag : ∀ i, (f i).tag = (i : Wire).tag) :
    ∃ g : Sym, ∀ i : s, g • (i : Wire) = f i :=
  exists_sym hs.mk_le Subtype.val_injective hinj htag

theorem extendOn (hs : Local s) (f : Wire → Wire) (hinj : Set.InjOn f s)
    (htag : ∀ w ∈ s, (f w).tag = w.tag) :
    ∃ g : Sym, ∀ w ∈ s, g • w = f w := by
  obtain ⟨g,h⟩ := hs.extend (fun i => f i)
    (fun i j e => Subtype.ext (hinj i.property j.property e))
    (fun i => htag i i.property)
  exact ⟨g, fun w hw => h ⟨w,hw⟩⟩

theorem extend_fix (hs : Local s) (ht : Local t)
    (f : s → Wire) (hinj : Function.Injective f)
    (htag : ∀ i, (f i).tag = (i : Wire).tag)
    (dst : Disjoint s t) (df : ∀ i, f i ∉ t) :
    ∃ g : Sym, (∀ i : s, g • (i : Wire) = f i) ∧ (∀ w ∈ t, g • w = w) := by
  classical
  let j := fun w => if h : w ∈ s then f ⟨w,h⟩ else w
  have inj : Set.InjOn j (s ∪ t) := by
    rintro x (hx|hx) y (hy|hy) h
    · rw [show j x = f ⟨x,hx⟩ from dite_eq_left hx, show j y = f ⟨y,hy⟩ from dite_eq_left hy] at h
      exact congrArg Subtype.val (hinj h)
    · simp only [j, dite_eq_left hx, dite_eq_right (Set.disjoint_left.mp dst.symm hy)] at h
      exact (df ⟨x,hx⟩ (h.symm ▸ hy)).elim
    · simp only [j, dite_eq_left hy, dite_eq_right (Set.disjoint_left.mp dst.symm hx)] at h
      exact (df ⟨y,hy⟩ (h ▸ hx)).elim
    · simpa only [j, dite_eq_right (Set.disjoint_left.mp dst.symm hx),
        dite_eq_right (Set.disjoint_left.mp dst.symm hy)] using h
  obtain ⟨g,h⟩ := (hs.union ht).extendOn j inj (by intro x _; unfold j; split; exact htag _; rfl)
  exact ⟨g, fun i => (h i (.inl i.property)).trans (dite_eq_left i.property),
    fun w hw => (h w (.inr hw)).trans (dite_eq_right (Set.disjoint_left.mp dst.symm hw))⟩

open scoped Pointwise

/-- Relocate s away from t fixing u, possible when no triple intersection. -/
theorem relocate_fix (hs : Local s) (ht : Local t) {u} (hu : Local u)
    (hd : Disjoint (s ∩ t) u) :
    ∃ g : Sym, Disjoint (g • s) t ∧ (∀ w ∈ u, g • w = w) := by
  obtain ⟨f, hinj, htag, hf⟩ := (ht.union hu).exists_fresh
    ((hs.sdiff u).mk_le.trans continuum_lt_copy.le) (fun i => (i : Wire).tag)
  obtain ⟨g,hg,h⟩ := (hs.sdiff u).extend_fix hu f hinj htag
    (Set.disjoint_left.mpr fun _ hw => hw.2)
    (fun i hi => hf i (.inr hi))
  refine ⟨g, Set.disjoint_left.mpr ?_, h⟩
  rintro _ ⟨w, hw, rfl⟩ hwt
  by_cases hwu : w ∈ u
  · exact Set.disjoint_left.mp hd ⟨hw, h w hwu ▸ hwt⟩ hwu
  · exact hf ⟨w,hw,hwu⟩ (.inl ((hg ⟨w,hw,hwu⟩) ▸ hwt))

theorem relocate (hs : Local s) (ht : Local t) :
    ∃ g : Sym, Disjoint (g • s) t :=
  (hs.relocate_fix ht .empty (by simp)).imp fun _ h => h.1

end Local
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

module

public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Defs

/-!
# Moving independent copies

A witness with finite external support may be displaced into any
infinite slot set; even while fixing any finite core already there.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Crash

variable {A B C : Set ℕ} {s t : Finset ℕ} {π : Equiv.Perm ℕ} {c d : Load}

lemma zone_mono : Monotone zone := fun _ _ h _ => h (a := _)

lemma zone_union (A B) : zone (A ∪ B) = zone A ∪ zone B := rfl

lemma zone_disj (h : Disjoint A B) : Disjoint (zone A) (zone B) :=
  Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp h hi hj

lemma fresh_mono : Monotone fresh := fun _ _ h _ hx => ⟨h hx.1, hx.2⟩

lemma fresh_sub (A) : fresh A ⊆ zone A := fun _ hx => hx.1

@[simp] lemma zone_image (π : Equiv.Perm ℕ) (A) : relabel π '' zone A = zone (π '' A) := by
  rw [Equiv.image_eq_preimage_symm, Equiv.image_eq_preimage_symm]
  ext
  simp [zone, relabel]

@[simp] lemma fresh_image (π : Equiv.Perm ℕ) (A) : relabel π '' fresh A = fresh (π '' A) := by
  rw [Equiv.image_eq_preimage_symm, Equiv.image_eq_preimage_symm]
  ext
  simp [fresh, relabel]

lemma Swap.invol (hp : Swap π) (i) : π (π i) = i := hp.2 i

lemma Swap.symm (hp : Swap π) : π.symm = π :=
  Equiv.ext fun i => π.injective ((π.apply_symm_apply i).trans (hp.invol i).symm)

lemma Swap.perm_perm (hp : Swap π) (c : Load) : (c.perm π).perm π = c := by
  ext; simp [hp.symm, hp.invol]

lemma Swap.perm_eq (hp : Swap π) (hf : ∀ i ∈ c.s, π i = i) : c.perm π = c := by
  ext i
  rw [Load.perm_w, hp.symm]
  by_cases hi : i ∈ c.s
  · rw [hf i hi]
  rw [c.null hi]
  apply c.null
  intro hi'
  have e := hf _ hi'
  rw [hp.invol] at e
  exact hi (e.symm ▸ hi')

namespace Load

lemma apply_mem_perm (c : Load) (π : Equiv.Perm ℕ) (i) : π i ∈ (c.perm π).s ↔ i ∈ c.s :=
  by rw [mem, mem, perm_w, Equiv.symm_apply_apply]

lemma mem_perm (c : Load) (π : Equiv.Perm ℕ) (i) : i ∈ (c.perm π).s ↔ π.symm i ∈ c.s :=
  by rw [mem, mem, perm_w]

lemma Sub.perm (h : c.Sub d) (π) : (c.perm π).Sub (d.perm π) where
  subset _ hj := (mem_perm ..).mpr (h.subset ((mem_perm ..).mp hj))
  eq hj := h.eq ((mem_perm ..).mp hj)

lemma nonempty_of_pos (h : 0 < c.v) : c.s.Nonempty := by
  contrapose! h
  simp [v,h]

lemma Sub.scale (h : c.Sub d) {t : ℝ} (ht : 0 < t) : (c.scale t).Sub (d.scale t) where
  subset := h.subset
  eq hj := by rw [scale_w _ ht, scale_w _ ht, h.eq hj]

lemma scale_inv (c : Load) {t : ℝ} (ht : 0 < t) : (c.scale t).scale t⁻¹ = c := by
  ext
  rw [scale_w _ (inv_pos.mpr ht), scale_w _ ht, inv_mul_cancel_left₀ ht.ne']

lemma inv_scale (c : Load) {t : ℝ} (ht : 0 < t) : (c.scale t⁻¹).scale t = c := by
  simpa using scale_inv c (inv_pos.mpr ht)

end Load

/-! ## Infinite zones -/

lemma infinite_parts (h : A.Infinite) :
    ∃ f : ℕ → Set ℕ, (∀ i, (f i).Infinite) ∧ (∀ i, f i ⊆ A) ∧ Pairwise (Function.onFun Disjoint f) := by
  let e : ℕ → ℕ := fun n => h.natEmbedding _ n
  have he : Function.Injective e :=
    Subtype.val_injective.comp (h.natEmbedding _).injective
  refine ⟨fun i => Set.range (fun n => e (Nat.pair i n)), fun i =>
    Set.infinite_range_of_injective (fun _ _ heq => (Nat.pair_eq_pair.mp (he heq)).2),
    fun i _ ⟨n,hn⟩ => hn ▸ (h.natEmbedding _ (Nat.pair i n)).property, ?_⟩
  intro i j hij
  exact Set.disjoint_left.mpr fun _ ⟨_,hn⟩ ⟨_,hm⟩ =>
    hij (Nat.pair_eq_pair.mp (he (hn.trans hm.symm))).1

lemma disjoint_enlarge (hd : Disjoint A B) (ha : A.Finite) (hb : B.Finite) :
    ∃ U V : Set ℕ, A ⊆ U ∧ B ⊆ V ∧ U.Infinite ∧ V.Infinite ∧ Disjoint U V := by
  obtain ⟨f,fi,fs,fd⟩ := infinite_parts (ha.union hb).infinite_compl
  refine ⟨A ∪ f 0,B ∪ f 1, Set.subset_union_left, Set.subset_union_left,
    (fi _).mono Set.subset_union_right, (fi _).mono Set.subset_union_right, ?_⟩
  rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  exact ⟨⟨hd, Set.disjoint_left.mpr fun _ hi hj => fs _ hj (Or.inl hi)⟩,
    Set.disjoint_left.mpr (fun _ hi hj => fs _ hi (Or.inr hj)), fd zero_ne_one⟩

/-- Relocate A into B while fixing a protected core already in B. -/
lemma swap_image_fix (ha : A.Finite) (hb : B.Infinite) (hc : C.Finite) (hcb : C ⊆ B) :
    ∃ π : Equiv.Perm ℕ, Swap π ∧ π '' A ⊆ B ∧ ∀ i ∈ C, π i = i := by
  classical
  let e : ℕ ↪ ℕ := (Set.Infinite.natEmbedding _ (hb.sdiff (ha.union hc))).trans
    (Function.Embedding.subtype _)
  have he (i) : e i ∈ B \ (A ∪ C) :=
    ((hb.sdiff (ha.union hc)).natEmbedding _ i).property
  let X := A \ C
  have hx : X.Finite := ha.sdiff
  let p (i : ℕ) := if i ∈ X then e i else if i ∈ e '' X then Function.invFun e i else i
  have l {i} (hi : i ∈ X) : p i = e i := ite_eq_left hi
  have r {i} (hi : i ∈ X) : p (e i) = i := by
    have hn : e i ∉ X := fun h => (he _).2 (Or.inl h.1)
    simp only [p,ite_eq_right hn,ite_eq_left (Set.mem_image_of_mem e hi)]
    exact Function.leftInverse_invFun e.injective i
  have f {i} (hi : i ∉ X ∪ e '' X) : p i = i :=
    (ite_eq_right (mt Or.inl hi)).trans (ite_eq_right (mt Or.inr hi))
  have h : Function.Involutive p := by
    intro i
    by_cases hi : i ∈ X ∪ e '' X
    · rcases hi with hi|⟨j,hj,rfl⟩
      · rw [l hi, r hi]
      · rw [r hj, l hj]
    rw [f hi, f hi]
  have fix (i) (hi : i ∈ C) : p i = i := f (by
    rintro (hi'|⟨j,-,rfl⟩)
    · exact hi'.2 hi
    exact (he j).2 (Or.inr hi))
  refine ⟨h.toPerm _, ⟨(hx.union (hx.image e)).subset (fun _ hi =>
    by_contra fun hn => hi (f hn)), h⟩, ?_, fix⟩
  rintro _ ⟨i,hi,rfl⟩
  change p i ∈ B
  by_cases hc : i ∈ C
  · rw [fix i hc]
    exact hcb hc
  rw [l ⟨hi,hc⟩]
  exact (he _).1

lemma swap_image (ha : A.Finite) (hb : B.Infinite) :
    ∃ π : Equiv.Perm ℕ, Swap π ∧ π '' A ⊆ B := by
  obtain ⟨π,h,k,_⟩ := swap_image_fix ha hb Set.finite_empty (Set.empty_subset _)
  exact ⟨π,h,k⟩

/-- Split the active set into s, t; swap just t with its independent copy. -/
lemma Swap.restrict (hp : Swap π) (hd : Disjoint c.s (c.perm π).s)
    (hu : c.s = s ∪ t) (hst : Disjoint s t) :
    ∃ ρ : Equiv.Perm ℕ, Swap ρ ∧
      (c + c.perm π).perm ρ = c + c.perm π ∧
      c.s.map ρ.toEmbedding = s ∪ t.map π.toEmbedding := by
  let p (i) := if i ∈ t ∨ π i ∈ t then π i else i
  have h : Function.Involutive p := by
    intro i
    by_cases hi : i ∈ t ∨ π i ∈ t
    · rw [show p i = π i from ite_eq_left hi]
      unfold p
      rw [hp.invol, ite_eq_left hi.symm]
    simp [p, hi]
  have hp' : Swap (h.toPerm _) := ⟨hp.1.subset (fun i hi e => by
    apply hi
    change p i = i
    simp [p,e]), h⟩
  refine ⟨_,hp',?_,?_⟩
  · ext i
    rw [Load.perm_w, hp'.symm]
    change (c + _).w (p i) = _
    unfold p
    split
    · simp [hp.symm, hp.invol, add_comm]
    rfl
  · rw [hu, Finset.map_union]
    congr 1
    · have ps (i) (hi : i ∈ s) : p i = i := by
        have hic : i ∈ c.s := hu.symm ▸ Finset.mem_union_left t hi
        refine ite_eq_right (not_or.mpr ⟨Finset.disjoint_left.mp hst hi, fun hj =>
          Finset.disjoint_left.mp hd ?_ ((Load.apply_mem_perm ..).mpr hic)⟩)
        exact hu.symm ▸ Finset.mem_union_right s hj
      ext i
      rw [Finset.mem_map]
      exact ⟨fun ⟨_,hj,he⟩ => ((ps _ hj).symm.trans he) ▸ hj, fun hi => ⟨_,hi,ps _ hi⟩⟩
    rw [Finset.map_eq_image,Finset.map_eq_image]
    exact Finset.image_congr (fun _ hi => ite_eq_left (Or.inl hi))

end OAI.NumberTheory.BSD.RADCOM.C14.Crash

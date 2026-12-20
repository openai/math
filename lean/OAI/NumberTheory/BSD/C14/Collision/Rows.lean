module

public import OAI.NumberTheory.BSD.C14.Collision.Spec

/-!
# Rows of words

Allocate countably many independent copies of the words, and the same
for the auxiliary registers of the comparison. All inside the available
palette. Permutations of rows permute their contents consistently.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

namespace OAI.NumberTheory.BSD.C14.Collision

universe v

variable {σ : Type v} {K : Bank σ} {p : Param} {R : Type} [Fintype R] {m : ℕ}

namespace Problem

variable (D : Problem K p R m)

abbrev Cell := ℕ × Bool × ℕ

def forbidden : Finset ℕ := D.avoid.image Addr.index

opaque label : Cell ≃ {n // n ∉ D.forbidden} := by
  haveI : Infinite {n // n ∉ D.forbidden} :=
    D.forbidden.finite_toSet.infinite_compl.to_subtype
  letI := Denumerable.ofEncodableOfInfinite Cell
  letI := Denumerable.ofEncodableOfInfinite {n // n ∉ D.forbidden}
  exact (Denumerable.eqv Cell).trans (Denumerable.eqv _).symm

def lookup (n : ℕ) : Cell :=
  if h : n ∉ D.forbidden then D.label.symm ⟨n,h⟩ else (0,false,0)

lemma lookup_label (c : Cell) : D.lookup (D.label c) = c :=
  (dite_eq_left (D.label c).property).trans (D.label.symm_apply_apply _)

def row (v : Addr σ) : ℕ := (D.lookup v.index).1

/-- Patch with main and auxiliary registers in rows I and fresh
registers in rows J. -/
def patch (I J : Set ℕ) : Set (Addr σ) :=
  {v | v.index ∉ D.forbidden ∧ D.row v ∈ (if (D.lookup v.index).2.1 then J else I)}

variable {I J I' J' : Set ℕ}

lemma patch_mono (l : I ⊆ I') (r : J ⊆ J') : D.patch I J ⊆ D.patch I' J' := by
  rintro v ⟨hv,h⟩
  refine ⟨hv,?_⟩
  cases e : (D.lookup v.index).2.1
  · exact l (by simpa [e] using h)
  · exact r (by simpa [e] using h)

lemma patch_disj (l : Disjoint I I') (r : Disjoint J J') :
    Disjoint (D.patch I J) (D.patch I' J') := by
  apply Set.disjoint_left.mpr
  rintro v ⟨-,h⟩ ⟨-,h'⟩
  cases e : (D.lookup v.index).2.1 <;> simp [e] at h h'
  · exact Set.disjoint_left.mp l h h'
  · exact Set.disjoint_left.mp r h h'

lemma patch_cross (I J) : Disjoint (D.patch I ∅) (D.patch ∅ J) :=
  D.patch_disj (by simp) (by simp)

lemma patch_avoid (I J) : Disjoint (D.patch I J) D.avoid :=
  Set.disjoint_left.mpr fun _ h k => h.1 (Finset.mem_image_of_mem _ k)

lemma patch_row (I) : Set.MapsTo D.row (D.patch I I) I :=
  fun _ h => by simpa using h.2

def stream (a : ℕ) (b : Bool) : ℕ ↪ ℕ :=
  ⟨fun n => D.label (a,b,n), fun _ _ h =>
    congrArg (fun c : Cell => c.2.2) (D.label.injective (Subtype.ext h))⟩

def x (a : ℕ) : Reg p.Box :=
  (Classical.choice D.x_exists).rename (D.stream a false)

def z (a : ℕ) : Reg (Fin m) :=
  (Classical.choice D.z_exists).rename (D.stream a true)

def slotIndex (a : ℕ) : ℕ := D.stream a false 0

set_option backward.isDefEq.respectTransparency false in
lemma patch_stream {a : ℕ} {b : Bool} (ha : a ∈ (if b then J else I))
    (color n) : (⟨color, D.stream a b n⟩ : Addr σ) ∈ D.patch I J := by
  refine ⟨(D.label _).property, ?_⟩
  simpa [row,stream,lookup_label] using ha

variable {a : ℕ}

lemma slot_patch (ha : a ∈ I) (s : σ) : .slot s (D.slotIndex a) ∈ D.patch I J :=
  D.patch_stream (b := false) ha _ _

lemma slot_avoid (a) (s : σ) : .slot s (D.slotIndex a) ∉ D.avoid :=
  Set.disjoint_left.mp (D.patch_avoid Set.univ ∅) (D.slot_patch (Set.mem_univ a) s)

/-- Window of all the words. -/
def win (A B : Finset ℕ) : Finset ℕ :=
  (A.biUnion fun a => (D.x a).bits) ∪ (B.biUnion fun a => (D.z a).bits)

variable {A B A' B' : Finset ℕ}

lemma x_win (ha : a ∈ A) (B) : (D.x a).bits ⊆ D.win A B :=
  fun _ h => Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨a,ha,h⟩))

lemma z_win (ha : a ∈ B) (A) : (D.z a).bits ⊆ D.win A B :=
  fun _ h => Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨a,ha,h⟩))

@[simp] lemma win_empty : D.win ∅ ∅ = ∅ := by simp [win]

@[simp] lemma win_x : D.win {a} ∅ = (D.x a).bits := by simp [win]

@[simp] lemma win_z : D.win ∅ {a} = (D.z a).bits := by simp [win]

@[simp] lemma win_one : D.win {a} {a} = (D.x a).bits ∪ (D.z a).bits := by simp [win]

lemma win_mono (l : A ⊆ A') (r : B ⊆ B') : D.win A B ⊆ D.win A' B' := by
  unfold win
  gcongr

lemma win_patch (l : ↑A ⊆ I) (r : ↑B ⊆ J) :
    ↑(bits (σ := σ) (D.win A B)) ⊆ D.patch I J := by
  intro v hv
  obtain ⟨n,h,rfl⟩ := mem_bits.mp hv
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨a,ha,hn⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,-,rfl⟩ := Finset.mem_map.mp hn
    exact D.patch_stream (b := false) (l ha) _ _
  · obtain ⟨a,ha,hn⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,-,rfl⟩ := Finset.mem_map.mp hn
    exact D.patch_stream (b := true) (r ha) _ _

lemma win_vs_patch (l : Disjoint ↑A I) (r : Disjoint ↑B J) :
    Disjoint (↑(bits (σ := σ) (D.win A B)) : Set (Addr σ)) (D.patch I J) :=
  (D.patch_disj l r).mono_left (D.win_patch (by rfl) (by rfl))

lemma win_disj (l : Disjoint A A') (r : Disjoint B B') :
    Disjoint (D.win A B) (D.win A' B') :=
  disjoint_bits.mp (Finset.disjoint_coe.mp
    ((D.win_vs_patch (Finset.disjoint_coe.mpr l) (Finset.disjoint_coe.mpr r)).mono_right
      (D.win_patch (by rfl) (by rfl))))

lemma x_z (a b) : Disjoint (D.x a).bits (D.z b).bits := by
  rw [← D.win_x, ← D.win_z]
  exact D.win_disj (by simp) (by simp)

lemma win_avoid (A B) : Disjoint (bits (D.win A B)) D.avoid :=
  Finset.disjoint_coe.mp ((D.patch_avoid A B).mono_left (D.win_patch (by rfl) (by rfl)))

/-! ## Row permutations -/

open Equiv

def rowPerm (π : Perm ℕ) : Rename σ :=
  ⟨fun _ => Perm.extendDomain (Equiv.prodCongr π (Equiv.refl _)) D.label⟩

lemma rowPerm_avoid (π) : ∀ v ∈ D.avoid, D.rowPerm π v = v := by
  intro v hv
  have h : v.index ∈ D.forbidden := Finset.mem_image_of_mem _ hv
  exact Addr.ext rfl (Perm.extendDomain_apply_not_subtype _ D.label (not_not.mpr h))

lemma rowPerm_stream (π a b n) :
    (D.rowPerm π).bit (D.stream a b n) = D.stream (π a) b n :=
  Perm.extendDomain_apply_image ..

lemma rowPerm_symm (π) : D.rowPerm (Equiv.symm π) = (D.rowPerm π)⁻¹ := by
  ext v
  · rfl
  exact congrArg (fun e : Perm ℕ => e v.index) (Perm.extendDomain_symm (Equiv.prodCongr π (Equiv.refl _)) D.label).symm

lemma rename_x (π a) :
    (D.x a).rename (D.rowPerm π).bit.toEmbedding = D.x (π a) := by
  ext w : 1
  simp only [x,Reg.rename_apply]
  apply congrArg _
  ext n
  exact congrArg w (D.rowPerm_stream π a _ n)

lemma rename_z (π a) :
    (D.z a).rename (D.rowPerm π).bit.toEmbedding = D.z (π a) := by
  ext w : 1
  simp only [z,Reg.rename_apply]
  apply congrArg _
  ext n
  exact congrArg w (D.rowPerm_stream π a _ n)

lemma rowPerm_patch {π : Perm ℕ} (l : Set.MapsTo π I I') (r : Set.MapsTo π J J') :
    Set.MapsTo (D.rowPerm π) (D.patch I J) (D.patch I' J') := by
  rintro ⟨color,n⟩ ⟨hn,ha⟩
  obtain ⟨⟨a,b,k⟩, h⟩ := D.label.surjective ⟨n, hn⟩
  have hn' : (D.label (a,b,k)).val = n := congrArg Subtype.val h
  subst n
  have ha' : a ∈ (if b then J else I) := by simpa [row,lookup_label] using ha
  change (⟨color, (D.rowPerm π).bit (D.stream a b k)⟩ : Addr σ) ∈ _
  rw [D.rowPerm_stream]
  refine D.patch_stream ?_ color _
  cases b
  · exact l ha'
  · exact r ha'

end Problem

/-! ## Flags on finitely many addresses -/

def FinOver (K : Bank σ) (S : Set (Addr σ)) (x : K.X) : Prop :=
  ∃ s : Finset (Addr σ), ↑s ⊆ S ∧ K.On s x

variable {S T : Set (Addr σ)} {x y : K.X}

lemma FinOver.over (h : FinOver K S x) : K.Over S x := by
  obtain ⟨_,hs,hx⟩ := h
  exact hx.over.mono hs

lemma FinOver.mono (h : FinOver K S x) (k : S ⊆ T) : FinOver K T x := by
  obtain ⟨_,hs,hx⟩ := h
  exact ⟨_,hs.trans k,hx⟩

lemma FinOver.dil (h : FinOver K S x) (t : ℝ) : FinOver K S (dil t x) := by
  obtain ⟨_,hs,hx⟩ := h
  exact ⟨_,hs,hx.dil t⟩

lemma FinOver.chord (h : FinOver K S x) (k : FinOver K S y) (u) :
    FinOver K S (chord x y u) := by
  obtain ⟨s,hs,hx⟩ := h
  obtain ⟨t,ht,hy⟩ := k
  exact ⟨s ∪ t, by simpa using Set.union_subset hs ht,
    (hx.mono Finset.subset_union_left).chord (hy.mono Finset.subset_union_right) u⟩

lemma FinOver.move (h : FinOver K S x) {e : Rename σ} (k : Set.MapsTo e S T) :
    FinOver K T (K.move e x) := by
  obtain ⟨s,hs,hx⟩ := h
  exact ⟨_, by rw [Rename.coe_map]; exact (k.mono_left hs).image_subset, hx.move _⟩

lemma FinOver.act (h : FinOver K S x) {w : Finset ℕ} {g : Gate} (hg : g.On w)
    (k : ↑(bits (σ := σ) w) ⊆ S) : FinOver K S (K.act g x) := by
  obtain ⟨s,hs,hx⟩ := h
  exact ⟨s ∪ bits w, by rw [Finset.coe_union]; exact Set.union_subset hs k,
    (hx.mono Finset.subset_union_left).act hg Finset.subset_union_right⟩

lemma FinOver.narrow {D : Problem K p R m} {I : Set ℕ}
    (h : FinOver K (D.patch I ∅) x) :
    ∃ A : Finset ℕ, ↑A ⊆ I ∧ FinOver K (D.patch A ∅) x := by
  obtain ⟨s,hs,hx⟩ := h
  refine ⟨s.image D.row, ?_, s, ?_, hx⟩
  · rw [Finset.coe_image]
    exact ((D.patch_row I).mono_left (hs.trans
      (D.patch_mono (by rfl) (Set.empty_subset I)))).image_subset
  · intro v hv
    obtain ⟨h,k⟩ := hs hv
    refine ⟨h,?_⟩
    split
    · rename_i he; simp [he] at k
    · exact Finset.mem_image_of_mem _ hv

/-! ## Allocating row sets -/

/-- Column index for grouping infinitely many rows into one block. -/
def column (a : ℕ) : ℕ := (Nat.unpair a).1

lemma column_infinite (j) : (column ⁻¹' {j}).Infinite := by
  have inj : Function.Injective (Nat.pair j) := by
    intro a b e
    simpa using congrArg Nat.unpair e
  exact (Set.infinite_range_of_injective inj).mono (by rintro _ ⟨a,rfl⟩; simp [column])

lemma extend_disjoint {A B : Finset ℕ} (h : Disjoint A B) :
    ∃ I J : Set ℕ, I.Infinite ∧ J.Infinite ∧ ↑A ⊆ I ∧ ↑B ⊆ J ∧ Disjoint I J := by
  refine ⟨↑A ∪ (column ⁻¹' {0} \ ↑B), ↑B ∪ (column ⁻¹' {1} \ ↑A),
    ((column_infinite 0).sdiff B.finite_toSet).mono Set.subset_union_right,
    ((column_infinite 1).sdiff A.finite_toSet).mono Set.subset_union_right,
    Set.subset_union_left, Set.subset_union_left, ?_⟩
  apply Set.disjoint_left.mpr
  rintro x (ha|⟨hc,hb⟩) (hb'|⟨hc',ha'⟩)
  · exact Finset.disjoint_left.mp h ha hb'
  · exact ha' ha
  · exact hb hb'
  · simp only [Set.mem_preimage,Set.mem_singleton_iff] at hc hc'
    simp [hc] at hc'

lemma move_rows {I : Set ℕ} (hi : I.Infinite) {S A : Finset ℕ}
    (h : ∀ a ∈ A, a ∈ S → a ∈ I) :
    ∃ π : Equiv.Perm ℕ, (∀ a ∈ S, π a = a) ∧ Set.MapsTo π A I := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, fun _ _ => rfl, by simp [Set.MapsTo]⟩
  | @insert a A ha ih =>
    obtain ⟨π,p,q⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    by_cases has : a ∈ S
    · refine ⟨π,p, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|hb'
      · rw [p _ has]; exact h _ hb has
      · exact q hb'
    obtain ⟨b,hb,hbf⟩ := hi.exists_notMem_finset (S ∪ A.image π)
    have hbo (k) (hk : k ∈ S ∪ A.image π) : k ≠ b := by rintro rfl; exact hbf hk
    have apo (k : ℕ) (hk : k ≠ a) : π k ≠ π a := π.injective.ne hk
    refine ⟨π.trans (Equiv.swap (π a) b), ?_, fun k hk => ?_⟩
    · intro k hk
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
        (apo k (by rintro rfl; exact has hk))
        (by rw [p _ hk]; exact hbo _ (Finset.mem_union_left _ hk))]
      exact p _ hk
    · rw [Equiv.trans_apply]
      rcases Finset.mem_insert.mp hk with rfl|hk'
      · simpa
      · rw [Equiv.swap_apply_of_ne_of_ne]
        · exact q hk'
        · exact apo _ (by rintro rfl; exact ha hk')
        · exact hbo _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk'))

end OAI.NumberTheory.BSD.C14.Collision

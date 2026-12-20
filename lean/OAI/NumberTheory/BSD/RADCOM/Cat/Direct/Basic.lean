module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Cut
public import Mathlib.Order.SupIndep

/-!
# Direct cuts

A convenient way to express directness on cuts is `s.SupIndep U`.
`Direct X U` packages a direct decomposition of an object.
Here we give some base API, in particular expressing distributivity on a
direct sum.
-/

@[expose] public section

namespace Finset.SupIndep

variable {ι L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
variable {s : Finset ι} {U A B : ι → L}

/-- In a direct sum two componentwise sums meet componentwise
(two components). -/
lemma _root_.Disjoint.sup_inf_sup {x y a b c d : L} (h : Disjoint x y)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ x) (hd : d ≤ y) :
    (a ⊔ b) ⊓ (c ⊔ d) = a ⊓ c ⊔ b ⊓ d := by
  -- Reconstruction from two cylinders.
  have cyl {a b : L} (ha : a ≤ x) (hb : b ≤ y) :
      (a ⊔ y) ⊓ (b ⊔ x) = a ⊔ b := by
    rw [sup_inf_assoc_of_le y (ha.trans le_sup_right), inf_comm y,
      sup_inf_assoc_of_le x hb, h.eq_bot, sup_bot_eq]
  have meet {x y a c : L} (h : Disjoint x y) (ha : a ≤ x) (hc : c ≤ x) :
      (a ⊔ y) ⊓ (c ⊔ y) = a ⊓ c ⊔ y := by
    have hit : (a ⊔ y) ⊓ x = a := by
      rw [sup_inf_assoc_of_le _ ha, h.symm.eq_bot, sup_bot_eq]
    rw [← inf_sup_assoc_of_le c le_sup_right]
    congr 1
    rw [← inf_eq_right.mpr hc, ← inf_assoc, hit, inf_eq_right.mpr hc]
  rw [← cyl ha hb, ← cyl hc hd, inf_inf_inf_comm,
    meet h ha hc, meet h.symm hb hd, cyl (inf_le_left.trans ha) (inf_le_left.trans hb)]

/-- In a finite direct sum two componentwise sums meet componentwise. -/
lemma sup_inf_sup (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    s.sup A ⊓ s.sup B = s.sup (fun i => A i ⊓ B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha' i hi := ha i (mem_insert_of_mem hi)
    have hb' i hi := hb i (mem_insert_of_mem hi)
    have hd := h (subset_insert ..) (mem_insert_self ..) hi
    rw [sup_insert, sup_insert, sup_insert, ← ih (h.subset (subset_insert ..)) ha' hb']
    exact hd.sup_inf_sup (ha i (mem_insert_self ..)) (sup_mono_fun ha')
      (hb i (mem_insert_self ..)) (sup_mono_fun hb')

lemma sup_inf_component (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) {i : ι} (hi : i ∈ s) :
    s.sup A ⊓ U i = A i := by
  classical
  rw [← insert_erase hi, sup_insert, sup_inf_assoc_of_le _ (ha i hi)]
  have hd := (h (erase_subset i s) hi (notMem_erase _ _)).symm.mono_left
    (sup_mono_fun (fun j hj => ha j (mem_of_mem_erase hj)))
  rw [hd.eq_bot, sup_bot_eq]

lemma sup_inf_sub_sum (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) {t : Finset ι} (ht : t ⊆ s) :
    s.sup A ⊓ t.sup U = t.sup A := by
  classical
  have ha' i hi := ha i (ht hi)
  have hd := (h.disjoint_sup_sup sdiff_subset ht sdiff_disjoint).mono_left
    (sup_mono_fun (fun j hj => ha j (sdiff_subset hj)))
  rw [← union_sdiff_of_subset ht, sup_union, sup_inf_assoc_of_le _ (sup_mono_fun ha'),
    hd.eq_bot, sup_bot_eq]

lemma sup_le_sup_iff (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    s.sup A ≤ s.sup B ↔ ∀ i ∈ s, A i ≤ B i := by
  refine ⟨fun hh i hi => ?_, fun hh => sup_mono_fun hh⟩
  rw [← h.sup_inf_component ha hi, ← h.sup_inf_component hb hi]
  exact inf_le_inf_right _ hh

lemma sup_eq_sup_iff (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    s.sup A = s.sup B ↔ ∀ i ∈ s, A i = B i := by
  refine ⟨fun hh i hi => ?_, fun hh => sup_congr rfl hh⟩
  rw [← h.sup_inf_component ha hi, ← h.sup_inf_component hb hi, hh]

end Finset.SupIndep

namespace Finset

variable {ι L M : Type*} [Lattice L] [OrderBot L] [Lattice M] [OrderBot M]

lemma map_sup_below {s : Finset ι} (U : ι → L) {x : L} (f : L → M)
    (hf0 : f ⊥ = ⊥)
    (hf : ∀ a b, a ≤ x → b ≤ x → f (a ⊔ b) = f a ⊔ f b)
    (hx : s.sup U ≤ x) :
    f (s.sup U) = s.sup (fun i => f (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf0
  | @insert i s _ ih =>
    rw [sup_insert] at hx
    obtain ⟨hi,hs⟩ := _root_.sup_le_iff.mp hx
    rw [sup_insert, hf _ _ hi hs, ih hs, sup_insert]

lemma SupIndep.map_below {s : Finset ι} {U : ι → L} (h : s.SupIndep U)
    {x : L} (f : L → M) (hx : s.sup U ≤ x)
    (hf0 : f ⊥ = ⊥)
    (hsup : ∀ a b, a ≤ x → b ≤ x → f (a ⊔ b) = f a ⊔ f b)
    (hinf : ∀ a b, a ≤ x → b ≤ x → f (a ⊓ b) = f a ⊓ f b) :
    s.SupIndep (fun i => f (U i)) := by
  intro t ht i hi hn
  have ht' := (sup_mono ht).trans hx
  rw [← map_sup_below U f hf0 hsup ht', disjoint_iff,
    ← hinf _ _ ((le_sup hi).trans hx) ht', (h ht hi hn).eq_bot, hf0]

end Finset

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C D : Sheet} {ι : Type*} [Fintype ι]

/-- `U` decomposes `X`: a direct sum of cuts. -/
structure Direct (X : C.Ob) (U : ι → C.Cut) : Prop where
  indep : Finset.univ.SupIndep U
  sup_eq : Finset.univ.sup U = X.full

namespace Direct

variable {X : C.Ob} {U : ι → C.Cut}

lemma le (h : Direct X U) (i : ι) : U i ≤ X.full :=
  (Finset.le_sup (Finset.mem_univ i)).trans_eq h.sup_eq

lemma reindex {κ : Type*} [Fintype κ] (h : Direct X U) (e : κ ≃ ι) :
    Direct X (fun i => U (e i)) := by
  constructor
  · apply (Finset.supIndep_map (f := U) (g := e.toEmbedding)).mp
    rw [Finset.map_univ_equiv]
    exact h.indep
  · change Finset.univ.sup (U ∘ ⇑e.toEmbedding) = _
    rw [← Finset.sup_map, Finset.map_univ_equiv, h.sup_eq]

lemma transport (h : Direct X U) {Y : D.Ob} (f : C.Cut → D.Cut)
    (hf0 : f ⊥ = ⊥) (hf : f X.full = Y.full)
    (hsup : ∀ a b, a ≤ X.full → b ≤ X.full → f (a ⊔ b) = f a ⊔ f b)
    (hinf : ∀ a b, a ≤ X.full → b ≤ X.full → f (a ⊓ b) = f a ⊓ f b) :
    Direct Y (fun i => f (U i)) :=
  ⟨h.indep.map_below f h.sup_eq.le hf0 hsup hinf, by
    rw [← Finset.map_sup_below U f hf0 hsup h.sup_eq.le, h.sup_eq, hf]⟩

variable {A B : ι → C.Cut}

theorem indep_sub (h : Direct X U) (ha : ∀ i, A i ≤ U i) :
    Finset.univ.SupIndep A :=
  h.indep.mono fun i _ => ha i

theorem sup_inf_sup (h : Direct X U) (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    Finset.univ.sup A ⊓ Finset.univ.sup B = Finset.univ.sup (fun i => A i ⊓ B i) :=
  h.indep.sup_inf_sup (fun i _ => ha i) (fun i _ => hb i)

theorem sup_inf (h : Direct X U) (ha : ∀ i, A i ≤ U i) (i : ι) :
    Finset.univ.sup A ⊓ U i = A i :=
  h.indep.sup_inf_component (fun j _ => ha j) (Finset.mem_univ i)

theorem sup_le_iff (h : Direct X U) (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    Finset.univ.sup A ≤ Finset.univ.sup B ↔ ∀ i, A i ≤ B i := by
  simp only [h.indep.sup_le_sup_iff (fun i _ => ha i) (fun i _ => hb i),
    Finset.mem_univ, forall_const]

end Direct

end OAI.NumberTheory.BSD.RADCOM.Sheet

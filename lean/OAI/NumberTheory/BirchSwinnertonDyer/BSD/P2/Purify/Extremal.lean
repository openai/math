module

public import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

/-!
Tools for maximizing solution lengths.

* Choose lexicographic maximizers on a compact set, with an arbitrary
  well-order on coordinates.
* Flatten arbitrary PP formulas to projections of kernels. Thus in a
  length category all PP lengths follow from kernel lengths by the
  length formula for an image.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

variable {ι : Type*}

/-- Lexicographic maximum on the coordinates satisfying `p`. -/
def LexMax (p : ι → Prop) (s : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  ∀ i, p i → ∀ y ∈ s, (∀ j, p j → WellOrderingRel j i → y j = x j) → y i ≤ x i

theorem exists_lexMax (p : ι → Prop) {s : Set (ι → ℝ)}
    (hc : IsCompact s) (hne : s.Nonempty) : ∃ x ∈ s, LexMax p s x := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have wf : WellFounded ((· < ·) : ι → ι → Prop) :=
    WellOrderingRel.isWellOrder.wf
  -- Successively fix coordinate maxima.
  let z : ι → ℝ := wf.fix (C := fun _ => ℝ) fun i r =>
    sSup ((fun x => x i) '' (s ∩ {x | ∀ j, p j → (h : j < i) → x j = r j h}))
  let A (i) := s ∩ {x | ∀ j, p j → j < i → x j = z j}
  have step (i) : z i = sSup ((fun x => x i) '' A i) := wf.fix_eq _ _
  -- Intersection even at a limit.
  let fits (i) := ∃ x ∈ A i, x i = z i
  have meet (J : Set ι) (h : ∀ i ∈ J, p i ∧ fits i) :
      ∃ x ∈ s, ∀ i ∈ J, x i = z i := by
    obtain ⟨x,u,v⟩ := hc.inter_iInter_nonempty (fun i : J => {x | x i.val = z i.val})
      (fun _ => isClosed_eq (continuous_apply _) continuous_const)
      (fun b => by
        rcases b.eq_empty_or_nonempty with rfl|hb
        · simpa using hne
        obtain ⟨i,_,last⟩ := b.exists_max_image Subtype.val hb
        obtain ⟨_,x,⟨u,v⟩,e⟩ := h _ i.property
        refine ⟨x,u,Set.mem_iInter₂.mpr fun j hj => ?_⟩
        rcases (last j hj).eq_or_lt with eq|lt
        · exact eq.symm ▸ e
        · exact v _ (h _ j.property).1 lt)
    exact ⟨x,u,fun i hi => Set.mem_iInter.mp v ⟨i,hi⟩⟩
  have compact (i) : IsCompact ((fun x => x i) '' A i) := by
    refine (hc.inter_right ?_).image (continuous_apply _)
    simp only [_root_.Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) continuous_const
  have attain (i) : fits i := by
    induction i using wf.induction with
    | h i ih =>
      obtain ⟨x,u,v⟩ := meet {j | p j ∧ j < i} (fun _ h => ⟨h.1,ih _ h.2⟩)
      have ne : (A i).Nonempty := ⟨x,u,fun j a b => v j ⟨a,b⟩⟩
      unfold fits
      rw [step]
      exact (compact i).sSup_mem (ne.image _)
  obtain ⟨x,u,v⟩ := meet {i | p i} (fun i h => ⟨h,attain i⟩)
  refine ⟨x,u,fun i h y m prev => ?_⟩
  rw [v i h, step]
  exact le_csSup (compact i).bddAbove
    ⟨y,⟨m,fun j a b => (prev j a b).trans (v j a)⟩,rfl⟩


namespace Fml
open _root_.CategoryTheory CategoryTheory Limits SharedCat FM

variable {L : Type} {M : Type 1} [AddCommGroup M]
variable {I J : Type} [Finite I] [Finite J]

/-- Projection-free PP. -/
@[simp] def Kernel {I : Type} [Finite I] : Fml L I → Prop
  | top | add .. | label .. => True
  | push .. | sup .. => False
  | pull _ a => a.Kernel
  | inf a b => a.Kernel ∧ b.Kernel

private lemma system (i j k : J → I) :
    ∃ a : Fml L I, a.Kernel ∧ ∀ {M : Type 1} [AddCommGroup M]
      (s : L → AddSubgroup M) (x : I → M),
      x ∈ a.rows s ↔ ∀ t, x (i t) + x (j t) = x (k t) := by
  classical
  let _ := Fintype.ofFinite J
  have e (p : J → Prop) : (∀ t, p t) ↔ ∀ t ∈ Finset.univ, p t := by simp
  simp only [e (fun t => _ = _)]
  generalize (Finset.univ : Finset J) = b
  induction b using Finset.induction with
  | empty => exact ⟨.top, trivial, by simp⟩
  | insert t b _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    exact ⟨.inf (.add (i t) (j t) (k t)) a, ⟨trivial,ha⟩, by simp [he]⟩

open Sum

private def NF (a : Fml L I) :=
  ∃ (J : Type) (_inst : Finite J) (k : Fml L (I ⊕ J)), k.Kernel ∧
    ∀ {M : Type 1} [AddCommGroup M] (s : L → AddSubgroup M) (x : I → M),
      x ∈ a.rows s ↔ ∃ y, Sum.elim x y ∈ k.rows s

private lemma Kernel.nf {a : Fml L I} (ha : a.Kernel) : NF a :=
  ⟨Unit,inferInstance,.pull inl a,ha, fun {M} _ _ _ => ⟨fun h => ⟨0,h⟩, by rintro ⟨_,h⟩; exact h⟩⟩

private lemma NF.congr {a b : Fml L I} (ha : NF a)
    (e : ∀ {M : Type 1} [AddCommGroup M] (s : L → AddSubgroup M) (x : I → M),
      x ∈ b.rows s ↔ x ∈ a.rows s) : NF b := by
  obtain ⟨J,_,k,hk,h⟩ := ha
  exact ⟨J,inferInstance,k,hk,fun s x => (e s x).trans (h s x)⟩

private lemma NF.pull {a : Fml L I} (ha : NF a) (f : I → J) : NF (.pull f a) := by
  obtain ⟨K,_,k,hk,h⟩ := ha
  refine ⟨K,inferInstance,.pull (Sum.map f id) k,hk, fun s x => ?_⟩
  simp only [rows, Rows.mem_pull, h, ← Function.comp_def, elim_comp_map, Function.comp_id]

omit [AddCommGroup M] [Finite I] [Finite J] in
private lemma sum_exists (p : (I ⊕ J → M) → Prop) :
    (∃ x, p x) ↔ ∃ x y, p (Sum.elim x y) :=
  ⟨by rintro ⟨x,h⟩; exact ⟨x ∘ inl, x ∘ inr, by rwa [elim_comp_inl_inr]⟩,
   by rintro ⟨_,_,h⟩; exact ⟨_,h⟩⟩

private lemma NF.inf {a b : Fml L I} (ha : NF a) (hb : NF b) : NF (.inf a b) := by
  obtain ⟨J,_,k,hk,h⟩ := ha
  obtain ⟨K,_,m,hm,h'⟩ := hb
  refine ⟨J ⊕ K,inferInstance,.inf (.pull (Sum.map id inl) k) (.pull (Sum.map id inr) m),
    ⟨hk,hm⟩,fun s x => ?_⟩
  rw [sum_exists]
  simp only [rows, AddSubgroup.mem_inf, Rows.mem_pull, h, h', ← Function.comp_def,
    elim_comp_map, Function.comp_id, elim_comp_inl, elim_comp_inr]
  simp only [Function.comp_def, exists_and_left, exists_and_right]

private lemma NF.push {a : Fml L J} (ha : NF a) (f : I → J) : NF (.push f a) := by
  obtain ⟨K,_,k,hk,h⟩ := ha
  let z : I ⊕ (J ⊕ K) ⊕ Unit := .inr (.inr ())
  obtain ⟨m,hm,e⟩ := system (L := L) (inr ∘ inl ∘ inl ∘ f) (fun _ => z) inl
  refine ⟨(J ⊕ K) ⊕ Unit,inferInstance,
    .inf (.pull (inr ∘ inl) k) (.inf (.add z z z) m),
    ⟨hk,trivial,hm⟩,fun {M} _ s x => ?_⟩
  simp only [sum_exists, rows, Rows.mem_push, h, AddSubgroup.mem_inf, Rows.mem_add,
    Rows.mem_pull, e, z, Function.comp_apply, elim_inl, elim_inr, add_eq_left, funext_iff]
  constructor
  · rintro ⟨y,⟨w,hw⟩,hy⟩
    exact ⟨y,w,(fun _ => 0),hw,rfl,fun _ => by rw [add_zero, hy]⟩
  · rintro ⟨y,w,u,hw,hu,hy⟩
    exact ⟨y,⟨w,hw⟩,by simpa [hu] using hy⟩

private lemma NF.sup {a b : Fml L I} (ha : NF a) (hb : NF b) : NF (.sup a b) := by
  obtain ⟨m,hm,e⟩ := system (L := L) (I := I ⊕ I ⊕ I) (inr ∘ inl) (inr ∘ inr) inl
  apply (((ha.pull (inr ∘ inl)).inf ((hb.pull (inr ∘ inr)).inf hm.nf)).push inl).congr
  intro M _ s x
  simp only [rows, AddSubgroup.mem_sup, Rows.mem_push, sum_exists,
    AddSubgroup.mem_inf, Rows.mem_pull, Function.comp_apply, e, elim_inl, elim_inr]
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨_,y,z,⟨hy,hz,fun _ => rfl⟩,rfl⟩
  · rintro ⟨_,y,z,⟨hy,hz,h⟩,rfl⟩
    exact ⟨y,hy,z,hz,funext h⟩

private lemma nf (a : Fml L I) : NF a := by
  induction a with
  | top | add | label => exact Kernel.nf trivial
  | inf _ _ h h' => exact h.inf h'
  | sup _ _ h h' => exact h.sup h'
  | pull _ _ h => exact h.pull _
  | push _ _ h => exact h.push _

/-- Flatten to the projection of a kernel. -/
lemma flatten (a : Fml L I) :
    ∃ (J : Type) (_inst : Finite J) (f : I → J) (k : Fml L J), k.Kernel ∧
      ∀ {C : Type 1} [Category.{1} C] [Abelian C] {X : C} (s : L → Subobject X),
        a.eval s = PCut.pushVar f (k.eval s) := by
  obtain ⟨J,_,k,hk,h⟩ := a.nf
  refine ⟨I ⊕ J, inferInstance, inl, k,hk,fun s => PCut.rows_ext fun x => ?_⟩
  rw [rows_eval, PCut.rows_pushVar, rows_eval, Rows.mem_push, h, sum_exists]
  simp [exists_and_right]

/-- PP lengths reduce to kernel lengths. -/
lemma difference (a : Fml L I) :
    ∃ (J : Type) (_inst : Finite J) (k l : Fml L J), k.Kernel ∧ l.Kernel ∧
      ∀ {C : Type 1} [Category.{1} C] [Abelian C] [Length C] {X : C} (s : L → Subobject X),
        size (a.eval s) = size (k.eval s) - size (l.eval s) := by
  obtain ⟨J,_,f,k,hk,h⟩ := a.flatten
  obtain ⟨z,hz,e⟩ := system (L := L) f f f
  refine ⟨J,inferInstance,k,.inf k z,hk,⟨hk,hz⟩,?_⟩
  intro C _ _ _ X s
  have ker : z.eval s = kernelSubobject (Power.select X f) :=
    PCut.rows_ext fun x => by
      rw [rows_eval, e, PCut.mem_rows]
      simp [funext_iff]
  rw [eval, ker, h]
  exact eq_sub_of_add_eq' (size_inf_add_size_push ..)

end Fml
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

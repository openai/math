module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ink
public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Semiring
public import OAI.NumberTheory.Langlands.BlochKato.Price.Region

/-!
# Selector supply
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {O k I : Type} [CommRing O] {s : Set I} {α : Type}

namespace Pre

variable [CommRing k] [Algebra O k] (C : Pre O k s)

/-- Weighted diagonal, tagged on patch p. -/
def diag (p : Finset I) (q : Finset α) (n : α → ℕ) (c : α → k) :=
  ∑ i ∈ q, C.tag p (n i) (c i • C.u)

private lemma selector_term {Q : Pencil k I} (h : Q.On s)
    {m : Mark I} (hm : m.On s) (r : Mark I) (c : k) :
    C.note (C.ink (Finsupp.single r (c • Q m))) ≤
      C.note (C.ink Q) * C.note (fun _ => c • C.u) := by
  rw [← C.note_column]
  refine le_trans ?_ (C.note_column_entry h hm _)
  apply note_lin_le (show C.note (fun _ : ℕ => C.mark r) ≤
    C.note (fun _ => C.u) by simp)
  intro _ _ _ f g e j
  simp [e j,smul_smul,mul_comm]

lemma selector_full {p : Finset I} (hp : (↑p : Set I) = s)
    {P Q : Pencil k I} (h : Q.On s) (q : Finset α)
    (n : α → ℕ) (inj : Set.InjOn n q) (m r : α → Mark I)
    (hm : ∀ i ∈ q, (m i).On s) (c : α → k)
    (e : P = ∑ i ∈ q, Finsupp.single (r i) (c i • Q (m i))) :
    C.Deal Q (C.diag p q n c) P C.u := by
  let : Finite s := hp ▸ inferInstanceAs (Finite (↑p : Set I))
  rw [deal_iff,note_column,note_column,note_u,mul_one,diag,
    C.note_sum_tag hp q n inj, Finset.mul_sum,e,map_sum]
  have e' (f : α → ℕ → C.V) : ∑ i ∈ q, f i = fun j => ∑ i ∈ q, f i j := by
    ext; rw [Finset.sum_apply]
  rw [e']
  exact (C.note_sum_le _ _).trans
    (Finset.sum_le_sum fun i hi => C.selector_term h (hm i hi) _ _)

lemma Region.inc_diag {C : Pre O k s} {t M} (r : C.Region t M)
    {p : Finset I} (hp : (↑p : Set I) ⊆ t) (q : Finset α) (n c) :
    r.inc (r.pre.diag p q n c) = C.diag p q n c := by
  simp [diag,r.inc_tag hp]

/-- Spanning expansion gives a selector deal at the corresponding diagonal cost. -/
lemma selector {p : Finset I} (hp : (↑p : Set I) ⊆ s)
    {P Q : Pencil k I} (hP : P.On p) (hQ : Q.On p) (q : Finset α)
    (n : α → ℕ) (inj : Set.InjOn n q) (m r : α → Mark I)
    (hm : ∀ i ∈ q, (m i).On p) (c : α → k)
    (e : P = ∑ i ∈ q, Finsupp.single (r i) (c i • Q (m i))) :
    C.Deal Q (C.diag p q n c) P C.u := by
  let R := C.region hp
  have d := R.hom.deal hQ hP
    (R.pre.selector_full rfl hQ q n inj m r hm c e)
  simpa only [Region.hom_map,R.inc_diag (Set.Subset.refl _),Region.inc_u] using d

end Pre

section
variable [Field k]

lemma Pencil.mem_space (P : Pencil k I) (m) : P m ∈ P.space :=
  Submodule.subset_span (Set.mem_range_self _)

lemma Pencil.expand {P : Pencil k I} {v} (h : v ∈ P.space) :
    ∃ c : Mark I → k, v = ∑ m ∈ P.support, c m • P m := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨m,rfl⟩ := hv
    by_cases e : m ∈ P.support
    · exact ⟨fun i => if i = m then 1 else 0, by simp [ite_smul,e]⟩
    · exact ⟨fun _ => 0, by simp [Finsupp.notMem_support_iff.mp e]⟩
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add _ _ _ _ h g =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := g
    exact ⟨fun i => a i + b i, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul a _ _ h =>
    obtain ⟨b,rfl⟩ := h
    exact ⟨fun i => a * b i, by simp [mul_smul, Finset.smul_sum]⟩

namespace Test

variable (t : Test k I)

def rect := t.P.support ×ˢ t.Q.support

def Expands (c : Mark I × Mark I → k) : Prop :=
  ∀ i ∈ t.P.support, t.P i = ∑ j ∈ t.Q.support, c (i,j) • t.Q j

lemma expands : ∃ c, t.Expands c := by
  choose c h using fun i => Pencil.expand (t.spans (t.P.mem_space i))
  exact ⟨Function.uncurry c, fun i _ => h i⟩

lemma Expands.decomp {t : Test k I} {c} (h : t.Expands c) :
    t.P = ∑ i ∈ t.rect, Finsupp.single i.1 (c i • t.Q i.2) := by
  rw [rect, Finset.sum_product]
  refine (Finsupp.sum_single t.P).symm.trans (Finset.sum_congr rfl fun i hi => ?_)
  rw [h i hi]
  exact map_sum (Finsupp.lsingle (R := k) i) _ _

lemma Expands.selector [Algebra O k] {t : Test k I} {c} (h : t.Expands c)
    (C : Pre O k s) {p : Finset I} (hp : (↑p : Set I) ⊆ s) (ht : t.On p)
    (n : Mark I × Mark I → ℕ) (inj : Set.InjOn n t.rect) :
    C.Deal t.Q (C.diag p t.rect n c) t.P C.u :=
  C.selector hp ht.1 ht.2 t.rect n inj Prod.snd Prod.fst
    (fun _ hi => ht.2 _ (Finset.mem_product.mp hi).2) c h.decomp

end Test
end

lemma index_exists (q : Finset α) : ∃ n : α → ℕ, Set.InjOn n q := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat q
  refine ⟨fun i => if hi : i ∈ q then f ⟨i,hi⟩ else 0, ?_⟩
  intro i hi j hj e
  simp only [dite_eq_left (Finset.mem_coe.mp hi), dite_eq_left (Finset.mem_coe.mp hj)] at e
  exact congrArg Subtype.val (hf e)

section
variable [Field k] {t : Test k I}

lemma Test.On.finite_patch (h : t.On s) :
    ∃ p : Finset I, (↑p : Set I) ⊆ s ∧ t.On p := by
  refine ⟨(t.P.support ∪ t.Q.support).biUnion Finsupp.support, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨m,hm,hi⟩ := Finset.mem_biUnion.mp hi
    rcases Finset.mem_union.mp hm with e|e
    · exact h.1 m e hi
    · exact h.2 m e hi
  · intro m hm i hi
    exact Finset.mem_biUnion.mpr ⟨m,Finset.mem_union.mpr (.inl hm),hi⟩
  · intro m hm i hi
    exact Finset.mem_biUnion.mpr ⟨m,Finset.mem_union.mpr (.inr hm),hi⟩

lemma Pre.exists_deal [Algebra O k] (C : Pre O k s) (h : t.On s) :
    ∃ x, C.Deal t.Q x t.P C.u := by
  obtain ⟨p,hp,ht⟩ := h.finite_patch
  obtain ⟨n,inj⟩ := index_exists t.rect
  obtain ⟨c,hc⟩ := t.expands
  exact ⟨_,hc.selector C hp ht n inj⟩

end

end OAI.NumberTheory.Langlands.BlochKato.Price

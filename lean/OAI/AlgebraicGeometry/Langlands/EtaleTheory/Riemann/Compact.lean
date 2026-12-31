module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Cover
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Compactness of valuations -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

open Filter

variable {L : Type} [Field L] {R : Subring L} {I : Type*}

def limit (f : Filter I) (D : I → Subring L) : Subring L where
  carrier := { x | ∀ᶠ i in f, x ∈ D i }
  zero_mem' := Eventually.of_forall fun _ => zero_mem _
  one_mem' := Eventually.of_forall fun _ => one_mem _
  add_mem' := fun hx hy => (Eventually.and hx hy).mono fun _ h => add_mem h.1 h.2
  neg_mem' := fun hx => Eventually.mono hx fun _ h => neg_mem h
  mul_mem' := fun hx hy => (Eventually.and hx hy).mono fun _ h => mul_mem h.1 h.2

def vlimit (f : Ultrafilter I) (w : I → ValuationSubring L) : ValuationSubring L where
  toSubring := limit (f : Filter I) (fun i => (w i).toSubring)
  mem_or_inv_mem' _ := Ultrafilter.eventually_or.mp
    (Eventually.of_forall fun _ => ValuationSubring.mem_or_inv_mem ..)

lemma FG.late {B} (h : FG R B) {f : Filter I} {D} (m : ∀ i, R ≤ D i)
    (k : B ≤ limit f D) : ∀ᶠ i in f, B ≤ D i := by
  obtain ⟨s,t,rfl⟩ := h
  have g : ∀ᶠ i in f, s ⊆ D i :=
    (eventually_all_finite t).mpr fun _ hx => k (adj_gens hx)
  exact g.mono fun i => adj_le (m i)

lemma finite_patches (D : I → Subring L) (fg : ∀ i, FG R (D i))
    (h : ∀ v : ValuationSubring L, R ≤ v.toSubring → ∃ i, D i ≤ v.toSubring) :
    ∃ s : Finset I, ∀ v : ValuationSubring L, R ≤ v.toSubring →
      ∃ i ∈ s, D i ≤ v.toSubring := by
  classical
  by_contra! hc
  choose w m bad using hc
  obtain ⟨f,hf⟩ := Ultrafilter.exists_le (atTop : Filter (Finset I))
  obtain ⟨i,hi⟩ := h (vlimit f w) (fun _ hx => Eventually.of_forall fun _ => m _ hx)
  obtain ⟨s,g,t⟩ := (((fg i).late m hi).and ((eventually_ge_atTop {i}).filter_mono hf)).exists
  exact bad s i (t (by simp)) g

lemma selection (P : Subring L → Prop)
    (h : ∀ v : ValuationSubring L, R ≤ v.toSubring →
      ∃ D ≤ v.toSubring, FG R D ∧ P D) :
    ∃ A : Deck L, A.Covers R ∧ ∀ i, P (A i) := by
  let U := { D // FG R D ∧ P D }
  obtain ⟨s,hs⟩ := finite_patches (fun d : U => d.val) (fun d => d.property.1)
    (fun v hv => by obtain ⟨D,m,k⟩ := h v hv; exact ⟨⟨_,k⟩,m⟩)
  exact ⟨⟨s,fun i => i.val.val⟩,⟨fun i => i.val.property.1,
    fun v hv => by obtain ⟨d,g,m⟩ := hs v hv; exact ⟨⟨d,g⟩,m⟩⟩,
    fun i => i.val.property.2⟩

lemma finite_tests {A : Deck L} (h : A.Covers R) (tests : I → Set L)
    (gen : ∀ (D : Subring L) (v : ValuationSubring L),
      (∀ i, tests i ∩ v ⊆ D) → v.toSubring ≤ D) :
    ∃ s : Finset I, ∀ (D : Subring L) (v : ValuationSubring L),
      R ≤ D → R ≤ v.toSubring →
      (∀ i ∈ s, tests i ∩ v ⊆ D) → ∃ j, A j ≤ D := by
  classical
  by_contra! hc
  choose D w m k g bad using hc
  obtain ⟨f,hf⟩ := Ultrafilter.exists_le (atTop : Filter (Finset I))
  let v := vlimit f w
  have l : v.toSubring ≤ limit f D := by
    apply gen
    rintro i x ⟨u,hx⟩
    exact (Eventually.and hx ((eventually_ge_atTop {i}).filter_mono hf)).mono
      fun s ⟨a,b⟩ => g s i (b (by simp)) ⟨u,a⟩
  obtain ⟨j,hi⟩ := h.hit v (fun _ hx => Eventually.of_forall fun _ => k _ hx)
  obtain ⟨s,d⟩ := ((h.fg j).late m (hi.trans l)).exists
  exact bad s j d

lemma orient {A : Subring L} (fg : FG R A) {v : ValuationSubring L}
    (h : A ≤ v.toSubring) [Finite I] (c : I → L) :
    ∃ D ≤ v.toSubring, FG R D ∧ A ≤ D ∧ ∀ i, c i ∈ D ∨ (c i)⁻¹ ∈ D := by
  classical
  let d i := if c i ∈ v then c i else (c i)⁻¹
  refine ⟨_,adj_le h ?_,fg.adjoin (Set.finite_range d),adj_base,?_⟩
  · rintro _ ⟨i,rfl⟩
    unfold d
    split
    · assumption
    · exact (v.mem_or_inv_mem _).resolve_left (by assumption)
  · intro i
    have m : d i ∈ adj A (Set.range d) := adj_gens ⟨i,rfl⟩
    by_cases k : c i ∈ v
    · exact Or.inl (by rwa [show d i = _ from ite_eq_left k] at m)
    · exact Or.inr (by rwa [show d i = _ from ite_eq_right k] at m)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

module

public import OAI.NumberTheory.Langlands.BlochKatoPositiveCharacter
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic
import OAI.NumberTheory.Langlands.TranslatesCoefficient

/-!
# Canonical parts of a sum of characters

One can split such a sum according to any partition of simple
constituents. Moreover the translate representation splits accordingly.
We characterize each part of the translate representation in terms of
possible constituents.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

open FRep

variable {k G : Type} [Field k] [Group G] {P Q : Irr k G → Prop} {f g : G → k}

def Supports (P : Irr k G → Prop) (X : FRep k G) : Prop :=
  ∀ i ∈ X.factors, P i

def Carries (P : Irr k G → Prop) (f : G → k) : Prop :=
  ∃ h : FiniteTranslates f, Supports P (translateRep h)

def Expansion (P : Irr k G → Prop) (f : G → k) : Prop :=
  ∃ (s : Finset (Irr k G)) (c : Irr k G → k), (∀ i ∈ s, P i) ∧
    ∀ x, f x = ∑ i ∈ s, c i * i.out.char x

/-- One part of a canonical decomposition. -/
structure Part (P : Irr k G → Prop) (f g : G → k) : Prop where
  expansion : Expansion P g
  invariant : ∀ x y, g (x * y * x⁻¹) = g y
  finite : FiniteTranslates g
  supports : Supports P (translateRep finite)
  semisimple : (translateRep finite).Semisimple
  characterization : ∀ u, u ∈ translateSpan g ↔ u ∈ translateSpan f ∧ Carries P u

theorem Supports.subquotient {X Y : FRep k G}
    (h : Supports P X) (q : Y.IsSubquotient X) : Supports P Y :=
  fun i hi => h i (Multiset.mem_of_le q.factors_le hi)

theorem carries_iff_span :
    Carries P f ↔ f ∈ Submodule.span k (coefficients (Supports P)) := by
  constructor
  · rintro ⟨h, p⟩
    exact Submodule.subset_span ⟨_, p, h.vec, h.ev 1, fun x => (h.ev_one_ρ_vec x).symm⟩
  intro hf
  have zero : Supports P 0 := by simp [Supports]
  have prod {X Y} (h : Supports P X) (j : Supports P Y) : Supports P (X.prod Y) := by
    intro i hi
    rw [factors_prod, Multiset.mem_add] at hi
    exact hi.elim (h i) (j i)
  obtain ⟨X, p, v, L, eq⟩ := span_coefficients ⟨_, zero⟩ prod hf
  exact ⟨.of_coeff X v L (fun x => (eq x).symm),
    p.subquotient (translateRep_subquotient X v L (fun x => (eq x).symm) _)⟩

theorem Expansion.carries (h : Expansion P f) : Carries P f := by
  obtain ⟨s, c, hp, eq⟩ := h
  rw [carries_iff_span, show f = ∑ i ∈ s, c i • i.out.char by
    funext x; simpa using eq x]
  refine Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ ?_)
  have hs : Supports P i.out := by simpa [Supports] using hp i hi
  let b := Module.finBasis k i.out
  have e : i.out.char = ∑ l, fun x => b.coord l (i.out.ρ x (b l)) := by
    funext x
    rw [FRep.char, LinearMap.trace_eq_matrix_trace k b _, Finset.sum_apply]
    simp [Matrix.trace, LinearMap.toMatrix_apply]
  rw [e]
  exact Submodule.sum_mem _ (fun l _ =>
    Submodule.subset_span ⟨_, hs, b l, b.coord l, fun _ => rfl⟩)

theorem Expansion.trim (h : FiniteTranslates f)
    (hf : Expansion (fun i => i ∈ (translateRep h).factors) f) :
    ∃ (s : Finset (Irr k G)) (c : Irr k G → k),
      (∀ i, i ∈ s ↔ i ∈ (translateRep h).factors) ∧
      (∀ i ∈ s, c i ≠ 0) ∧
      ∀ x, f x = ∑ i ∈ s, c i * i.out.char x := by
  classical
  obtain ⟨s, c, hs, eq⟩ := hf
  let t := s.filter (fun i => c i ≠ 0)
  have e (x) : f x = ∑ i ∈ t, c i * i.out.char x := by
    rw [eq]
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro i hi hn
    have : c i = 0 := by simpa [t, hi] using hn
    rw [this, zero_mul]
  have exp : Expansion (fun i => i ∈ t) f := ⟨t, c, fun _ hi => hi, e⟩
  obtain ⟨_, u⟩ := exp.carries
  exact ⟨t, c, fun i => ⟨fun hi => hs _ (Finset.mem_filter.mp hi).1, u i⟩,
    fun _ hi => (Finset.mem_filter.mp hi).2, e⟩

theorem subquotient_on_span (h : FiniteTranslates f) (hg : g ∈ translateSpan f) :
    ∃ k' : FiniteTranslates g, (translateRep k').IsSubquotient (translateRep h) := by
  have eq (x : G) : h.ev 1 ((translateRep h).ρ x ⟨g, hg⟩) = g x := by
    rw [h.ev_ρ, one_mul]
    rfl
  exact ⟨.of_coeff _ _ _ eq, translateRep_subquotient _ _ _ eq _⟩

theorem Carries.on_span (hf : Carries P f) (hg : g ∈ translateSpan f) : Carries P g := by
  obtain ⟨h, p⟩ := hf
  obtain ⟨k', q⟩ := subquotient_on_span h hg
  exact ⟨k', p.subquotient q⟩

theorem Carries.sub (hf : Carries P f) (hg : Carries P g) : Carries P (f - g) :=
  carries_iff_span.mpr (Submodule.sub_mem _ (carries_iff_span.mp hf) (carries_iff_span.mp hg))

theorem factors_nonempty (h : FiniteTranslates f) (ne : f ≠ 0) :
    ∃ i, i ∈ (translateRep h).factors := by
  let X := translateRep h
  have : Nontrivial X := ⟨⟨h.vec, 0, fun e => ne (congrArg Subtype.val e)⟩⟩
  obtain ⟨S, hS⟩ := X.exists_simple_sub Module.finrank_pos
  exact ⟨_, (X.irr_mem_factors hS).mpr ⟨S, (X.sub S).idHom, fun x => ⟨x, rfl⟩⟩⟩

theorem Carries.eq_zero (hp : Carries P f) (hq : Carries Q f) (d : ∀ i, P i → ¬ Q i) :
    f = 0 := by
  obtain ⟨h, hp⟩ := hp
  obtain ⟨_, hq⟩ := hq
  by_contra ne
  obtain ⟨i, hi⟩ := factors_nonempty h ne
  exact d i (hp i hi) (hq i hi)

private theorem part {l : G → k} (hp : Expansion P g) (hq : Expansion Q l)
    (d : ∀ i, P i → ¬ Q i)
    (join : translateSpan f = translateSpan g ⊔ translateSpan l) :
    Part P f g := by
  obtain ⟨h, p⟩ := hp.carries
  obtain ⟨s, c, hp, eq⟩ := hp
  refine ⟨?_, ?_, h, p, semisimple_translates_of_chars h s c eq, ?_⟩
  · exact ⟨s, c, hp, eq⟩
  · intro x y
    simp only [eq, char_conj]
  intro u
  rw [join]
  have pg : Carries P g := ⟨h, p⟩
  refine ⟨fun hu => ⟨Submodule.mem_sup_left hu, pg.on_span hu⟩, ?_⟩
  rintro ⟨hu, pu⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hu
  have py : Carries P y := by simpa using pu.sub (pg.on_span hx)
  have e := py.eq_zero (hq.carries.on_span hy) d
  simpa only [e, add_zero]

variable [IsAlgClosed k]

private theorem cut_mem (s : Finset (Irr k G)) (c : Irr k G → k)
    (eq : ∀ x, f x = ∑ i ∈ s, c i * i.out.char x)
    (p : Irr k G → Prop) [DecidablePred p] :
    (fun x => ∑ i ∈ s.filter p, c i * i.out.char x) ∈ translateSpan f := by
  let X (i : s) := i.1.out
  have sp := span_range_simple X (fun i => i.1.simple_out)
    (fun _ _ h e => h (Subtype.ext ((Irr.iso_out ..).mp e)))
  let A := (i : s) → Module.End k (X i)
  let L : A →ₗ[k] (G → k) :=
    LinearMap.pi fun x => ∑ i : s, c i •
      ((LinearMap.trace k (X i)).comp
        ((LinearMap.mulLeft k ((X i).ρ x)).comp (LinearMap.proj i)))
  have eval (M : A) (x : G) :
      L M x = ∑ i : s, c i * LinearMap.trace k (X i) ((X i).ρ x * M i) := by
    simp [A, L, LinearMap.sum_apply]
  have le : ⊤ ≤ (translateSpan f).comap L := by
    rw [← sp]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    have e : L (fun i => (X i).ρ g) = rightTranslate g f := by
      funext x
      rw [eval, rightTranslate_apply, eq, ← s.sum_attach]
      simp [X, map_mul, FRep.char]
    rw [SetLike.mem_coe, Submodule.mem_comap, e]
    exact rightTranslate_mem f g
  let M : A := fun i => if p i then 1 else 0
  have cut : L M = fun x => ∑ i ∈ s.filter p, c i * i.out.char x := by
    funext x
    rw [eval, Finset.sum_filter, ← s.sum_attach]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : p i <;> simp [M, hi, X, FRep.char]
  rw [← cut]
  exact le Submodule.mem_top

/-- Canonical splitting by partition of constituents. -/
theorem Expansion.split (h : Expansion (fun i => P i ∨ Q i) f) (d : ∀ i, P i → ¬ Q i) :
    ∃ g l, Part P f g ∧ Part Q f l ∧ f = g + l ∧
      translateSpan f = translateSpan g ⊔ translateSpan l ∧
      Disjoint (translateSpan g) (translateSpan l) := by
  classical
  obtain ⟨s, c, hs, eq⟩ := h
  let g x := ∑ i ∈ s.filter P, c i * i.out.char x
  let l x := ∑ i ∈ s.filter (fun i => ¬ P i), c i * i.out.char x
  have pg : Expansion P g :=
    ⟨_, c, fun _ h => (Finset.mem_filter.mp h).2, fun _ => rfl⟩
  have ql : Expansion Q l := by
    refine ⟨_, c, ?_, fun _ => rfl⟩
    intro i hi
    obtain ⟨hi, np⟩ := Finset.mem_filter.mp hi
    exact (hs i hi).resolve_left np
  have e : f = g + l := by
    funext x
    rw [eq]
    exact (Finset.sum_filter_add_sum_filter_not s P _).symm
  have join : translateSpan f = translateSpan g ⊔ translateSpan l := by
    apply le_antisymm
    · rw [translateSpan_le, e]
      intro x
      rw [map_add]
      exact Submodule.mem_sup.mpr
        ⟨_, rightTranslate_mem g x, _, rightTranslate_mem l x, rfl⟩
    · rw [sup_le_iff, translateSpan_le, translateSpan_le]
      exact ⟨rightTranslate_mem_of_mem (cut_mem s c eq P),
        rightTranslate_mem_of_mem (cut_mem s c eq _)⟩
  refine ⟨g, l, part pg ql d join,
    part ql pg (fun i q p => d i p q) (join.trans (sup_comm ..)), e, join,
    Submodule.disjoint_def.mpr (fun _ hg hl => ?_)⟩
  exact (pg.carries.on_span hg).eq_zero (ql.carries.on_span hl) d

end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

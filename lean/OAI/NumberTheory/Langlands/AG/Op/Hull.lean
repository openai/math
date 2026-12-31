module

public import OAI.NumberTheory.Langlands.AG.Op.Gallery
public import OAI.NumberTheory.Langlands.AG.Op.HomogeneousPart
import OAI.NumberTheory.Langlands.AG.A.PartMul

/-! # Polynomial envelopes of positive cohomology -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op

variable {σ : Type}

inductive Form : ℤ → MvPolynomial σ ℚ → Prop
  | zero i : Form i 0
  | scalar (x : ℚ) : Form 0 (MvPolynomial.C x)
  | add {i p q} : Form i p → Form i q → Form i (p + q)
  | step {i p} (j : σ) : Form i p → Form (i+1) (p * MvPolynomial.X j)

lemma Form.negative {i} {p : MvPolynomial σ ℚ} (h : Form i p) (hi : i < 0) : p = 0 := by
  induction h with
  | zero => rfl
  | scalar => omega
  | add _ _ a b => rw [a hi,b hi,zero_add]
  | step _ _ a => rw [a (by omega), zero_mul]

lemma form_induction {P : MvPolynomial σ ℚ → Prop} (p : MvPolynomial σ ℚ)
    (atom : ∀ i p, Form i p → P p)
    (add : ∀ p q, P p → P q → P (p+q)) : P p := by
  refine MvPolynomial.induction_on' p ?_ add
  have h := MvPolynomial.induction_on_monomial
    (motive := fun p : MvPolynomial σ ℚ => ∃ i, Form i p) (fun x => ⟨_, .scalar x⟩)
    (fun p j h => (h.elim fun i hi => ⟨_,.step j hi⟩))
  exact fun u a => (h u a).elim fun i => atom i _

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [Limits.HasPullbacks C]
  {T : C} {v : σ → A T}

lemma Form.degree (hv : ∀ j, (v j).HasDegree 1)
    {i} {p : MvPolynomial σ ℚ} (h : Form i p) :
    (MvPolynomial.aeval v p).HasDegree i := by
  induction h with
  | zero => rw [map_zero]; exact (graded _ _).zero_mem
  | scalar x =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact (graded _ _).smul_mem _ (unit_degree _)
  | add _ _ a b => rw [map_add]; exact (graded _ _).add_mem a b
  | step j _ a =>
    rw [map_mul,MvPolynomial.aeval_X, ← scale_coh]
    exact a.thenAs (hv j) _

lemma poly_fin (hv : ∀ j, (v j).HasDegree 1) (p : MvPolynomial σ ℚ) :
    MvPolynomial.aeval v p ∈ finiteSpan _ :=
  form_induction p (fun _ _ h => (h.degree hv).fin)
    (fun _ _ a b => by rw [map_add]; exact (finiteSpan _).add_mem a b)

variable [GradeLaw C] [HomogeneousSeeds C]

lemma poly_part (hv : ∀ j, (v j).HasDegree 1) (p : MvPolynomial σ ℚ) (i : ℤ) :
    ∃ q, Form i q ∧ (MvPolynomial.aeval v p).part i = MvPolynomial.aeval v q := by
  induction p using form_induction
  case atom j p h =>
    by_cases e : i = j
    · exact e.symm ▸ ⟨_, h,(h.degree hv).part_self (.id _)⟩
    · exact ⟨_, .zero i, by rw [(h.degree hv).part_zero (.id _) e,map_zero]⟩
  case add p q a b =>
    obtain ⟨_,h,e⟩ := a
    obtain ⟨_,g,f⟩ := b
    exact ⟨_, .add h g, by rw [map_add,part_add (.id _),e,f,map_add]⟩

structure Envelope (v : σ → A T) : Prop where
  one j : (v j).HasDegree 1
  injective : Function.Injective (MvPolynomial.aeval (R := ℚ) v)
  span {i} {x : A T} : x.HasDegree i → x ∈ (MvPolynomial.aeval (R := ℚ) v).range

namespace Envelope
variable (h : Envelope v)
include h

omit [GradeLaw C] [HomogeneousSeeds C] in
lemma bij : Set.BijOn (MvPolynomial.aeval (R := ℚ) v) Set.univ (finiteSpan (𝟙 T)) := by
  have hle : finiteSpan _ ≤ (MvPolynomial.aeval (R := ℚ) v).range.toSubmodule :=
    Submodule.span_le.mpr (by rintro _ ⟨i,hi⟩; exact h.span hi)
  refine ⟨fun p _ => poly_fin h.one p,h.injective.injOn,fun x hx => ?_⟩
  obtain ⟨p,e⟩ := hle hx
  exact ⟨p,trivial,e⟩

lemma parts (x : A T) (i : ℤ) :
    ∃ p, Form i p ∧ MvPolynomial.aeval v p = x.part i := by
  have hd := x.part_degree (.id _) i
  obtain ⟨q,e⟩ := h.span hd
  change MvPolynomial.aeval v q = _ at e
  obtain ⟨p,hp,ep⟩ := poly_part h.one q i
  exact ⟨p,hp, by rw [← ep,e,hd.part_self (.id _)]⟩

lemma neg (x : A T) (i : ℤ) (hi : i < 0) : x.part i = 0 := by
  obtain ⟨p,hp,e⟩ := h.parts x i
  rw [← e,hp.negative hi,map_zero]

lemma lead {x : A T} (hx : x ≠ 0) :
    ∃ i : ℕ, x.part i ≠ 0 ∧ ∀ j : ℕ, j < i → x.part j = 0 := by
  classical
  have z : ∃ i : ℕ, x.part i ≠ 0 := by
    by_contra! hn
    apply hx
    refine part_ext (.id _) (fun i => ?_)
    rw [zero_part (.id _)]
    cases i with
    | ofNat => exact hn _
    | negSucc => exact h.neg _ _ (by omega)
  exact ⟨_,Nat.find_spec z,fun _ hj => not_not.mp (Nat.find_min z hj)⟩

lemma prod_ne {x y : A T} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  obtain ⟨i,hi,zi⟩ := h.lead hx
  obtain ⟨j,hj,zj⟩ := h.lead hy
  obtain ⟨p,-,ep⟩ := h.parts x i
  obtain ⟨q,-,eq⟩ := h.parts y j
  intro e
  have he := A.part_mul x y (h.neg x) (h.neg y) (i+j)
  rw [Finset.sum_eq_single (i,j)] at he
  · rw [e,zero_part (.id _), ← ep, ← eq, ← map_mul] at he
    rcases mul_eq_zero.mp (h.injective (he.symm.trans (map_zero _).symm)) with rfl|rfl
    · exact hi (ep.symm.trans (map_zero _))
    · exact hj (eq.symm.trans (map_zero _))
  · rintro ⟨a,b⟩ z ne
    have := Finset.mem_antidiagonal.mp z
    rcases lt_or_ge a i with h|h
    · rw [zi _ h,zero_mul]
    · rw [zj _ (by grind),mul_zero]
  · simp

lemma domain : IsDomain (A T) := by
  have := h.injective.nontrivial
  have : NoZeroDivisors (A T) := ⟨fun e => by
    by_contra! n
    exact h.prod_ne n.1 n.2 e⟩
  exact NoZeroDivisors.to_isDomain _

end Envelope
end OAI.NumberTheory.Langlands.AG.Op

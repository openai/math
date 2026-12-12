import OAI.Geometry.Skein.Lee.FilteredComplex

/-!
A matching of basis states along nonzero differential entries gives a graded contraction away from
isolated states.
-/

/-! ## Isolated-state calculus (Lee part of the movie algebra) -/

namespace OAI.Geometry.Skein.Lee.Contraction

noncomputable section

open scoped Classical Matrix BigOperators

variable {I J K : Type*}

def Isolated (d : Matrix I I ℂ) (s : I) := (∀ i, d i s = 0) ∧ (∀ j, d s j = 0)

lemma zero (i : I) : Isolated 0 i := ⟨fun _ => rfl, fun _ => rfl⟩

section
variable [Fintype I]

lemma Isolated.incoming {d : Matrix I I ℂ} {s : I} (h : Isolated d s) (f : Matrix I J ℂ) (j)
    : (d*f) s j = 0 := by simp [Matrix.mul_apply,h.2]

lemma Isolated.outgoing {d : Matrix I I ℂ} {s : I} (h : Isolated d s) (f : Matrix J I ℂ) (j)
    : (f*d) j s = 0 := by simp [Matrix.mul_apply,h.1]

def projector (d : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.diagonal fun i => if Isolated d i then 1 else 0

def IsContraction (d : Matrix I I ℂ) (H : Matrix I I ℂ) :=
  d*H + H*d + projector d = (1 : Matrix I I ℂ)

def HasContraction (d : Matrix I I ℂ) : Prop := ∃ H, IsContraction d H

lemma projector_left (d : Matrix I I ℂ) (f : Matrix I J ℂ) (i) (j) :
    (projector d * f) i j = if Isolated d i then f i j else 0 := by
  rw [projector, Matrix.diagonal_mul]
  split <;> simp

variable [Fintype J] [Fintype K]
variable {d : Matrix I I ℂ} {e : Matrix J J ℂ} {c : Matrix K K ℂ}
variable {f : Matrix K I ℂ} {g : Matrix I J ℂ}

omit [Fintype J] [Fintype K] in
lemma mul_projector_sum (d : Matrix I I ℂ) (f : Matrix K I ℂ) (g : Matrix I J ℂ) (k j) :
    (f * (projector d * g)) k j =
      ∑ i ∈ Finset.univ.filter (Isolated d), f k i * g i j := by
  rw [Matrix.mul_apply]; simp [projector_left, mul_ite, Finset.sum_filter]

lemma compose_on_isolated
    (hd : HasContraction d) (hf : c*f = f*d) (hg : d*g = g*e)
    {k j} (hk : Isolated c k) (hj : Isolated e j) :
    (f*g) k j = ∑ i ∈ Finset.univ.filter (Isolated d), f k i * g i j := by
  obtain ⟨H, hH⟩ := hd
  calc
    _ = (f * (d*H + H*d + projector d) * g) k j := by
      rw [hH, Matrix.mul_one]
    _ = (c * (f * H * g) + (f * H * g) * e + f * (projector d * g)) k j := by
      simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hf]
      simp only [Matrix.mul_assoc, hg]
    _ = _ := by
      rw [Matrix.add_apply, Matrix.add_apply, hk.incoming, hj.outgoing, zero_add, zero_add]
      exact mul_projector_sum d f g k j

end

variable {P : Type} [PartialOrder P]

def RespectsOrder (φ : I → P) (ψ : J → P) (f : Matrix J I ℂ) :=
  ∀ ⦃i j⦄, f j i ≠ 0 → φ i ≤ ψ j

def gradedPart (φ : I → P) (ψ : J → P) (f : Matrix J I ℂ) :=
  Matrix.of fun j i => if ψ j = φ i then f j i else 0

omit [PartialOrder P] in
lemma gradedPart_const {p : P} (f : Matrix J I ℂ) :
    gradedPart (fun _ => p) (fun _ => p) f = f := by ext; simp [gradedPart]

variable {φ : I → P} {ψ : J → P} {θ : K → P} {f : Matrix J I ℂ} {g : Matrix K J ℂ}

lemma RespectsOrder.mul [Fintype J] (hg : RespectsOrder ψ θ g) (hf : RespectsOrder φ ψ f) :
    RespectsOrder φ θ (g*f) := by
  intro i k n
  obtain ⟨j, _, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  rcases mul_ne_zero_iff.mp nz with ⟨u, v⟩
  exact le_trans (hf v) (hg u)

lemma gradedPart_mul [Fintype J] (hg : RespectsOrder ψ θ g) (hf : RespectsOrder φ ψ f) :
    gradedPart φ θ (g*f) = gradedPart ψ θ g * gradedPart φ ψ f := by
  ext k i
  simp only [gradedPart, Matrix.of_apply, Matrix.mul_apply]
  by_cases v : θ k = φ i
  · rw [ite_eq_left v]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : g k j * f j i = 0
    · rcases mul_eq_zero.mp h with z|z <;> simp [z]
    have hj : φ i = ψ j := le_antisymm (hf (mul_ne_zero_iff.mp h).2)
        ((hg (mul_ne_zero_iff.mp h).1).trans (le_of_eq v))
    rw [ite_eq_left (v.trans hj), ite_eq_left hj.symm]
  rw [ite_eq_right v]
  symm
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases l : θ k = ψ j
  · rw [ite_eq_right (mt l.trans v), mul_zero]
  · rw [ite_eq_right l, zero_mul]

structure Filtration (P : Type) [PartialOrder P] (d : Matrix I I ℂ) where
  grade : I → P
  respectsOrder : RespectsOrder grade grade d

variable {d : Matrix I I ℂ} {e : Matrix J J ℂ} {n : Matrix K K ℂ}
namespace Filtration

variable (m : Filtration P d)

abbrev gradedDifferential := gradedPart m.grade m.grade d

def gradedIsolated := Isolated m.gradedDifferential

abbrev hasGradedContraction [Fintype I] := HasContraction m.gradedDifferential

end Filtration

/-- A claim about lee coefficients at isolated states (optionally in a filtration by positions
at persistent crossings). -/
structure SupportPattern (I J : Type*) where
  possible : I → J → Prop
  pivots : I → J → Prop

variable (r : Filtration P d) (s : Filtration P e) (t : Filtration P n) (p : SupportPattern I J)
  (q : SupportPattern J K)

structure SupportPattern.Valid (f : Matrix J I ℂ) : Prop where
  respectsOrder : RespectsOrder r.grade s.grade f
  support {i j} : r.gradedIsolated i → s.gradedIsolated j → r.grade i = s.grade j → f j i ≠ 0 → p.possible i j
  result {i j} : r.gradedIsolated i → s.gradedIsolated j → r.grade i = s.grade j → p.pivots i j → f j i = 1

namespace SupportPattern

def comp : SupportPattern I K where
  possible i k := ∃ j, s.grade j = r.grade i ∧ s.gradedIsolated j ∧ p.possible i j ∧ q.possible j k
  pivots i k := ∃ j, s.grade j = r.grade i ∧ s.gradedIsolated j ∧ p.pivots i j ∧ q.pivots j k ∧
    ∀ m, s.grade m = r.grade i → s.gradedIsolated m → p.possible i m → q.possible m k → m = j

variable {r s t p q}

lemma Valid.summed [Fintype I] [Fintype J] [Fintype K]
    (z : Valid r s p f) (u : Valid s t q g)
    (cf : e*f = f*d) (cg : n*g = g*e) (x : s.hasGradedContraction)
    {i k} (b : r.gradedIsolated i) (c : t.gradedIsolated k) (l : r.grade i = t.grade k) :
    (g*f) k i = ∑ j ∈ Finset.univ.filter s.gradedIsolated,
     (if s.grade j = r.grade i then g k j * f j i else 0) := by
  have h : (g*f) k i = gradedPart r.grade t.grade (g*f) k i := (ite_eq_left l.symm).symm
  have cf' :
      s.gradedDifferential * gradedPart r.grade s.grade f = gradedPart r.grade s.grade f *
        r.gradedDifferential := by
    unfold Filtration.gradedDifferential
    rw [← gradedPart_mul s.respectsOrder z.respectsOrder, ← gradedPart_mul z.respectsOrder
        r.respectsOrder, cf]
  have cg' :
      t.gradedDifferential * gradedPart s.grade t.grade g = gradedPart s.grade t.grade g *
        s.gradedDifferential := by
    unfold Filtration.gradedDifferential
    rw [← gradedPart_mul t.respectsOrder u.respectsOrder, ← gradedPart_mul u.respectsOrder
        s.respectsOrder, cg]
  rw [h, gradedPart_mul u.respectsOrder z.respectsOrder, compose_on_isolated x cg' cf' c b]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases v : s.grade j = r.grade i
  · simp [gradedPart, l, v]
  simp [gradedPart, v]

lemma Valid.mul [Fintype I] [Fintype J] [Fintype K]
    (z : Valid r s p f) (u : Valid s t q g)
    (x : s.hasGradedContraction) (cf : e*f = f*d) (cg : n*g = g*e) :
    Valid r t (comp r s p q) (g*f) where
  respectsOrder := u.respectsOrder.mul z.respectsOrder
  support := by
    intro i k b c l n
    rw [z.summed u cf cg x b c l] at n
    obtain ⟨j, jh, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    have jh := (Finset.mem_filter.mp jh).2
    split at n; swap; · exact False.elim (n rfl)
    rename_i h
    exact ⟨j, h, jh, z.support b jh h.symm (mul_ne_zero_iff.mp n).2, u.support jh c (h.trans l)
      (mul_ne_zero_iff.mp n).1⟩
  result := by
    intro i k b c l g
    rw [z.summed u cf cg x b c l]
    obtain ⟨j, h, jh, P, Q, y⟩ := g
    rw [Finset.sum_eq_single_of_mem j (by simp [jh])]
    · rw [ite_eq_left h, z.result b jh h.symm P, u.result jh c (h.trans l) Q, mul_one]
    intro m mh n'
    split <;> rename_i w
    · by_contra o
      have mh := (Finset.mem_filter.mp mh).2
      exact n' (y m w mh (z.support b mh w.symm (mul_ne_zero_iff.mp o).2)
        (u.support mh c (w.trans l) (mul_ne_zero_iff.mp o).1))
    · rfl

end SupportPattern

end

end OAI.Geometry.Skein.Lee.Contraction

namespace OAI.Geometry.Skein.Lee.Contraction

noncomputable section

open scoped Classical Matrix BigOperators

variable {I : Type*}
variable (d : Matrix I I ℂ)

structure PerfectMatching (lower : I → Prop) : Prop where
  outgoing (i) (l : lower i) (m : ¬Isolated d i) :
    ∃! j, ¬lower j ∧ d j i ≠ 0
  incoming (i) (u : ¬lower i) (m : ¬Isolated d i) :
    ∃! j, lower j ∧ d i j ≠ 0

variable (low : I → Prop)

private def reverseMatching : Matrix I I ℂ :=
  Matrix.of fun i j => if low i ∧ ¬ low j then (d j i)⁻¹ else 0

variable [Fintype I]

private def contractionOperator :=
  d * reverseMatching d low + reverseMatching d low * d + projector d - (1 : Matrix I I ℂ)

variable {d low}

private lemma colIsolated {i : I} (t : Isolated d i) (j) (low : I → Prop) :
    contractionOperator d low j i = 0 := by
  simp only [contractionOperator, projector, Matrix.sub_apply, Matrix.add_apply, t.outgoing,
    Matrix.mul_apply]
  rw [Finset.sum_eq_zero]
  · by_cases v : j = i
    · subst j
      simp [t]
    simp [Matrix.diagonal_apply_ne _ v, Matrix.one_apply_ne v]
  intro k _
  simp [reverseMatching, t.2]

private lemma colLow {i : I} (p : PerfectMatching d low) (l : low i) (j) :
    contractionOperator d low j i = 0 := by
  by_cases m : Isolated d i
  · exact colIsolated m _ _

  obtain ⟨k, ⟨u, N⟩, h⟩ := p.outgoing i l m
  change ∀ y, _ → y = k at h
  have clear : (d*reverseMatching d low) j i = 0 := by
    simp [Matrix.mul_apply, reverseMatching, l]
  rw [contractionOperator, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, clear,
      Matrix.mul_apply,
    Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · by_cases z : j = i
    · subst j
      simp [reverseMatching, N, projector, m, l, u]
    rw [projector, Matrix.diagonal_apply_ne _ z, Matrix.one_apply_ne z, add_zero,
      sub_zero, zero_add]
    by_cases t : low j; swap
    · simp [reverseMatching, t]
    have H := (p.incoming k u (fun g => N (g.2 _))).unique (y₁ := j) (y₂ := i)
    have g : d k j = 0 := by
      by_contra W
      exact z (H (show low j ∧ d k j ≠ 0 from ⟨t, W⟩) ⟨l, N⟩)
    simp [reverseMatching, g]
  intro v _ q
  by_cases b : low v
  · simp [reverseMatching, b]
  have : d v i = 0 := Classical.byContradiction fun nz => q (h _ ⟨b, nz⟩)
  simp [this]

lemma PerfectMatching.hasContraction (p : PerfectMatching d low) (Z : d*d = 0) :
    HasContraction d := by
  have le : projector d * d = 0 := by
    ext
    rw [projector_left]
    split
    · exact (‹Isolated _ _›.2 _)
    · rfl
  have ri : d * projector d = 0 := by
    ext i j
    rw [projector, Matrix.mul_diagonal]
    by_cases h : Isolated d j
    · rw [h.1]; simp
    simp [h]
  let u := contractionOperator d low
  have move : d * u = u * d := by
    simp only [u, contractionOperator, mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, le, ri,
      ← mul_assoc, Z, zero_mul, add_zero, zero_add]
    rw [mul_assoc (reverseMatching d low), Z, mul_zero, add_zero]
  refine ⟨_, sub_eq_zero.mp (show u = 0 from ?_)⟩
  ext j i
  by_cases h : low i
  · exact colLow p h _
  by_cases v : Isolated d i
  · exact colIsolated v j low
  obtain ⟨k, ⟨l, n⟩, _⟩ := p.incoming i h v
  have q : (u*d) j k = 0 := by
    rw [← move, Matrix.mul_apply, Finset.sum_eq_zero]
    exact fun x _ => mul_eq_zero_of_right _ (colLow p l x)
  suffices a : u j i * d i k = 0 from (mul_eq_zero.mp a).resolve_right n
  rw [← q, Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro b _ t
  by_cases m : low b
  · exact mul_eq_zero_of_left (colLow p m _) _
  by_cases z : d b k = 0
  · simp [z]
  exact False.elim (t ((p.outgoing k l (fun r => n (r.1 _))).unique
      (show ¬ low b ∧ d b k ≠ 0 from ⟨m, z⟩) (y₂ := i) ⟨h, n⟩))

def Matched (d : Matrix I I ℂ) : Prop := ∃ low, PerfectMatching d low

lemma Matched.hasContraction (m : Matched d) (Z : d*d = 0) : HasContraction d :=
  let ⟨_, p⟩ := m
  p.hasContraction Z

lemma Matched.gradedContraction {P : Type} [PartialOrder P] {m : Filtration P d}
    (p : Matched m.gradedDifferential)
    (Z : d*d = 0) : m.hasGradedContraction := p.hasContraction (by
  unfold Filtration.gradedDifferential
  rw [← gradedPart_mul m.respectsOrder m.respectsOrder, Z]
  ext; simp [gradedPart])

end

end OAI.Geometry.Skein.Lee.Contraction

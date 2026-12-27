module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.GeometryDisk

/-!
# Geometric estimates for pencils

Interpolation and Bézout.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P2.Pencil
variable (P : Pencil)

/-- A section `s` with primitive integral coefficients at `v` of degree `n`. -/
structure Primitive (v : AbsPlace) (n : ℕ) (s : P.USec) : Prop where
  pure : s.Pure (fun _ => n)
  ne : s ≠ 0
  root_eq : P.root v s = 0

/-- Additionally prescribes exact vanishing on a finite set `T`.
Residual zeros avoid even the reductions of `T`. -/
structure Prescribed (v : AbsPlace) (n : ℕ) (T : Finset P.Point) (D : P.Point →₀ ℕ)
    (s : P.USec) : Prop extends P.Primitive v n s where
  eq (x) : x ∈ T → s.zeros x = D x
  avoid (x) : x ∈ T → ∀ y ∈ s.zeros.support, y ∉ T → P.contact v x y = 0

/-- Interpolation law over a place. -/
def Interpolates (v : AbsPlace) (C : ℕ) : Prop :=
  ∀ (n : ℕ) (T : Finset P.Point) (D : P.Point →₀ ℕ),
    D.support ⊆ T → D.sum (fun _ k => k) + C ≤ n * P.deg →
      ∃ s, P.Prescribed v n T D s

def SeparateRed (v : AbsPlace) (T T' : Finset P.Point) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T', x ≠ y ∧ P.contact v x y = 0

/-- A section with integral coefficients at `v`. -/
def WholeAt (v : AbsPlace) (s : P.USec) : Prop :=
  ∀ m, v.abs (s.uni m) ≤ 1

/-- Bézout law for a pair whose zeros have disjoint reductions. -/
def Bezout (v : AbsPlace) : Prop :=
  ∀ (n : ℕ) (s t : P.USec), P.Primitive v n s → P.Primitive v n t →
    P.SeparateRed v s.zeros.support t.zeros.support →
    ∀ᶠ k : ℕ in atTop, ∀ f : P.USec, f.Pure (fun _ => k) → P.WholeAt v f →
      ∃ g h : P.USec, f = s * g + t * h ∧ g.Pure (fun _ => k - n) ∧
        h.Pure (fun _ => k - n) ∧ P.WholeAt v g ∧ P.WholeAt v h

lemma Primitive.wholeAt {P : Pencil} {v : AbsPlace} {n : ℕ} {s : P.USec}
    (h : P.Primitive v n s) : P.WholeAt v s :=
  (P.root_nonneg_iff v h.ne).mp (le_of_eq h.root_eq.symm)

section Pair

variable {P} {v : AbsPlace} {C : ℕ}

lemma Prescribed.mem_of_mem {n : ℕ} {T : Finset P.Point} {D : P.Point →₀ ℕ} {s : P.USec}
    (h : P.Prescribed v n T D s)
    {x : P.Point} (hx : x ∈ T) (hx' : x ∈ s.zeros.support) : x ∈ D.support := by
  rwa [Finsupp.mem_support_iff, ← h.eq x hx, ← Finsupp.mem_support_iff]

lemma Interpolates.pair (h : P.Interpolates v C)
    (hsym : ∀ x y, P.contact v x y = P.contact v y x)
    (n : ℕ) (T : Finset P.Point) (D E : P.Point →₀ ℕ)
    (hD : D.support ⊆ T) (hE : E.support ⊆ T)
    (hDC : D.sum (fun _ k => k) + C ≤ n * P.deg)
    (hEC : E.sum (fun _ k => k) + C ≤ n * P.deg)
    (hsep : P.SeparateRed v D.support E.support) :
    ∃ s t : P.USec, P.Prescribed v n T D s ∧ P.Prescribed v n T E t ∧
      P.SeparateRed v s.zeros.support t.zeros.support := by
  classical
  obtain ⟨s,hs⟩ := h n T D hD hDC
  obtain ⟨t,ht⟩ := h n (T ∪ s.zeros.support) E (hE.trans Finset.subset_union_left) hEC
  refine ⟨s,t,hs, ⟨ht.toPrimitive, fun x hx => ht.eq x (Finset.mem_union_left _ hx), ?_⟩, ?_⟩
  · intro x hx y hy hy'
    apply ht.avoid x (Finset.mem_union_left _ hx) y hy
    intro hy₀
    exact hy' (hE (ht.mem_of_mem hy₀ hy))
  · intro x hx y hy
    by_cases hy' : y ∈ T ∪ s.zeros.support
    · have hyE := ht.mem_of_mem hy' hy
      by_cases hx' : x ∈ T
      · exact hsep x (hs.mem_of_mem hx' hx) y hyE
      · exact ⟨ne_of_mem_of_not_mem (hE hyE) hx' |>.symm,
          (hsym x y).trans (hs.avoid y (hE hyE) x hx hx')⟩
    · have hx' := Finset.mem_union_right T hx
      exact ⟨ne_of_mem_of_not_mem hx' hy',ht.avoid x hx' y hy hy'⟩

end Pair

end BSD.P2.Pencil

end OAI.NumberTheory.BirchSwinnertonDyer

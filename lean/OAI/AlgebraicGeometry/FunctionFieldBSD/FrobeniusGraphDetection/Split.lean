module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Adapt
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Spec

/-!
# Bases splitting the corner filtration
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

variable (s : Stage k C q)

namespace Stage

include s in
lemma pos : 0 < q := by
  have := s.q_ge
  omega

lemma mem_fil {x : ι → C} {n} : x ∈ s.fil n ↔ ∀ i, x i ∈ s.J^n := by
  simp [fil, Submodule.mem_pi]

lemma fil_zero : s.fil (ι := ι) 0 = ⊤ := by
  ext; simp [mem_fil]

lemma fil_end : s.fil (ι := ι) q = ⊥ := by
  ext; simp [mem_fil, s.J_pow, funext_iff]

lemma J_anti {m n : ℕ} (h : m ≤ n) : s.J^n ≤ s.J^m :=
  Ideal.pow_le_pow_right h

lemma fil_anti : Antitone (s.fil (ι := ι)) :=
  fun _ _ h _ hx => s.mem_fil.mpr (fun i => s.J_anti h (s.mem_fil.mp hx i))

lemma mul_fil {x : ι → C} {c : C} {m n : ℕ} (hc : c ∈ s.J^m) (hx : x ∈ s.fil n) :
    c • x ∈ s.fil (m+n) := by
  rw [mem_fil, pow_add]
  exact fun i => Ideal.mul_mem_mul hc (s.mem_fil.mp hx i)

lemma zeta_fil (z : s.Z) (x : ι → C) :
    s.zeta z • x ∈ s.fil (s.wt z) :=
  s.mul_fil (n := 0) (s.zeta_mem z) (by simp [fil_zero])

end Stage

/-- A weighted basis splitting the corner filtration. -/
structure Split (ι : Type) where
  Idx : Type
  [fin : Fintype Idx]
  b : Basis Idx k (ι → C)
  wt : Idx → ℕ
  fil : ∀ n, Coord b (s.fil n) (fun a => n ≤ wt a)

attribute [instance] Split.fin

namespace Split

variable {s}

lemma wt_lt (d : Split s ι) (a : d.Idx) : d.wt a < q := by
  by_contra! he
  apply d.b.ne_zero a
  simpa [s.fil_end] using (d.fil q).basis he

abbrev Splits (d : Split s ι) (P : Submodule k (ι → C)) : Prop :=
  Coord d.b P (fun a => d.b a ∈ P)

variable {P Q : Submodule k (ι → C)}

/-- Use an adapted basis. -/
def ofAdapt (a : Adapt (Adapt.constraints s.fil P Q)) : Split s ι where
  Idx := a.Idx
  b := a.b
  wt i := Adapt.weight s.fil (a.b i)
  fil n := (a.ok _ (.inr (.inr ⟨n, rfl⟩))).congr (fun i =>
    (Adapt.le_weight s.fil s.fil_zero s.fil_end s.fil_anti (a.b.ne_zero i)).symm)

lemma ofAdapt_splits (a : Adapt (Adapt.constraints s.fil P Q)) :
    (ofAdapt a).Splits P ∧ (ofAdapt a).Splits Q :=
  ⟨a.ok P (.inl rfl), a.ok Q (.inr (.inl rfl))⟩

variable (s) [FiniteDimensional k C] [Fintype ι]

lemma pair (P Q : Submodule k (ι → C))
    (h : ∀ n, 1 ≤ n → n ≤ q →
      (P ⊔ s.fil n) ⊓ (Q ⊔ s.fil n) ≤ P ⊓ Q ⊔ s.fil n) :
    ∃ d : Split s ι, d.Splits P ∧ d.Splits Q := by
  obtain ⟨a⟩ := (Adapt.rich_pair _ _ _ s.fil_zero s.fil_end s.fil_anti h).adapt
  exact ⟨ofAdapt a, ofAdapt_splits a⟩

lemma single (P : Submodule k (ι → C)) : ∃ d : Split s ι, d.Splits P := by
  obtain ⟨d, hd, -⟩ := pair s P P (by simp)
  exact ⟨d, hd⟩

instance : Nonempty (Split s ι) := (single s ⊥).nonempty

end Split
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

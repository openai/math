module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Field.Rat

/-!
# Homology bookkeeping

Avoiding quotient types: we work with representative complexes, typically
submodules (chain admissibility conditions for higher Chow). An equivalence
is a chain map that induces bijective homology map, spelled out without the
quotient. Vertex count n=t+1 indexing plus a degree 0 (t=-1) makes next
differentials convenient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

/-- Raw chain complex data. Differentials given on all chains
but possibly erroneous off the specified submodules. -/
structure Tape (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module ℚ (V n)] where
  chain (n : ℕ) : Submodule ℚ (V n)
  d {n : ℕ} : V (n+1) →ₗ[ℚ] V n

namespace Tape

variable {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module ℚ (V n)]
    {W : ℕ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module ℚ (W n)]
    {U : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, Module ℚ (U n)]
    {C : Tape V} {D : Tape W} {E : Tape U}
    {f : ∀ n, V n →ₗ[ℚ] W n} {g : ∀ n, W n →ₗ[ℚ] U n} {n t : ℕ}

variable (C D f)

/-- Complex, concentrated in positive degrees/t=0 onwards. -/
structure Laws : Prop where
  bottom : C.chain 0 = ⊥
  next {n : ℕ} {x} : x ∈ C.chain (n+1) → C.d x ∈ C.chain n
  sq {n : ℕ} {x} : x ∈ C.chain (n+2) → C.d (C.d x) = 0

structure Map : Prop where
  mem {n : ℕ} {x} : x ∈ C.chain n → f n x ∈ D.chain n
  comm {n : ℕ} {x} : x ∈ C.chain (n+1) → D.d (f _ x) = f _ (C.d x)

structure Bij : Prop extends C.Map D f where
  ker {n : ℕ} {x} : x ∈ C.chain n → f _ x = 0 → x = 0
  surj {n : ℕ} {y} : y ∈ D.chain n → ∃ x ∈ C.chain n, f _ x = y

/-- Cycles in degree t. (t = number of vertices minus one.) -/
def z (t : ℕ) : Submodule ℚ (V (t+1)) := C.chain (t+1) ⊓ C.d.ker

/-- Boundaries in degree t. -/
def b (t : ℕ) : Submodule ℚ (V (t+1)) := (C.chain (t+2)).map C.d

/-- Surjective on homology (when a chain map). -/
def Onto (t : ℕ) : Prop :=
  ∀ ⦃y⦄, y ∈ D.z t → ∃ x ∈ C.z t, y - f _ x ∈ D.b t

/-- Induces bijection on homology in degree t. -/
structure Equi (t : ℕ) : Prop extends C.Map D f where
  inj {x} : x ∈ C.z t → f _ x ∈ D.b t → x ∈ C.b t
  onto : C.Onto D f t

variable {C D f} {x : V (t+1)}

lemma mem_z : x ∈ C.z t ↔ x ∈ C.chain (t+1) ∧ C.d x = 0 := Iff.rfl
lemma mem_b : x ∈ C.b t ↔ ∃ w ∈ C.chain (t+2), C.d w = x := Iff.rfl

lemma Laws.incl (h : C.Laws) : C.b t ≤ C.z t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨h.next hx, h.sq hx⟩

lemma Map.z (hf : C.Map D f) (hx : x ∈ C.z t) : f _ x ∈ D.z t :=
  ⟨hf.mem hx.1, show D.d _ = _ by rw [hf.comm hx.1, (mem_z.mp hx).2, map_zero]⟩

lemma Map.b (hf : C.Map D f) (hx : x ∈ C.b t) : f _ x ∈ D.b t := by
  obtain ⟨x, hx, rfl⟩ := hx
  exact ⟨_, hf.mem hx, hf.comm hx⟩

lemma Bij.of_z (h : C.Bij D f) (hc : C.Laws) (hx : x ∈ C.chain (t+1))
    (hz : f _ x ∈ D.z t) : x ∈ C.z t :=
  ⟨hx, h.ker (hc.next hx) <| (h.comm hx).symm.trans (mem_z.mp hz).2⟩

lemma Bij.equi (h : C.Bij D f) (hc : C.Laws) (t : ℕ) : C.Equi D f t where
  toMap := h.toMap
  inj {x} hx hb := by
    obtain ⟨y, hy, e⟩ := hb
    obtain ⟨w, hw, rfl⟩ := h.surj hy
    exact ⟨w, hw, sub_eq_zero.mp <| h.ker ((C.chain _).sub_mem (hc.next hw) hx.1)
      (by rw [map_sub, ←h.comm hw, e, sub_self])⟩
  onto y hy := by
    obtain ⟨x, hx, rfl⟩ := h.surj hy.1
    exact ⟨x, h.of_z hc hx hy, by simp⟩

variable {r : ∀ n, V n →ₗ[ℚ] U n}

lemma Onto.comp (hf : C.Onto D f t) (hg : D.Onto E g t) (h : D.Map E g)
    (e : ∀ x ∈ C.chain (t+1), g _ (f _ x) = r _ x) : C.Onto E r t := by
  intro z hz
  obtain ⟨y, hy, hy'⟩ := hg hz
  obtain ⟨x, hx, hx'⟩ := hf hy
  refine ⟨x, hx, ?_⟩
  simpa [map_sub, e x hx.1] using (E.b t).add_mem hy' (h.b hx')

lemma Equi.comp (hf : C.Equi D f t) (hg : D.Equi E g t) (h : C.Map E r)
    (e : ∀ x ∈ C.chain (t+1), g _ (f _ x) = r _ x) : C.Equi E r t where
  toMap := h
  onto := hf.onto.comp hg.onto hg.toMap e
  inj {x} hx hb := hf.inj hx <| hg.inj (hf.toMap.z hx) <| by rwa [e x hx.1]

lemma Equi.left (hf : C.Map D f) (hg : D.Equi E g t) (hr : C.Equi E r t)
    (e : ∀ x ∈ C.chain (t+1), g _ (f _ x) = r _ x) : C.Equi D f t where
  toMap := hf
  onto y hy := by
    obtain ⟨x, hx, hb⟩ := hr.onto (hg.toMap.z hy)
    exact ⟨x, hx, hg.inj ((D.z t).sub_mem hy (hf.z hx)) <| by rwa [map_sub, e x hx.1]⟩
  inj {x} hx hb := hr.inj hx <| by rw [←e x hx.1]; exact hg.toMap.b hb

lemma Onto.right (hf : C.Map D f) (hr : C.Onto E r t)
    (e : ∀ x ∈ C.chain (t+1), g _ (f _ x) = r _ x) : D.Onto E g t := by
  intro z hz
  obtain ⟨x, hx, hb⟩ := hr hz
  exact ⟨_, hf.z hx, by rwa [e x hx.1]⟩

lemma Equi.right (hf : C.Equi D f t) (hg : D.Map E g) (hr : C.Equi E r t)
    (e : ∀ x ∈ C.chain (t+1), g _ (f _ x) = r _ x) : D.Equi E g t where
  toMap := hg
  onto := hr.onto.right hf.toMap e
  inj {y} hy hb := by
    obtain ⟨x, hx, h⟩ := hf.onto hy
    have a := (E.b t).sub_mem hb (hg.b h)
    rw [map_sub, sub_sub_cancel, e x hx.1] at a
    simpa using (D.b t).add_mem h (hf.toMap.b (hr.inj hx a))

lemma map_comp (hf : C.Map D f) (hg : D.Map E g) :
    C.Map E (fun n => (g n).comp (f n)) where
  mem hx := hg.mem (hf.mem hx)
  comm hx := (hg.comm (hf.mem hx)).trans (congrArg _ (hf.comm hx))

end Tape

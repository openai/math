module

public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Finite frames helpers

Basis witness predicates for local calculations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace MHS

open Module Function

variable (R : Type) [CommRing R]
variable {I J M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- Family spanning a module. -/
def Spans (v : I → M) : Prop :=
  Submodule.span R (Set.range v) = ⊤

/-- Indicated family is a basis. -/
def Frames (v : I → M) : Prop :=
  ∃ b : Basis I R M, ∀ i, b i = v i

variable {R} {v : I → M} {w : J → N}

theorem spans_iff :
    Spans R v ↔ ∀ S : Submodule R M, (∀ i, v i ∈ S) → ∀ x, x ∈ S := by
  constructor
  · intro h S hs
    have : Submodule.span R (Set.range v) ≤ S :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hs i)
    rw [h] at this
    exact fun _ => this Submodule.mem_top
  · intro h
    exact eq_top_iff.mpr fun _ _ => h (Submodule.span R (Set.range v))
      (fun i => Submodule.subset_span ⟨i, rfl⟩) _

namespace Spans

theorem of_subsingleton (h : ∀ x : M, x = 0) : Spans R v :=
  spans_iff.mpr fun _ _ x => by rw [h x]; exact Submodule.zero_mem _

theorem mem (h : Spans R v) (S : Submodule R M) (hs : ∀ i, v i ∈ S) : ∀ x, x ∈ S :=
  spans_iff.mp h S hs

theorem induction (h : Spans R v) (P : M → Prop)
    (gen : ∀ i, P (v i)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : R) x, P x → P (c • x)) : ∀ x, P x := fun x =>
  (h.mem
    { carrier := {x | P x}
      zero_mem' := zero
      add_mem' := fun {x y} => add x y
      smul_mem' := smul }
    gen x : _)

theorem surjective (h : Spans R v) (f : N →ₗ[R] M) (e : ∀ i, ∃ x, f x = v i) :
    Surjective f :=
  h.mem (LinearMap.range f) e

theorem map (h : Spans R v) (f : M →ₗ[R] N) (onto : Surjective f)
    (e : ∀ i, ∃ j, f (v i) = w j) : Spans R w := by
  rw [spans_iff]
  intro S hS y
  obtain ⟨x, rfl⟩ := onto y
  change x ∈ S.comap f
  refine h.mem _ ?_ x
  intro i
  obtain ⟨j, ej⟩ := e i
  rw [Submodule.mem_comap, ej]
  exact hS j

end Spans

theorem frames_iff : Frames R v ↔ Spans R v ∧ LinearIndependent R v :=
  ⟨by
    rintro ⟨b, e⟩
    rw [← funext e]
    exact ⟨b.span_eq, b.linearIndependent⟩,
   fun h => ⟨Basis.mk h.2 h.1.ge, Basis.mk_apply _ _⟩⟩

namespace Frames

theorem spans (h : Frames R v) : Spans R v := (frames_iff.mp h).1

theorem linearIndependent (h : Frames R v) : LinearIndependent R v := (frames_iff.mp h).2

theorem reindex {v' : J → M} (h : Frames R v) (e : I ≃ J) (q : ∀ i, v i = v' (e i)) :
    Frames R v' := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b.reindex e, fun j => ?_⟩
  rw [Basis.reindex_apply, hb, q, Equiv.apply_symm_apply]

theorem equiv {w : I → N} (h : Frames R v) (f : M ≃ₗ[R] N) (q : ∀ i, f (v i) = w i) :
    Frames R w := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b.map f, fun i => by rw [Basis.map_apply, hb, q]⟩

theorem map {w : I → N} (h : Frames R v) (f : M →ₗ[R] N) (bij : Bijective f)
    (q : ∀ i, f (v i) = w i) : Frames R w :=
  h.equiv (.ofBijective f bij) q

theorem exists_linear (h : Frames R v) (w : I → N) :
    ∃ f : M →ₗ[R] N, ∀ i, f (v i) = w i := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b.constr R w, fun i => by rw [← hb, Basis.constr_basis]⟩

end Frames

theorem Spans.bijective {w : I → N} (h : Spans R v) (g : Frames R w) (f : M →ₗ[R] N)
    (q : ∀ i, f (v i) = w i) : Bijective f := by
  refine ⟨?_, g.spans.surjective f (fun i => ⟨_, q i⟩)⟩
  obtain ⟨l, hl⟩ := g.exists_linear v
  have left : LeftInverse l f := by
    refine h.induction (fun x => l (f x) = x) (by simp [q, hl]) (by simp) ?_ ?_
    · intro _ _ a b; simp [a, b]
    · intro _ _ a; simp [a]
  exact left.injective

variable [Fintype I]

theorem spans_iff_sum :
    Spans R v ↔ ∀ x : M, ∃ c : I → R, ∑ i, c i • v i = x := by
  simp only [← Submodule.mem_span_range_iff_exists_fun, Spans, eq_top_iff]
  exact ⟨fun h _ => h Submodule.mem_top, fun h x _ => h x⟩

theorem Spans.exists_sum (h : Spans R v) (x : M) :
    ∃ c : I → R, ∑ i, c i • v i = x :=
  spans_iff_sum.mp h x

theorem frames_iff_sum :
    Frames R v ↔ Spans R v ∧ (∀ c : I → R, ∑ i, c i • v i = 0 → ∀ i, c i = 0) := by
  rw [frames_iff, Fintype.linearIndependent_iff]

end MHS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

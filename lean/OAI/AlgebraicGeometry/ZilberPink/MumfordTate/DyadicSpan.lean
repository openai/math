module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.OrbitBounds
public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.SplitBasis

/-!
# Dyadic spans

An integral form up to an index bound.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open OAI.NumberTheory.Transcendence.PeriodRelations.Orbit Function

local notation "O" => ℤ_[2]

section Basis

variable {I : Type} [DecidableEq I] [Fintype I] (S : Summand I)
variable (A : Type) [CommRing A]

abbrev post : Matrix I S.s A := S.incl.map (Int.castRingHom A)
abbrev read : Matrix S.s I A := S.coord.map (Int.castRingHom A)

lemma read_post : read S A * post S A = 1 := by
  rw [read, post, ← Matrix.map_mul, S.coord_incl]
  exact Matrix.map_one _ (map_zero _) (map_one _)

lemma post_injective : Injective (post S A).mulVec := by
  have h x : read S A *ᵥ post S A *ᵥ x = x := by
    rw [mulVec_mulVec, read_post, one_mulVec]
  exact Function.LeftInverse.injective h

lemma post_mem (x) : post S A *ᵥ x ∈ S.over A := by
  rw [S.over_eq_range]
  exact ⟨_,rfl⟩

variable {A}

lemma post_read (x) :
    post S A *ᵥ read S A *ᵥ x = x ↔ x ∈ S.over A := by
  rw [mulVec_mulVec, post, read, ← Matrix.map_mul, S.mem_over_proj]
  rfl

end Basis

variable {I : Type} [DecidableEq I] [Fintype I] {T : Type*}

/-- Comparison between the span of a family and an integral summand. -/
structure OrbitSpan (v : T → I → O) (S : Summand I) (d : ℕ) : Prop where
  pos : 0 < d
  mem (t) : v t ∈ S.over O
  thick (x) : x ∈ S.over O → (d : O) • x ∈ Submodule.span O (Set.range v)

/-- Having both comparison and basis calibrated at cost C. -/
def DyadicSpan (v : T → I → O) (C : ℕ) : Prop :=
  ∃ S d, OrbitSpan v S d ∧ d ≤ C ∧ SmallBasis S C

lemma DyadicSpan.mono {v : T → I → O} {c e} (h : DyadicSpan v c) (le : c ≤ e) :
    DyadicSpan v e :=
  let ⟨_,_,g,k,b⟩ := h
  ⟨_,_,g,k.trans le,b.mono le⟩

lemma sod_via {T' : Type*} {v : T → I → O} {w : T' → I → O} {C}
    (h : DyadicSpan v C) (e : Set.range v = Set.range w) :
    DyadicSpan w C := by
  obtain ⟨_,_,g,k,b⟩ := h
  refine ⟨_,_,⟨g.pos,fun t => ?_, fun x => by rw [← e]; exact g.thick x⟩, k,b⟩
  obtain ⟨i,f⟩ := e.symm ▸ Set.mem_range_self (f:=w) t
  rw [← f]
  exact g.mem i

namespace OrbitSpan

variable {v : T → I → O} {S : Summand I} {d : ℕ} (h : OrbitSpan v S d)
include h

lemma extend {M : Type} [AddCommGroup M] [Module O M] [Module.IsTorsionFree O M]
    (f g : (I → O) →ₗ[O] M)
    (e : ∀ t, f (v t) = g (v t))
    {x} (hx : x ∈ S.over O) :
    f x = g x := by
  have y := LinearMap.eqOn_span (s := Set.range v)
    (f := f) (g := g) (by rintro _ ⟨_,rfl⟩; exact e _) (h.thick _ hx)
  have nz : (d : O) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  rwa [map_smul, map_smul, smul_right_inj nz] at y

lemma stable {J : Type} [DecidableEq J] [Fintype J] (R : Summand J)
    (f : Matrix J I O) (e : ∀ t, f *ᵥ v t ∈ R.over O)
    {x} (hx : x ∈ S.over O) :
    f *ᵥ x ∈ R.over O := by
  simp only [R.mem_over_proj] at e ⊢
  exact h.extend ((R.proj.map _).mulVecLin.comp f.mulVecLin) f.mulVecLin e hx

lemma frame (x) :
    (d : O) • x ∈ Submodule.span O (Set.range fun t => read S O *ᵥ v t) := by
  have a := Submodule.mem_map_of_mem (f := (read S O).mulVecLin)
    (h.thick _ (post_mem S O x))
  rw [Submodule.map_span, ← Set.range_comp, map_smul, mulVecLin_apply, mulVec_mulVec,
      read_post, one_mulVec] at a
  exact a

end OrbitSpan
end OAI.AlgebraicGeometry.ZilberPink.MumfordTate

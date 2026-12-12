module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Coordinates
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Input
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Automorphisms

/-!
# Realization of tangent data indexed by conjugates and derivations
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

structure TangentData (I : Type) [DecidableEq I] [Fintype I] where
  shot : PointComparison I
  grade : I → ℤ
  weight : I → ℤ
  conn : Matrix I I ℂ

namespace TangentData
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
instance : Nonempty (TangentData I) := ⟨⟨Classical.ofNonempty,0,0,0⟩⟩

def unit : TangentData Unit := ⟨PointComparison.unit,0,0,0⟩

variable (X : TangentData I) (Y : TangentData J)

def sum : TangentData (I ⊕ J) :=
  ⟨X.shot.sum Y.shot,Sum.elim X.grade Y.grade,Sum.elim X.weight Y.weight,
    fromBlocks X.conn 0 0 Y.conn⟩

def tensor : TangentData (I × J) :=
  ⟨X.shot.tensor Y.shot,fun t => X.grade t.1 + Y.grade t.2,fun t => X.weight t.1 + Y.weight t.2,
    cross X.conn Y.conn⟩

def dual : TangentData I := ⟨X.shot.dual,-X.grade,-X.weight,-X.connᵀ⟩

end TangentData

section
variable [M : World] [Arith M]

abbrev Turn (S : Scale) := Derivation ℚ S.K S.K

abbrev TangentFamily (S : Scale) (i : Ix) := S.Pick → Turn S → ★(TangentData i.α)

namespace TangentFamily
variable {S : Scale} {i j : Ix} (X : TangentFamily S i) (Y : TangentFamily S j)

abbrev shot (p : S.Pick) : ★(PointComparison i.α) :=
  ☆((⬡(X p 0)).shot)

abbrev unit (S : Scale) : TangentFamily S Ix.unit := fun _ _ => ✧TangentData.unit

abbrev sum : TangentFamily S (i.sum j) := fun p D => ✧((⬡(X p D)).sum ⬡(Y p D))

abbrev tensor : TangentFamily S (i.prod j) := fun p D => ✧((⬡(X p D)).tensor ⬡(Y p D))

abbrev dual : TangentFamily S i := fun p D => ✧((⬡(X p D)).dual)

end TangentFamily

variable {S : Scale}

section
variable (I : Type) [FrameIx I]
variable (X : TangentFamily S (ixOf I))

/-- Matching labels and connection. -/
structure CompatibleData (g w : I → ℤ) (A : Coeff S.K I) : Prop where
  label (p : S.Pick) (r : I) :
    (g r : ★ℤ) = ☆((⬡(X p 0)).grade ⬡(toIx I r)) ∧
    (w r : ★ℤ) = ☆((⬡(X p 0)).weight ⬡(toIx I r))
  conn (p : S.Pick) (D) (r s : I) :
    (A D r s : ★ℂ) = ☆((⬡(X p D)).conn ⬡(toIx I r) ⬡(toIx I s))
end

variable [AutWorld M] [TwoAdic M] (Ω : RealizationRules S.diagram) (l : Set S.Pick) (d : ℕ)

/-- Existence of a matching filtered comparison with arbitrary index framing. -/
def RealizesData (I : Type) [DecidableEq I] [Fintype I] [FrameIx I]
    (X : TangentFamily S (ixOf I)) : Prop :=
  ∃ g w A, CompatibleData I X g w A ∧
    Ω.PinnedRealization l d (FilteredComparison.grid (ComparisonFamily.fromPointComparison S.twist I X.shot) g w A)

/-- RealizesData for the tautological framing, also asserting finite index. -/
def RealizableFamily {i : Ix} (X : TangentFamily S i) : Prop :=
  ∃ _ : Finite i.E, RealizesData Ω l d i.E X

variable {Ω l d} {i : Ix} {X : TangentFamily S i}

lemma RealizableFamily.rich (h : RealizableFamily Ω l d X) : Ω.Rich := by
  obtain ⟨_,_,_,_,_,g⟩ := h
  exact g.rich

lemma RealizableFamily.weaken (h : RealizableFamily Ω l d X) {l' d'} (sub : l' ⊆ l) (le : d ≤ d') :
    RealizableFamily Ω l' d' X := by
  obtain ⟨fin,_,_,_,s,g⟩ := h
  exact ⟨fin,_,_,_,s,g.weaken sub le⟩

/-- Pointwise compatibility, including internal index. -/
structure Agrees {i j : Ix} (X : TangentFamily S i) (Y : TangentFamily S j) : Prop where
  idx : i = j
  same (p : S.Pick) (D : Turn S) : ☆(HEq ⬡(X p D) ⬡(Y p D))

end

lemma pass : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {Ω : RealizationRules S.diagram}
    {l : Set S.Pick} {d : ℕ}
    {i j : Ix} {X : TangentFamily S i} {Y : TangentFamily S j},
    RealizableFamily Ω l d X → Agrees X Y → RealizableFamily Ω l d Y := by
  eventually M =>
  rintro _ _ _ _ _ _ _ _ X Y h ⟨rfl,hxy⟩
  suffices X = Y by rwa [← this]
  funext p D
  have hD := hxy p D
  transfer [hD]
  exact eq_of_heq hD

lemma write [M : World] [Arith M] [AutWorld M] [TwoAdic M] {S : Scale} {Ω : RealizationRules S.diagram}
    {l : Set S.Pick} {d : ℕ}
    [IndexWorld M] [LocalComparison S.twist]
    (I : Type) [DecidableEq I] [Fintype I] [FrameIx I]
    {X : TangentFamily S (ixOf I)} : RealizesData Ω l d I X → RealizableFamily Ω l d X := by
  rintro ⟨g,w,A,s,h⟩
  have := ixOf_finite I
  have f := FilteredComparison.grid_reindex h (toIx I)
  rw [← LocalComparison.reindex] at f
  refine ⟨this,_,_,_,⟨?_,?_⟩,f⟩
  · intro p r
    obtain ⟨r,rfl⟩ := (toIx I).surjective r
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact s.label p r
  · rintro p D r t
    obtain ⟨r,rfl⟩ := (toIx I).surjective r
    obtain ⟨t,rfl⟩ := (toIx I).surjective t
    simp only [reindex_apply,submatrix_apply,Equiv.symm_apply_apply]
    exact s.conn p D r t

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

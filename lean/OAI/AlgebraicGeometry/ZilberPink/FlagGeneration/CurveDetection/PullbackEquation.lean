module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PullbackLattice


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Polynomial Plain

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι κ : Type} [Fintype ι] [Fintype κ] {P : Plain E ι} {R : Plain E κ}

open Coefficients LogLattice

variable {n : Type} [DecidableEq n] [Fintype n]
  {f : Hom R.H P.H} {i : ι → κ} (a : CoordinateMap f i)

variable {s : P.Strip}

/-- As `LogLattice.SplitBundle.match_iff`, possibly different denominator g than strip. -/
def Hold (V : Coeff s.total.H n) (K : SplitBundle P.A ι n) (g h : P.A[X]) : Prop :=
  (∀ j,
    s.ringMap g •
        (V.omega.map (s.total.dx.coord j) * K.S.val.map s.ringMap +
          (K.S.val.map s.ringMap).map (s.total.partialD j)) =
      K.S.val.map s.ringMap * (K.num j).map s.ringMap) ∧
  (K.S.val.map s.ringMap)ᵀ * V.J.val * K.S.val.map s.ringMap =
    s.ringMap h • K.Q.val.map s.ringMap

variable {t : R.Strip} {V : Coeff s.total.H n} {K : SplitBundle P.A ι n} {h : P.A[X]}
  {p : Pass t.total.H s.total.H}

lemma match_iff : K.Match s V h ↔ Hold V K s.poly h :=
  K.match_iff ..

lemma Hold.pull {g} (k : Hold V K g h) (e : s.Over t f p.toHom) :
    Hold (V.pull p) (a.rack K) (g.map f.ψ) (h.map f.ψ) := by
  have sEq : (a.rack K).S.val.map t.ringMap = (K.S.val.map s.ringMap).map p.ψ := by
    ext x y; exact (e.ringMap _).symm
  have atot := a.total e
  unfold Hold
  rw [sEq,← e.ringMap, ← e.ringMap]
  have smul (x : s.total.A) (A : Matrix n n s.total.A) :
      p.ψ x • A.map p.ψ = (x • A).map p.ψ := by
    ext; exact (_root_.map_mul p.ψ _ _).symm
  constructor
  · intro d
    by_cases hd : d ∈ Set.range (Option.map i)
    · obtain ⟨j,rfl⟩ := hd
      have forms :
          (V.pull p).omega.map (t.total.dx.coord (Option.map i j)) =
          (V.omega.map (s.total.dx.coord j)).map p.ψ := by
        ext x y; exact atot.forms_on j _
      have der (A : Matrix n n s.total.A) :
          (A.map p.ψ).map (t.total.partialD (Option.map i j)) =
          (A.map (s.total.partialD j)).map p.ψ := by
        ext x y; exact atot.partial_on j _
      have num :
          ((K.map f.ψ).num j).map t.ringMap = ((K.num j).map s.ringMap).map p.ψ := by
        ext x y; exact (e.ringMap _).symm
      rw [a.num_on, num, forms, der]
      rw [← Matrix.map_mul, ← Matrix.map_add _ (_root_.map_add p.ψ), smul, k.1 j, Matrix.map_mul]
    · have forms : (V.pull p).omega.map (t.total.dx.coord d) = 0 := by
        ext x y; exact atot.forms_off hd _
      have der (A : Matrix n n s.total.A) :
          (A.map p.ψ).map (t.total.partialD d) = 0 := by
        ext x y; exact atot.partial_off hd _
      rw [a.num_off K hd, forms, der]
      simp
  · have q : (a.rack K).Q.val.map t.ringMap = (K.Q.val.map s.ringMap).map p.ψ := by
      ext x y; exact (e.ringMap _).symm
    rw [q,show (V.pull p).J.val = V.J.val.map p.ψ from rfl, ← Matrix.transpose_map]
    rw [← Matrix.map_mul, ← Matrix.map_mul, smul, k.2]

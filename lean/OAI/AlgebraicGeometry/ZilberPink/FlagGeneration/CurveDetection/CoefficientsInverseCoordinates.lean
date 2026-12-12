module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsProduct
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.RationalGerm

/-!
# Inverting the first formulas
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

variable {P : Plain E (Option (J ι))} {b c : ℚ}

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}

namespace Pole

variable (W : Pole Y)

def disc (v : Tuple Y c) : ℂ := W.b - hereVal v none
def readZ (v : Tuple Y c) := hereVal v none / W.disc v
def readX (v : Tuple Y c) (z : ℂ) : J ι → ℂ
  | some (some i) => hereVal v (some i) * (1+z) - W.w (some i)*z
  | some none => (auxVal v false - 2) * (1+z)^2 / z
  | none => (auxVal v true - 2) * (1+z)^2 / z

lemma readX_t (v : Tuple Y c) (z i) :
    W.readX v z (ti i) = (auxVal v i - 2) * (1+z)^2 / z := by cases i <;> rfl

def Early (v : Tuple Y c) (x : J ι → ℂ) (z : ℂ) : Prop :=
  W.here x z = hereVal v ∧ ∀ i, aux i x z = auxVal v i

lemma read_iff (v : Tuple Y c) (x z) (h : z ≠ 0) (n : 1 + z ≠ 0) :
    W.Early v x z ↔ W.disc v ≠ 0 ∧ W.readZ v = z ∧ W.readX v z = x := by
  constructor
  · rintro ⟨a,e⟩
    have q : (W.b : ℂ) * z = hereVal v none * (1 + z) :=
      (div_eq_iff n).mp ((W.q x z).symm.trans (congrFun a none))
    have d : W.disc v ≠ 0 := fun d => W.nz (by
      unfold disc at d; linear_combination (1+z) * d - q)
    refine ⟨d,(div_eq_iff d).mpr ?_,funext ?_⟩
    · unfold disc; linear_combination -q
    have t (i) : W.readX v z (ti i) = x (ti i) := by
      rw [readX_t, ← e,aux,add_sub_cancel_left,
        div_mul_cancel₀ _ (pow_ne_zero _ n), mul_div_cancel_right₀ _ h]
    rintro (_|_|i)
    · exact t true
    · exact t false
    · rw [readX,← a,here, div_mul_cancel₀ _ n,add_sub_cancel_right]; rfl
  · rintro ⟨d,p,e⟩
    refine ⟨funext ?_,fun i => ?_⟩
    · rintro (_|i)
      · rw [W.q, div_eq_iff n]
        have := (div_eq_iff d).mp p
        unfold disc at this; linear_combination -this
      · rw [← e,here]
        change (W.readX v z (some (some i)) + _) / _ = _
        rw [readX,sub_add_cancel,mul_div_cancel_right₀ _ n]
    · rw [← e,aux,readX_t,div_mul_cancel₀ _ h,mul_div_cancel_right₀ _ (pow_ne_zero _ n)]
      ring

end Pole

def field (v : Tuple Y c) : Arena (Tuple Y c) where
  ι := _
  fin := Fintype.ofFinite _
  pr := stamp
  emb := stamp_open
  x := v

lemma fresh_rat (v : Tuple Y c) : (field v).Rat freshVal :=
  Arena.Rat.coord (A := field v) (.inl (.inr ()))

open Filter

lemma Pole.unroll (W : Pole Y) (v : Tuple Y c) (x z) (h : z ≠ 0) (n : 1 + z ≠ 0)
    (m : W.Early v x z) :
    ∃ (Z : Tuple Y c → ℂ) (X : Tuple Y c → J ι → ℂ),
      Z v = z ∧ X v = x ∧ (field v).Rat Z ∧
      (∀ i, (field v).Rat fun u => X u i) ∧
      ∀ᶠ u in (field v).near, W.Early u (X u) (Z u) := by
  obtain ⟨d,e,b⟩ := (W.read_iff _ _ _ h n).mp m
  have a (i) : (field v).Rat (fun u => hereVal u i) :=
    Arena.Rat.coord (A := field v) (.inl (.inl i))
  have t (i) : (field v).Rat (fun u => auxVal u i) := by
    cases i
    · exact Arena.Rat.coord (A := field v) (.inr (.inl ()))
    · exact Arena.Rat.coord (A := field v) (.inr (.inr ()))
  have g : (field v).Rat W.disc := (Arena.Rat.const _).sub (a none)
  have hz : (field v).Rat W.readZ := (a none).div g d
  have y := (Arena.Rat.const 1).add hz
  rw [← e] at h n b
  refine ⟨W.readZ, fun u => W.readX u (W.readZ u), e, b, hz, ?_, ?_⟩
  · rintro (_|_|i)
    · exact (((t true).sub (.const 2)).mul (y.pow 2)).div hz h
    · exact (((t false).sub (.const 2)).mul (y.pow 2)).div hz h
    · exact ((a (some i)).mul y).sub ((Arena.Rat.const _).mul hz)
  · filter_upwards [g.ne d,hz.ne h,y.ne n] with u d' h' n'
    exact (W.read_iff _ _ _ h' n').mpr ⟨d',rfl,rfl⟩

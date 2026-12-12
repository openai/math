module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoordinateDerivations
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Rank
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.ArcExpansion

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Expansions of coordinate functions of bounded cost
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

omit [Tangent.Current] in
lemma ArcCoordinates.HasExpansion.follows {K L I Z : Type} [Field K] [Field L] [CharZero K] [Fintype I]
    {w : ArcCoordinates K L Z I}
    {f g : Z → L} {df dg : I → Z → L}
    (h : w.HasExpansion f df) (e : ∀ y, g y = f y) (d : ∀ i y, dg i y = df i y) :
    w.HasExpansion g dg := by
  rwa [funext e, funext (fun i => funext (d i))]

section
variable [M : World] [Arith M] [AutWorld M] {n : Ix}

abbrev hues (S : Scale) : Set (S.K →+* ★ℂ) := insert S.K.subtype (Set.range S.twist)

abbrev loc (Y : EstimateFamily n) (y : Y.Mark) (i : Ax Y) : ★ℂ := ☆(Y.basePt y i)

/-- Coordinates of the center over the coefficient field. -/
structure CenterCoordinates (S : Scale) (Y : EstimateFamily n) (y : Y.Mark) where
  b : Ax Y → S.K
  here (i) : loc Y y i = b i

def CenterCoordinates.arcCoordinates {S : Scale} {Y : EstimateFamily n} {y} (ι : CenterCoordinates S Y y) :
    ArcCoordinates S.K (★ℂ) Y.Mark (Ax Y) where
  x := loc Y
  center := ι.b
  picks := hues S
  home := S.K.subtype
  here := y
  member := Or.inl rfl
  at_home := ι.here

abbrev Drop (H : ★Hall) := ★(H.A)

abbrev Datum (Y : EstimateFamily n) := Drop ☆Y.hall

abbrev touch (Y : EstimateFamily n) (a : Datum Y) (y : Y.Mark) : ★ℂ := ☆(Y.hall.eval y a)
abbrev partialFace {n : FI} (Y : HodgeEstimate n.α) (i : Y.ι) (a : Y.hall.A) :=
  Y.B.face.partialD i a

abbrev touchD (Y : EstimateFamily n) (a : Datum Y) (i : Ax Y) (y : Y.Mark) : ★ℂ :=
  ☆(Y.hall.eval y (partialFace Y i a))

def CenterCoordinates.Expands {S : Scale} {Y : EstimateFamily n} {y} [Finite (Ax Y)]
    (ι : CenterCoordinates S Y y) (a : Datum Y) :=
  ι.arcCoordinates.HasExpansion (touch Y a) (touchD Y a)

end

omit [Tangent.Current] in
private lemma downward {L : Type} [Field L] [CharZero L] {K : Subfield L} (x : K)
    (h : IsAlgebraic ℚ (x:L)) : IsAlgebraic ℚ x :=
  (isAlgebraic_algHom_iff K.subtype.toRatAlgHom K.subtype.injective).mp h

omit [Tangent.Current] in
private lemma fix_embedding : ∀ᵂ M, ∀ [AutWorld M] (S : Scale)
    (E : ★(IntermediateField ℚ ℂ)), S.Over E →
    ∀ x : S.K, ☆(⬡((x:★ℂ)) ∈ E) → ∀ σ ∈ hues S, σ x = x := by
  eventually M =>
  rintro _ S E h x hx σ (rfl|⟨⟨i,p⟩,rfl⟩)
  · rfl
  · change autApp _ (x:★ℂ) = _
    unfold Scale.Over at h
    transfer [h,hx]
    exact h.2 i p ⟨_,hx⟩

omit [Tangent.Current] in
private lemma deriv_of_extension {R : Type} [CommRing R] [Algebra ℚ R]
    (δ : Derivation ℚ R R) {x y} (e : x*y=1) :
    δ y = -(y*y*δ x) := by
  have t := δ.leibniz x y
  rw [e,δ.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at t
  linear_combination -y*t - δ y*e

lemma expansion_induction : ∀ᵂ M, ∀ [AutWorld M] {n : Ix} {Y : EstimateFamily n} [Finite (Ax Y)]
    {S : Scale} [IsAlgClosed S.K] {y} (ι : CenterCoordinates S Y y), S.Over ☆Y.E →
    Walk ☆Y.hall ✧(Set.range Y.B.face.X) ι.Expands := by
  eventually M =>
  intro _ n Y _ S _ y ι overS
  unfold CenterCoordinates.Expands
  constructor
  case input =>
    intro x hx
    obtain ⟨j,e⟩ : ∃ j : Ax Y, ☆(x = Y.B.face.X j) := by
      transfer [hx]
      obtain ⟨j,rfl⟩ := hx
      exact ⟨j,rfl⟩
    refine (ArcCoordinates.HasExpansion.coord j).follows ?_ ?_
    · intro z
      change _ = loc Y z j
      transfer [e]
      rw [e]
      rfl
    · intro i z
      split_ifs with h
      · subst i
        transfer [e]
        classical rw [partialFace,e,Plain.partialD_X,ite_eq_left rfl,_root_.map_one]
      · have ne : i ≠ j := h
        change ¬i = j at ne
        transfer [e,ne]
        classical rw [partialFace,e,Plain.partialD_X,ite_eq_right (Ne.symm ne),_root_.map_zero]
  case const =>
    intro a ha
    -- ensure field point presentation matches Walk.
    obtain ⟨x,hx,e⟩ : ∃ x : S.K, IsAlgebraic ℚ x ∧ ☆(⬡((x:★ℂ)) = (a:ℂ)) := by
      refine ⟨⟨_,algebraic_mem _ ha⟩,downward _ ha, ?_⟩
      transfer
      rfl
    refine (ArcCoordinates.HasExpansion.const (x:★ℂ) x (‡fix_embedding S _ overS x ?_)
      (fun D => deriv_frozen hx _ D)).follows ?_ ?_
    · transfer [e]
      rw [e]
      exact a.prop
    · intro z
      transfer [e]
      rw [e]
      exact (Y.hall.loc z).commutes a
    · intro i z
      transfer
      rw [partialFace,deriv_frozen (Algebra.IsAlgebraic.isAlgebraic a), _root_.map_zero]
  case add =>
    intro x y h g
    refine (h.add g).follows ?_ ?_
    · transfer; exact fun _ => _root_.map_add ..
    · transfer; intro i z; unfold partialFace; rw [_root_.map_add,_root_.map_add]
  case mul =>
    intro x y h g
    refine (h.mul g).follows ?_ ?_
    · transfer; exact fun _ => _root_.map_mul ..
    · transfer; intro i z; unfold partialFace
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,_root_.map_add,_root_.map_mul,_root_.map_mul]
  case inv =>
    intro x y h e
    have v : ∀ z, touch Y x z * touch Y y z = 1 := by
      transfer [e]; intro z
      rw [← _root_.map_mul,e,_root_.map_one]
    refine (h.inv v).follows (fun _ => rfl) ?_
    transfer [e]; intro i z; unfold partialFace
    rw [deriv_of_extension _ e]
    simp

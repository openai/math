module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Events.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Series

/-! # Terminal contest

Interface for the threshold-deficit argument (Blend).
The existence of the convex action specified below is proved in
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Contest.sound`.

Players:
* T tape, K phase level.
* A neutral marker V and spectator M, both mass 1.
* C : Contest V M ι holding the bounded mask signal Y on M,
  event schedule, gates U on V⊗M, delay window ε.

`C.Flats T K` are the domain endpoints: rational core marker
cuts preserved by the gates. A safe flag takes values in flats.
`C.Challenge π σ` is the lower test via an extra gate π.

`C.Sound T K` asks for a convex action F on safe flags,
* bounded below by the challenge value, for flags fixed by π
* bounded above by fee budgets, for flags from landed series.

We apply this to nearby convex hull points. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.FullSha.Terminal

variable {A : Arith.{u}}

open scoped SimpleScore

/-- Horizontal contest data. -/
structure Contest (V M : A.C) (ι : Type) [Fintype ι] where
  e : Events A ι
  U : ι → Gate V M
  Y : SimpleScore (Cut M)
  cap : ℝ
  ε : ℝ
  mass_V : mass V = 1
  mass_M : mass M = 1
  rational : Y.Rational
  lower : 0 ≤ Y
  upper : Y ≤ SimpleScore.const cap
  cap_nonneg : 0 ≤ cap
  ε_pos : 0 < ε

namespace Contest
variable {V M : A.C} {ι : Type} [Fintype ι]
variable (C : Contest V M ι) (T : Tape A) (K : Level)

/-- Allowed endpoints on the marker. -/
structure Flats (x : Cut V) : Prop where
  rational : Rational x
  core : T.Core K x
  preserves : ∀ i, (C.U i).Preserves x

def Safe (f : SimpleScore (Cut V)) : Prop := f.All (C.Flats T K)

/-- Commutator challenge on all signal levels. -/
def Challenge (π : Gate V M) (σ : M ≅ M) : Prop :=
  C.Y.All (C.e.Comm C.U π σ)

/-- Challenge value before multiplying by the delay window. -/
def value (σ : M ≅ M) : ℝ :=
  C.e.θ / 4 * C.Y.d₁ (σ ▶ₐ C.Y) - C.Y.cost

/-- The properties required of the convex action. -/
structure Laws (F : SimpleScore (Cut V) → ℝ) : Prop where
  closed : SimpleScore.ClosedPred (C.Flats T K)
  lip {x y} (hx : C.Safe T K x) (hy : C.Safe T K y) :
    F y ≤ F x + 2*C.e.θ*C.cap*x.d₁ y
  convex {x y a b} (hx : C.Safe T K x) (hy : C.Safe T K y)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    F (x.scale a + y.scale b) ≤ a*F x + b*F y
  lower {π σ x} (h : C.Challenge π σ) (hx : C.Safe T K x) (hπ : π.Fixes x) :
    C.ε * C.value σ ≤ F x
  upper {p} {D : Series T V} (h : D.Rules K p C.ε) (had : ∀ i, D.Admits (C.U i))
      {B S : A.C} [Bundle B] [Bundle S] {t r err} {j : B ⟶ S ⊗ V} {dest}
      (hl : D.Landed C.ε t r err j dest)
      {W : ι → Gate B M} (hw : ∀ i, Gate.Hom j (W i) ((C.U i).before S))
      {J : SimpleScore (Cut (B ⊗ M))} (hr : J.Rational) (hb : 0 ≤ J) (ht : J ≤ SimpleScore.const C.cap)
      (hi : ∀ s x, size (dest (D.L s) ⊗ₖ ⊤ ⊓ J.level x) =
        size (dest (D.L s)) * (size (J.level x) / mass B)) :
    mass B * F D.flag ≤
      C.ε * (C.e.fee W C.Y J + C.cap*(err*mass B + 2*C.ε*D.z*C.e.θ))

/-- Soundness of the contest: existence of such an action.
The Blend proof establishes this under standard good ambient hypotheses. -/
def Sound : Prop := ∃ F, C.Laws T K F

variable {T K}

theorem safe_of_series {p} {D : Series T V} (h : D.Rules K p C.ε)
    (had : ∀ i, D.Admits (C.U i)) :
    C.Safe T K D.flag :=
  fun x => ⟨h.rational x,h.core x,fun i => (had i).fixes x⟩

theorem challenge_of_score {π : Gate V M} {σ : M ≅ M}
    (h : ∀ i, π ▶ₐ C.U i ▶ₐ C.Y.cylR V =
      C.U i ▶ₐ ((if C.e.side i then σ else .refl _) ▶ₐ C.Y).cylR V) :
    C.Challenge π σ := by
  intro t i
  have hi := congrArg (fun f : SimpleScore (Cut (V ⊗ M)) => f.level t) (h i)
  split_ifs at *
  · exact hi
  · rw [SimpleScore.slideIso_refl] at hi
    exact hi

section integral
open MeasureTheory
variable (σ : M ≅ M) [Neutral M]

theorem value_lovasz :
    C.value σ = C.Y.lovasz (fun y => C.e.θ/4 * dist y (pushCut σ.hom y) + cutDeg y) := by
  rw [value, SimpleScore.lovasz_add_fn, SimpleScore.lovasz_mul_fn,
    SimpleScore.cost_neutral, sub_neg_eq_add]
  rw [C.Y.lovasz_eq_integral (fun y => dist y (pushCut σ.hom y))
    (by rw [pushCut_bot, dist_self]) (by rw [pushCut_iso, pullCut_top, dist_self])]
  rfl

theorem value_integral :
    C.value σ = ∫ t in Set.Ioc 0 C.cap,
      C.e.θ/4 * dist (C.Y.level t) (pushCut σ.hom (C.Y.level t)) + cutDeg (C.Y.level t) := by
  rw [value_lovasz]
  exact C.Y.lovasz_eq_integral_Ioc _
    (by simp) (by simp [pushCut_iso, Neutral.deg_zero]) C.lower C.upper

theorem integrable_value :
    Integrable fun t =>
      C.e.θ/4 * dist (C.Y.level t) (pushCut σ.hom (C.Y.level t)) + cutDeg (C.Y.level t) :=
  C.Y.integrable_level (fun y => C.e.θ/4 * dist y (pushCut σ.hom y) + cutDeg y)
    (by simp) (by simp [pushCut_iso, Neutral.deg_zero])

end integral

variable {C} {F : SimpleScore (Cut V) → ℝ}

theorem Laws.upper_of_mask (L : C.Laws T K F)
    {p} {D : Series T V} (h : D.Rules K p C.ε) (had : ∀ i, D.Admits (C.U i))
    {B S : A.C} [Bundle B] [Bundle S] {t r err} {j : B ⟶ S ⊗ V} {dest}
    (hl : D.Landed C.ε t r err j dest)
    {q ok} (hm : C.e.HasMask C.cap q C.U C.Y j ok)
    (hg : ∀ s, ok (dest (D.L s))) :
    F D.flag ≤ C.ε * (q / mass B + C.cap*(err + 2*C.ε*D.z*C.e.θ/mass B)) := by
  apply le_of_mul_le_mul_left _ hl.mass_pos
  obtain ⟨W,J,hr,hb,ht,hq,hw,hi⟩ := hm
  apply le_trans (L.upper h had hl hw hr hb ht (fun s => hi _ (hg s)))
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hq _) C.ε_pos.le)
  have hB := hl.mass_pos.ne'
  apply le_of_eq
  field_simp

end Contest
end BSD.FullSha.Terminal

end OAI.NumberTheory.BirchSwinnertonDyer

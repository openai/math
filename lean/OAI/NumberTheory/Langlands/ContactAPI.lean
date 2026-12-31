module

public import OAI.NumberTheory.Langlands.ContactIdeal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Prefix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidSize
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition

/-!
# API: contact on any Lie level

Scope: any valid Base, `m.IsLevel`. Main input for compact windows.
See Paper II O9+O11; in particular we do not yet
need to construct measures at particular evaluations. We replace
these by ideal depths (and provide their positive functional properties).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith Profile _root_.MeasureTheory
open scoped Ac ENNReal

variable {B : Base} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]

namespace ArithmeticIntersections.PrimeMotion

variable (m : PrimeMotion B.P G)

/-- Laws at one tape. Where `l.mark` occurs it always suffices that
the slot receiving projection has strictly broad width. -/
structure BraidLaw {L : ℝ} {t : Tape B.P L} (l : t.Label G) : Prop where
  monic {w H A C} : l.BraidOK w H A C → (l.slots.braid w H A C).Monic
  torsion {w H A C} : l.BraidOK w H A C → IsTorsion (l.slots.braid w H A C).range.quot
  size {r : B.R.C → ℝ} {w H A C} : IsBoundedSize r → l.BraidOK w H A C →
    r (l.slots.braid w H A C).range.quot =
      t.mult * r (m.contactIdeal (A.interaction C)).quot
  interaction {w H A C} :
    l.BraidOK w H A C → Integrable (A.interaction C) m.intensity
  braid_mark {w A C} : l.BraidOK w 0 A C →
    let f := l.slots.inc w 0 (0 + A) ≫ₐ l.slots.res w (0 + A) A
    f.IsIso ∧ f.push (l.slots.braid w 0 A C).range = l.mark w A C
  /-- Lower depth: the projected kernel vanishes on this window. -/
  lower {v : B.R.Place} (e : v.Eval) {w} {A C b : Profile G} {s : ℝ} :
    l.RegularLsc A → l.RegularLsc C → A.mass < w →
    b.ContactTest → C.Covers (grow A.shadow b.shadow) →
    ENNReal.ofReal s ≤ m.contactDepth e b → e.Lower (l.mark w A C) s
  /-- Upper depth: braid loss stabilizes on this window. -/
  upper {v : B.R.Place} (e : v.Eval) {w H A C} {b : Profile G} {s : ℝ} :
    l.BraidOK w H A C →
    b.ContactTest → b.Covers (upper A C) →
    m.contactDepth e b ≤ ENNReal.ofReal s → e.Done (l.slots.braid w H A C).range.quot s
  loss {v : B.R.Place} (e : v.Eval) {w H A C} :
    m.FiniteDepth v → l.BraidOK w H A C → Disjoint (tsupport A) (tsupport C) →
    e.loss (l.slots.braid w H A C).range.quot =
      ENNReal.ofReal t.mult * m.contactDepth e (A.interaction C)
  /-- Residual detection by braid squares. -/
  detects {r : B.R.C → ℝ} (hr : IsTorsionSize r) (b : Profile G) : b.ContactTest →
    (∀ w A C, l.BraidOK w 0 A C →
      IsGroupTest A.toFun → IsGroupTest C.toFun →
      Disjoint (tsupport A) (tsupport C) →
      let M := (l.slots.braid w 0 A C).range.quot
      r (M ⊗ₒ M) = 0) →
    r (m.contactIdeal b).quot = 0
  /-- Bracket two strictly separated test heights by a single marker. -/
  marker {b d : Profile G} :
    b.ContactTest → d.ContactTest → d.Covers b.shadow →
    ∃ w A C, l.BraidOK w 0 A C ∧ 0 < A.mass ∧
      IsGroupTest A.toFun ∧ IsGroupTest C.toFun ∧ Disjoint (tsupport A) (tsupport C) ∧
      C.Covers (grow A.shadow b.shadow) ∧ d.Covers (Profile.upper A C)

/-- Contact ideal conclusions at one Lie motion level. -/
structure ContactLaw : Prop where
  finite : FiniteOffOne m.intensity
  ideal : m.IsContactIdeal m.contactIdeal
  braid {L : ℝ} {t : Tape B.P L} {l : t.Label G} : l.Speaks m → m.BraidLaw l
  torsion (b) : IsTorsion (m.contactIdeal b).quot
  cone {b : Profile G} : b.ContactTest → InCone m.intensity b
  depth_zero {v : B.R.Place} (e : v.Eval) : m.contactDepth e 0 = 0
  depth_mono {v : B.R.Place} (e : v.Eval) {b d} :
    InCone m.intensity b → InCone m.intensity d → b ≤ᵐ[m.intensity] d →
    m.contactDepth e b ≤ m.contactDepth e d
  depth_add {v : B.R.Place} (e : v.Eval) {b d} :
    InCone m.intensity b → InCone m.intensity d →
    m.contactDepth e (b + d) = m.contactDepth e b + m.contactDepth e d
  depth_smul {v : B.R.Place} (e : v.Eval) {b} {r : ℝ} :
    InCone m.intensity b → 0 ≤ r →
    m.contactDepth e (r • b) = ENNReal.ofReal r * m.contactDepth e b
  continuous_depth (v : B.R.Place) (b) :
    Continuous (fun e : v.Eval => m.contactDepth e b)
  /-- Stability under a straight projection (L¹ off the downstairs unit). -/
  project {J : Type} [Group J] [TopologicalSpace J] [MeasurableSpace J] [BorelSpace J]
      [IsCompactLie J] {n : PrimeMotion B.P J} (hn : n.IsLevel)
      {f : G →ₜ* J} (hf : Function.Surjective f)
      (ht : m.Transition n (TimeGroup.map f)) {b} :
      InCone n.intensity b → b 1 = 0 →
      m.contactIdeal (b ∘ TimeGroup.map f) = n.contactIdeal b

end ArithmeticIntersections.PrimeMotion

namespace FundamentalCurve

/-- Contact through ideals at any Lie level. -/
class ContactTheory : Prop where
  contactLaw {B : Base} [B.Valid] {G : Type} [Group G] [TopologicalSpace G]
      [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G} :
      m.IsLevel → m.ContactLaw

export ContactTheory (contactLaw)

end FundamentalCurve
end OAI.NumberTheory.Langlands

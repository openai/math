module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Recover
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Show
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Theater
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Ready
public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene.Intrinsic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open _root_.CategoryTheory Sites

/-!
Singular-size variant of ambient determination.

The full-category results apply literally: extend any comparison and
read in the full subcategory 'theater'. Some convenient end statements here.
-/

open Ambient Limits

section

open Tower.Level
variable {B : Base} [B.Valid] [B.R.NeutralTensor]
variable (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
variable [(full (T := T)).CompactLaws] [EnoughCurve] {s : Size}

/-- Only extra frame hypothesis in the bounded sequel. -/
theorem steady_full (e : Enough s (full (T := T)).game) (res : Bool) :
    Steady s ((full (T := T)).game.curve res) := by
  have c : (full (T := T)).CurveFacts := inferInstance
  exact steady e (c.curveRules.double _).toLaw res

end

variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {G H : Ground} {F : Frame k G.Z} {F' : Frame l H.Z}
variable [Quay F] [Quay F']
variable {p : F.site.Sh ⥤ C} {q : F'.site.Sh ⥤ C}
variable {s t : Size}

section
variable [IsAlgClosed k] [CharZero k] [IsAlgClosed l] [CharZero l]

/-- Entry point. For any comparison we can identify sizes and
pass to a full Link. Read it literally, in the theater
(`theater_equivalence`, `theater_agree`, `theater_test`, `theater_stage`). -/
theorem bounded (h : Steady s F) (h' : Steady t F')
    (r : (small s F.site).Sh ⥤ (small t F'.site).Sh) [r.IsEquivalence] :
    s = t ∧ ∃ p : F.site.Sh ⥤ F'.site.Sh,
      p.IsEquivalence ∧ Nonempty (entry s p ≅ r ⋙ entry t (𝟭 F'.site.Sh)) ∧
      Nonempty (Link p (𝟭 F'.site.Sh)) := by
  have := h.refinements
  have := h'.refinements
  obtain ⟨e,p,a,b⟩ := promote h.field h'.field h.dilates h'.dilates
    (Quay.floor F) (Quay.floor F') r
  exact ⟨e,p,a,b,hasLink _ _⟩

abbrev floorAff (s : Size) (S : Ambient.Tower p) : Baff s k ⥤ C :=
  ObjectProperty.ι _ ⋙ S.aff

abbrev Match (s : Size) (w : Link p q) :=
  Σ e : Retag k l, floorAff s w.s ≅ retag s e ⋙ floorAff s w.t

abbrev matchOf (s : Size) (w : Link p q) : Match s w :=
  ⟨w.e,Functor.isoWhiskerLeft (ObjectProperty.ι _) w.σ⟩

variable [HasBinaryProducts C]

/-- Both comparison types are also unique on bounded affines /
the theater. Thus take matchOf and the restriction of the full
ring comparison, compatible on coordinates as in Ambient.
The line is bounded (`line_ok`). -/
theorem structure_unique (hk : s.fits k) (w : Link p q) :
    Subsingleton (Match s w) ∧
    Subsingleton (Part w.s.toScene w.t.toScene (theater s p)) := by
  obtain ⟨d⟩ := w.t.ring_comparison w.s.toScene
  have : w.t.aff.Full := ⟨w.t.ff.2⟩
  have : w.t.aff.Faithful := ⟨fun e => w.t.ff.1 e⟩
  exact ⟨match_unique hk _ _,
    part_unique hk (fun P => theater_test s _ _ P.property)
      d (fun A => (d.bijective A).1)⟩

end

variable (h : Steady s F)
variable (U : (Quay.deck F).UniversalDiscrete)
include h U

/-- Discrete universality also for the bounded presentation.
See also arrows and essSurj. -/
theorem bounded_universal : (deck s (Quay.deck F)).UniversalDiscrete := by
  have := deck_refines h
  exact deck_universal _ U

variable (U' : (Quay.deck F').UniversalDiscrete)
include U'

/-- In particular take a span of all matches (`Link.exists_exact`),
restricted to bounded tests. -/
theorem bounded_span (w : Link p q) (u : w.Span) :
    IsDenseView (subview s u.L) ∧ IsDenseView (subview s u.R) ∧
    Function.Bijective (clip (F := u.L) (F' := u.R) s) ∧
    Nonempty (SmallAlignment s u.L u.R) := by
  have := deck_refines h
  exact ⟨inferInstance,inferInstance,clip_bijective U U',
    (Link.align U U' u).map (clip s)⟩

variable [p.IsEquivalence] [q.IsEquivalence] [AllMoves F] [AllMoves F']
variable [G.Places] [H.Places] [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
variable [F.TubeLaw] [F'.TubeLaw]
variable {M : Marks G.Pt (F.oneStage false)} {M' : Marks H.Pt (F'.oneStage false)}
variable {N : Marks G.Z (F.twoStage false)} {N' : Marks H.Z (F'.twoStage false)}
variable [HaveCalibration]

/-- Recover both legs, realizing any alignment on the bounded span.
Alignment, Plays condition match **bijectively** with the full
ones (bounded_span, plays_iff), so all uniqueness and ambiguity
statements apply as-is. -/
theorem bounded_recover (c : Calibrates M N) (c' : Calibrates M' N')
    {w : Link p q} {u : w.Span} (a : SmallAlignment s u.L u.R) :
    ∃ y : leg p false ≅ leg q false, ∃ v : leg p true ≅ leg q true,
      Plays a y ∧ quotient p ≫ v.hom = y.hom ≫ quotient q ∧
      Carries y a.motion ∧ Carries v a.motion := by
  obtain ⟨A,rfl⟩ := (bounded_span h U U' w u).2.2.1.2 a
  obtain ⟨y,v,hy,t⟩ := Link.recover c c' A
  exact ⟨y,v,(plays_iff h _ _).mpr hy,t⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

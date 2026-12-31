module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Settlement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Bounds

/-!
# Old-row evaluation in node scenes

Suppose raw spread on bounded points preserves distances as evaluated
in the old fiber at raw parameters, with compact continuous old sections.
Then each scene's reception of spread is isometrically related to old
evaluation at the limiting old parameter.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

theorem received_congr {H : Receiver R i} {a A} {ha : R.Rep a A} {x y : P.Data i a} {u}
    (hx : H.Rx ha x u) (h : ∀ j, x j = y j) : H.Rx ha y u :=
  (funext h : x = y) ▸ hx

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {fb : Ω → LMS C}
variable {S : Station P L} (H : (S.D i).Playback)
variable (sec : (P.O i).Sections μ fb)

def scene (hb : sec.AllBounded) (e : P.Sample i) (b : Ω) :
    (fb b).Rel (((S.D i).site e).pull L.inclR) where
  has {A} y z := ∃ x : P.O i A, ∃ u, IsScalarBound 0 x ∧
    H.receiver.Rx (S.reg.old A) (P.report x) u ∧ sec.rep x b = y ∧ u e = z
  zero A := by
    refine ⟨_, _, .refl _, received_congr (H.receiver.ref _) ?_, sec.rep_zero_exact _ _, rfl⟩
    intro j
    rw [Ix.ref, S.sound.heat_old]
    exact ((S.sound.spreads ..).zero _).symm
  shift := by
    rintro _ _ _ ⟨x, _, hx, h, rfl, rfl⟩ t
    refine ⟨_, _, hx.shift t, received_congr (h.move t) ?_, (hb hx).rep_shift t b, rfl⟩
    exact fun _ => ((S.sound.spreads ..).shift _ hx t).symm
  act := by
    rintro _ _ _ _ ⟨x, _, hx, h, rfl, rfl⟩ g
    refine ⟨_, _, bound_act hx g, h.act _ (L.inclR.rowIso g) ?_, (hb hx).rep_act g b, rfl⟩
    filter_upwards [(P.big_stage i).eventually (S.reg.old_act g)] with _ hm
    exact ⟨_, hm, ((S.sound.spreads ..).act g _ hx).symm⟩
  mul := by
    rintro A B _ _ _ _ ⟨x, _, hx, h, rfl, rfl⟩ ⟨y, _, hy, k, rfl, rfl⟩
    refine ⟨_, _, bound_mul hx hy, (h.mul k).act _ (L.inclR.mulIso A B) ?_,
      (hb hx).rep_mul (hb hy) b, rfl⟩
    filter_upwards [(P.big_stage i).eventually (S.reg.old_mul A B)] with _ hm
    exact ⟨_, hm, ((S.sound.spreads ..).mul _ _ hx hy).symm⟩
  sum := by
    rintro A B _ _ _ _ ⟨x, _, hx, h, rfl, rfl⟩ ⟨y, _, hy, k, rfl, rfl⟩ g
    refine ⟨_, _, bound_sum hx hy g,
      (h.sum k (L.inclR.same g) (fun n => (P.K n).inclR.same g)).act _ (L.inclR.sumIso g) ?_,
      (hb hx).rep_sum (hb hy) g b, rfl⟩
    filter_upwards [(P.big_stage i).eventually (S.reg.old_sum g)] with _ hm
    exact ⟨_, hm, ((S.sound.spreads ..).sum g _ _ hx hy).symm⟩

public structure OldScene (p : P.Ix i → Ω) where
  atSample : P.Sample i → Ω
  tendsto (e) : Tendsto (p ∘ seed e) P.V.f (𝓝 (atSample e))
  rel (e : P.Sample i) : (fb (atSample e)).Rel (((S.D i).site e).pull L.inclR)
  isometric (e) : (rel e).Isometric
  report {A} (x : P.O i A) (hx : IsScalarBound 0 x) :
    ∃ u, H.receiver.Rx (S.reg.old A) (P.report x) u ∧ (S.D i).d.Rel (S.old i x) u ∧
      ∀ e, (rel e).has (sec.rep x (atSample e)) (u e)

/-- At every sample, the old system evaluated at the limiting
old parameter is isometrically related to the sample site, on
all bounded-point evaluations; the received families represent
the old embedding in the node. -/
public theorem old_scene [CompactSpace Ω] (hb : sec.AllBounded)
    (p : P.Ix i → Ω) (h : ∀ {A} (x y : P.O i A), IsScalarBound 0 x → IsScalarBound 0 y →
      ∀ j, dist (P.report x j) (P.report y j) =
        dist (sec.rep x (p j)) (sec.rep y (p j))) :
    Nonempty (OldScene H sec p) := by
  let a (e) := (P.V.ultra.map (p ∘ seed e)).lim
  have ha (e) : Tendsto (p ∘ seed e) P.V.f (𝓝 (a e)) :=
    (P.V.ultra.map (p ∘ seed e)).le_nhds_lim
  refine ⟨{
    atSample := a
    tendsto := ha
    rel e := scene H sec hb e (a e)
    isometric := ?_
    report := ?_
  }⟩
  · rintro e _ _ _ _ _ ⟨x, _, hx, hu, rfl, rfl⟩ ⟨y, _, hy, hv, rfl, rfl⟩
    have t := ((sec.continuous_dist (hb hx) (hb hy)).tendsto (a e)).comp (ha e)
    refine tendsto_nhds_unique ?_ (hu.reads_dist hv e)
    exact t.congr fun _ => (h x y hx hy _).symm
  · intro A x hx
    obtain ⟨_, hu, hr⟩ := H.link_iff.mp (S.report x hx)
    exact ⟨_, hu, hr, fun _ => ⟨_, _, hx, hu, rfl, rfl⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

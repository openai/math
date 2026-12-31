module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Current

/-!
# Choosing anchors

Choose once an anchor track for each model (to be used when tame
and above free), agreeing modulo haze with the coast. Existence:
the literal coast intersected with a sufficiently high rail.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {L : PointLift (legMeasure G p)}
  {M N : F.Model} {x : F.Generic} {d : B.D} {s : ℝ}

/-- Valid choice of anchoring track. -/
structure Anchors (p : Nat.Primes) (s : ℝ) (j : PhasePair G p → Gap F) (M : F.Model) (A) :
    Prop where
  track : F.Track p s A
  haze : ∀ᵐ z ∂legMeasure G p, Haze s (j z) A (coast (cone p s M))

def anchor (p : Nat.Primes) (s : ℝ) (j : PhasePair G p → Gap F) (M : F.Model) :=
  Classical.epsilon (Anchors p s j M)

/-- Anchors on a current. -/
structure Moored (R : Radar F) (p : Nat.Primes) (L : PointLift (legMeasure G p)) : Prop
    extends Current R p L where
  choice {s : ℝ} (hs : 0 < s) {M : F.Model} (h : Move F.free M) :
    Anchors p s (R.j p) M (R.anchor p s M)

lemma coast_mono (p : Nat.Primes) (s : ℝ) (h : M ≤ N) :
    coast (cone p s M) ≤ coast (cone p s N) :=
  fun _ => inf_le_inf (F.triangle_mono p s _ h) le_rfl

namespace Current

variable [F.Sound] [AxisAPI] [RRAPI] [OrdinaryAPI]
  [Scope.RoomAPI] [Scope.SunAPI] [SecondCountableTopology G] [BasicAPI]

lemma anchors (k : Current R p L) (hs : 0 < s) (h : Move F.free M) :
    Anchors p s (R.j p) M (anchor p s (R.j p) M) := by
  apply Classical.epsilon_spec
  obtain ⟨d,hd⟩ := h.hop
  obtain ⟨c,hc⟩ := B.bounded_foot (p := p) hs.le hd.compact
  let a := max 0 c
  let X := coast (cone p s M)
  have rolls : F.Rolls p s X :=
    (F.rolls_triangle p s M.val).inf (.const _)
  have lo : F.rail p s 0 ≤ X := by
    intro t
    rw [rail,sub_zero]
    exact le_inf (F.triangle_mono p s t h.le) (F.triangle_le ..)
  refine ⟨X ⊓ F.rail p s a,
    ⟨rolls.inf (F.track_rail p s a).toRolls,
      0,a,le_inf lo (F.rail_mono p s (le_max_left ..)),inf_le_right⟩, ?_⟩
  filter_upwards [k.coast_scalar hs hd.cap] with z hz
  have le : B.foot z s d ≤ a := (le_abs_self _).trans ((hc z).trans (le_max_right ..))
  have thin : Thin s (R.j p z) X (F.rail p s a) :=
    (Thin.le (coast_mono p s hd.bound)).trans hs (hz.2.trans hs (.le (F.rail_mono p s le)))
  exact ⟨.le inf_le_left, by simpa using (Thin.le (le_refl X)).inf hs thin⟩

lemma moored (k : Current R p L)
    (eqn : ∀ s, R.anchor p s = anchor p s (R.j p)) : Moored R p L :=
  ⟨k,fun hs _ h => by rw [eqn]; exact k.anchors hs h⟩

end Current
end OAI.NumberTheory.Langlands.BlochKato.Transverse

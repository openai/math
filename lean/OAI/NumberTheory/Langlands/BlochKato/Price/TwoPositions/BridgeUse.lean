module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Coverage
public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Span.Lift
import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps

/-! # Realizing a pair by a bridge -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions

open scoped Ac
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K]
  {s : Set I} {P : Pre O K s}

namespace Span

lemma pile (i : s) (l : Finset ℕ) {X : P.venue i}
    (z : ℕ → P.V) (h : ∀ a ∈ l, fire (aid X) (z a) = z a)
    (j : s) (ne : j ≠ i)
    {Y : P.venue j} (g : ∀ a ∈ l, fire (aid Y) (z a) = z a) :
    ∃ (W : P.venue i) (w : P.V),
      fire (aid W) w = w ∧ fire (aid Y) w = w ∧
      ∀ a ∈ l, ∃ p : Mor W X, fire p w = z a := by
  obtain ⟨d⟩ := Deck.nonempty X l
  refine ⟨d.obj, ∑ a ∈ l, fire (d.ι a) (z a), ?_, ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => fire_aid ..
  · rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [fire_comm ne, g a ha]
  intro a ha
  refine ⟨d.π a, ?_⟩
  rw [map_sum, Finset.sum_eq_single_of_mem a ha]
  · rw [fire_fire, d.leg a a ha ha, ite_eq_left rfl, h a ha]
  · intro b hb ne
    rw [fire_fire, d.leg b a hb ha, ite_eq_right ne, fire_zero]

lemma stack (S : Span P) (l : Finset ℕ) (z : ℕ → P.V) :
    ∃ (x y : S.venue) (f : ℕ → Mor x y), ∀ a ∈ l, S.channel.val (f a) = z a := by
  have seat i : ∃ X : P.venue i, ∀ a ∈ l, fire (aid X) (z a) = z a := by
    obtain ⟨u, hu, h⟩ := P.toBase.seat P.valid.support i (fun a : l => z a)
    exact ⟨⟨u, hu⟩, fun a ha => h ⟨a, ha⟩⟩
  obtain ⟨X, hX⟩ := seat S.i
  obtain ⟨Y, hY⟩ := seat S.j
  obtain ⟨W, w, wW, wX, p⟩ := pile _ _ _ hY _ S.ne hX
  obtain ⟨V, v, vV, vY, q⟩ := pile _ _ _ hX _ S.ne.symm hY
  let x : S.venue := ⟨X, W, w, wX, wW⟩
  let y : S.venue := ⟨V, Y, v, vV, vY⟩
  have g a : ∃ f : Mor x y, a ∈ l → S.channel.val f = z a := by
    by_cases ha : a ∈ l
    · obtain ⟨b, hb⟩ := p a ha
      obtain ⟨c, hc⟩ := q a ha
      exact ⟨⟨(b, c), hb.trans hc.symm⟩, fun _ => hb⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose f e using g
  exact ⟨x, y, f, e⟩

end Span

/-- The bridge realizes the profile of R and receives thermal functors
from categories with a suitable coupon map. -/
theorem bridge {k : Type} [NormedField k] [IsUltrametricDist k]
    [DecidableEq I] {i j : I} (ne : i ≠ j)
    (R : Room k ({i, j} : Set I)) {w : ℝ} (hw : 0 < w)
    (e : R.width {i, j} = w) :
    ∃ (D : Venue (o k)) (d : Rank D), d.Pays w ∧ R.profile = d.profile i j w ∧
      ∀ {C : Venue (o k)} {r : Rank C}
        {B : TFun C.ac.op (R.toPre.venue (input i j))}
        {A : TFun C (R.toPre.venue (output i j))}
        (m : PairMap R.toPre (input i j) (output i j) B A),
        m.Priced r w → VLinear (C := C.op) B → A.Faithful →
          ∃ F : TFun C D, VLinear F ∧ r.Keeps d F ∧ F.Faithful := by
  let S : Span R.toPre :=
    ⟨input i j, output i j, fun h => ne (congrArg Subtype.val h), rfl⟩
  let d : Rank S.venue := S.channel.rate R.charge hw e
  have p : S.channel.Priced d w :=
    ⟨S.project_linear, fun _ _ f => S.channel.h_rate R.charge hw e f⟩
  refine ⟨S.venue, d, S.channel.pays p.linear d hw p.price,
    p.profile (S.channel.covers_of_surj S.stack) S.both, ?_⟩
  intro C r B A m h l faith
  refine ⟨S.lift m, S.lift_linear m h.linear l, ?_, S.lift_faithful m faith⟩
  intro X Y f
  apply NNReal.eq
  apply (Real.rpow_left_inj (by positivity) (by positivity) hw.ne').mp
  rw [← p.price, S.channel_lift]
  exact h.price f

end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions

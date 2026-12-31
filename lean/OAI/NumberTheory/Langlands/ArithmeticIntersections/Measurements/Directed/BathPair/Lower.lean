module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Formula
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Gen.GenUpper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Loc.LocUpper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ScrollAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairStable

/-!
# Sharp witnesses from the stable price theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

open CategoryTheory.Langlands Probability.Langlands

open Arith MeasureTheory Filter
open scoped Ac NNReal _root_.Topology

variable {I : Type} {t : Timer I} {p : I → Shape}

private lemma traffic {C : Ac} [Tensor C] {k : Kit C} {A B : C}
    {T : Tests p A B} {β ε δ : ℝ}
    (h : PairTest.StableBound t k T β δ) (hδ : δ < ε) :
    Traffic k.rank t T β ε where
  pos := h.good.mono fun _ g => ⟨g.pos_X, g.pos_Y, g.pos_U, g.pos_V⟩
  balance := h.ratio
  rate := h.rate
  slack := h.slack ε hδ

variable {R : Arith}

private lemma calm {X : I → R.Bundle}
    (h : ∃ r, ∀ᶠ i in t.fl, FitsBand (X i) (r * t.N i)) : Calm t X :=
  h.imp fun _ hr => hr.mono fun _ hi => hi.2

namespace Gen

variable [Compatible R] [BandAPI R] [GenScrollAPI R] [SingAPI R.G]
    {A B : Cat R}

private theorem formula (duel : Junction.DuelTheorem) (st : StablePriceTheorem)
    (v : R.Place)
    (hp : ∀ i, Fintype.card (p i).pos = t.n i)
    (ha : Bundle.BoundedSlopes A) (hb : Bundle.BoundedSlopes B)
    (f : Mor A B) (c e : ℝ≥0) (s r : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    Formula t p f c e s r d where
  capped := base_cap ha hb ..
  upper h := h.upper hp ha hb hd
  lower z ε hε hz := by
    let o : Observation I (Cat R) :=
      ⟨I, id, t.u, fun _ => genScroll ∅, genScroll ∅⟩
    have hl : o.Law t (genKit ∅) :=
      ⟨tendsto_id, fun _ => genScroll_law ∅, genScroll_law ∅,
        fun _ _ _ _ => tendsto_const_nhds⟩
    have duel' : Pricing.HasDuels t (genKit ∅) o :=
      duel R v (Tensor.onStamp (Cat R)) (genKit ∅) t o
        (Junction.genScroll_source ∅ o fun _ => rfl) hl
    have strike : ↑(z - (s-r)) < thermal (o.base.law (.leaf A c) (.leaf B e) f) d :=
      (price_shift (raw_bounded ha c) (raw_bounded hb e) (arr f) s r z hd).mp hz
    obtain ⟨T, u, β, hT, gain, win⟩ := st hl duel' hp
      ((genKit_good _).mpr ha) ((genKit_good _).mpr hb) hd strike (half_pos hε)
    let g i := style (T i) c e (t.N i * s) (t.N i * r)
    have hi : ∀ᶠ i in t.fl, integral (T i) :=
      hT.good.mono fun _ h l => ⟨h.enter l, h.exit l⟩
    refine ⟨T, g, u+(s-r), β,
      ⟨traffic hT (half_lt_self hε), ?_, ?_⟩,
      ⟨calm hT.stable_X, calm hT.stable_Y, calm hT.stable_U, calm hT.stable_V,
        hi, fun _ => rfl⟩,
      by linarith⟩
    · filter_upwards [hT.good, hi] with i h h'
      exact honors_style ((genKit_good _).mp h.good_X) ((genKit_good _).mp h.good_Y)
        ((genKit_good _).mp h.good_U) ((genKit_good _).mp h.good_V) h' ..
    · obtain ⟨δ, hδ, h⟩ := gain
      refine ⟨δ, hδ, ?_⟩
      change ∀ᶠ i : I in t.fl, _ at h
      filter_upwards [hT.good, h] with i h' gain_i
      unfold g
      rw [style_call ((genKit_good _).mp h'.good_X) ((genKit_good _).mp h'.good_Y)
        ((genKit_good _).mp h'.good_U) ((genKit_good _).mp h'.good_V),
        show t.N i * (u + (s-r)) - (t.N i * s - t.N i * r) = t.N i * u by ring]
      exact gain_i

end Gen

namespace Loc

variable [SlopeTensor R] [Compatible R] [BandAPI R] [LocScrollAPI R] [LocalSingAPI R]
    {v : R.Place} [v.Central] {A B : v.L}

private theorem formula (duel : Junction.DuelTheorem) (st : StablePriceTheorem)
    (hp : ∀ i, Fintype.card (p i).pos = t.n i)
    (g : Glass t v)
    (ha : Bundle.BoundedSlopes A) (hb : Bundle.BoundedSlopes B)
    (f : Mor A B) {d : ℝ} (hd : 0 ≤ d) :
    Formula g p f d where
  capped := cap g.here f
  upper h := h.upper hp hd
  lower z ε hε hz := by
    let o : Observation I v.L :=
      ⟨g.J, g.proj, g.filter, fun j => locScroll v (g.term j), locScroll v g.here⟩
    have hl : o.Law t (localKit v) :=
      ⟨g.pushProj, fun _ => locScroll_law v _, locScroll_law v _, fun _ _ a x =>
        ((v.continuous_singCall a x).tendsto _).comp g.converges⟩
    have duel' : Pricing.HasDuels t (localKit v) o :=
      duel R v (Tensor.onStamp v.L) (localKit v) t o
        (Junction.locScroll_source v o fun j => ⟨g.term j, rfl⟩) hl
    have strike : ↑z < thermal (o.base.law (.leaf A 0) (.leaf B 0) f) d := hz
    obtain ⟨T, u, β, hT, gain, win⟩ := st hl duel' hp
      ((localKit_good v _).mpr ha) ((localKit_good v _).mpr hb) hd strike (half_pos hε)
    refine ⟨T, u, β, ⟨traffic hT (half_lt_self hε), ?_, gain⟩,
      ⟨calm hT.stable_X, calm hT.stable_Y, calm hT.stable_U, calm hT.stable_V,
        hT.good.mono fun _ h l => ⟨h.enter l, h.exit l⟩⟩,
      win⟩
    have cheap {S T : v.L} {a : Mor S T} (h : lifts a) : v.HasBound a 0 := by
      obtain ⟨b, rfl⟩ := h
      exact v.hasBound_atL b
    exact hT.good.mono fun _ h =>
      ⟨(localKit_good v _).mp h.good_X, (localKit_good v _).mp h.good_Y,
        (localKit_good v _).mp h.good_U, (localKit_good v _).mp h.good_V,
        fun l => cheap (h.enter l), fun l => cheap (h.exit l)⟩

end Loc

theorem formula [Compatible R] [SlopeTensor R] [BandAPI R]
    [GenScrollAPI R] [LocScrollAPI R] [SingAPI R.G] [LocalSingAPI R]
    (duel : Junction.DuelTheorem) (st : StablePriceTheorem) (v : R.Place) :
    PairFormula R where
  gen _ _ hp _ _ ha hb := Gen.formula duel st v hp ha hb
  loc _ _ hp _ _ g _ _ ha hb := Loc.formula duel st hp g ha hb

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

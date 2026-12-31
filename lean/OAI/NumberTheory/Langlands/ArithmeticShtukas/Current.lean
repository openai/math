module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Relative
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Over
import OAI.NumberTheory.Langlands.UFrame.Cascade
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Volume ratios *after* the year

An aligned ratio, or `Current`, witnesses near slot-uniformity of
clock prices through a mission. It is enough to know uniformity after
the source year, even before entering an epoch. Witnessed by
compact displacement `d`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply

section

variable {L : Type} {c : ClockData L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- Two-tier displacement for schedules of colors. -/
def Current (b : U.Branch V) (F : Face)
    (s : I → Schedule c) (t : J → Schedule c) (d : L → ℝ) : Prop :=
  ∃ k : I → L → ℝ, Tendsto k U.f (𝓝 d) ∧ ∀ a ∈ F, ∀ᶠ i in U.f,
    Tendsto (fun j => (t j).relative a - (s i).relative a) (b.over i).f
      (𝓝 (c.shift (k i) 0))

namespace Current

variable {b : U.Branch V} {F : Face} {s : I → Schedule c} {t : J → Schedule c} {d : L → ℝ}

lemma from_global [Finite L] {k : J → L → ℝ} (hk : Tendsto k V.f (𝓝 d))
    (h : ∀ a ∈ F, ∀ᶠ i in U.f, Tendsto (fun j =>
      (t j).relative a - c.shift (k j) ((s i).relative a)) (b.over i).f (𝓝 0)) :
    Current b F s t d := by
  let p i := Classical.epsilon (fun z => Tendsto k (b.over i).f (𝓝 z))
  have he : ∀ᶠ i in U.f, Tendsto k (b.over i).f (𝓝 (p i)) :=
    (b.cascade.limit ⟨_, hk⟩).mono fun _ hi => Classical.epsilon_spec hi
  refine ⟨p, Over.tendsto_of_fiber b he hk, fun a ha => ?_⟩
  filter_upwards [he, h a ha] with i hi hs
  refine (((c.continuous_shift.tendsto _).comp (hi.prodMk_nhds hs))).congr fun j => ?_
  funext w
  simp only [Function.comp_apply, Pi.sub_apply, ClockData.shift_apply]
  abel

lemma congr {u v} (hs : ∀ a ∈ F, ∀ᶠ i in U.f, (s i).relative a = (u i).relative a)
    (ht : ∀ a ∈ F, ∀ᶠ j in V.f, (t j).relative a = (v j).relative a)
    (h : Current b F s t d) : Current b F u v d := by
  obtain ⟨k, hk, hl⟩ := h
  refine ⟨k, hk, fun a ha => ?_⟩
  filter_upwards [hl a ha, hs a ha, b.cascade (ht a ha)] with i hi hi' hj
  exact hi.congr' (hj.mono fun _ hj => by rw [hi', hj])

end Current

/-- Schedule of a ramp with reference. -/
abbrev settlementSchedule (r : I → L → ℝ) (x : Ramp c I) (i : I) :=
  Schedule.prefab (r i) (x.colors i)

/-- Mission to years folding same turn at every name. -/
lemma Current.visit {b : U.Branch V} {r : I → L → ℝ} {x : Ramp c I}
    {t : J → Schedule c} {l : I → L → ℝ} {d}
    (hd : Tendsto (r - l) U.f (𝓝 d))
    (h : ∀ a ∈ x.shape, ∀ᶠ j in V.f, (t j).relative a =
      c.shift (-l (b.base j)) (x.col a (b.base j))) :
    Current b x.shape (settlementSchedule r x) t d := by
  refine ⟨_, hd, fun a ha => ?_⟩
  filter_upwards [b.cascade (h a ha)] with i hi
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hi, b.back i] with j hj hb
  rw [hj, hb]
  change _ = _ - c.shift (-r i) (x.col a i)
  funext w
  simp only [ClockData.shift_apply, Pi.sub_apply, sub_eq_add_neg, ClockData.extend_add,
    ClockData.extend_neg, Pi.zero_apply, Pi.neg_apply, Pi.add_apply]
  abel

end

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {x : Ramp g.clock I} {y : Ramp g.clock J}
    {h : J → s.Packet → TimeGroup K}
    {e : Excursion g K s I} {k : J → s.Packet → ℤ}

variable {b : U.Branch V} {d : g.d.Leg → ℝ}

omit [Evaluators K] [GalCompact K] [Group K] [TopologicalSpace K] in
lemma Config.Twine.current (ht : g.Twine s b h x y) {r} (hd : g.DriftTo s V h r d) :
    Current b x.shape (settlementSchedule 0 x) (settlementSchedule r y) d := by
  refine .from_global hd fun a ha => ?_
  filter_upwards [ht.weft _ ha] with i hi
  refine hi.congr fun j => ?_
  change _ = g.clock.shift (-r j) (y.col a j) -
    g.clock.shift _ (g.clock.shift (-0) (x.col a i))
  funext w
  simp only [ClockData.shift_apply, Pi.sub_apply, sub_eq_add_neg, ClockData.extend_add,
    ClockData.extend_neg, ClockData.extend_zero, Pi.zero_apply, Pi.neg_apply, Pi.add_apply]
  abel

lemma Excursion.Exposure.current (he : e.Exposure S b k x y)
    {t : J → Schedule g.clock}
    (hy : ∀ a ∈ x.shape, ∀ᶠ j in V.f, (t j).relative a = y.col a j)
    {z} (hz : Tendsto e.pre U.f (𝓝 z)) :
    Current b x.shape (settlementSchedule 0 x) t (g.lag s z) := by
  refine (he.twine.current (.zero (hz.comp b.tendsto))).congr (by intros; exact .of_forall fun _ => rfl)
    fun a ha => (hy a ha).mono fun j hj => ?_
  rw [hj]
  change g.clock.shift (-0) _ = _
  rw [neg_zero, ClockData.shift_zero]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas

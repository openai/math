module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ExposureOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Over
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Generic to generic motion

Factor an arbitrary weave as
* pointwise compact motion on the source years
* redo (infinitesimal repetition)
up to near motion.
An exposure-comparison for redo lets us use the very same excursion
and actual mission at source and target. This is convenient because
target poses might not agree exactly with source poses before branching.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

variable {b : U.Branch V}

variable {x : Ramp g.clock I} {y : Ramp g.clock J}
    {h : J → s.Packet → TimeGroup K}
    {e : Excursion g K s I} {k : J → s.Packet → ℤ}

namespace Config

omit [Evaluators K]

lemma Weave.windNear (hw : g.Weave s V h) (b : U.Branch V) :
    ∃ p : I → s.Packet → TimeGroup K, g.Weave s U p ∧
      g.WindNear s b h (p ∘ b.base) := by
  obtain ⟨p, hp⟩ : ∃ p : I → s.Packet → TimeGroup K,
      ∀ᶠ i in U.f, Tendsto h (b.over i).f (𝓝 (p i)) :=
    U.eventually_exists.mp (b.cascade.limit hw.lim)
  obtain ⟨_, hz⟩ := hw.lim
  refine ⟨p, ⟨?_, _, Over.tendsto_of_fiber b hp hz⟩, ?_⟩
  · filter_upwards [hp, b.cascade hw.stabilizes] with i hi hj
    obtain ⟨_, h, h'⟩ := (hj.and (g.stabilizes_eventually s hi)).exists
    exact h'.mp h
  · filter_upwards [hp] with i hi
    have hi' := hi.mul (tendsto_const_nhds (x := (p i)⁻¹))
    rw [mul_inv_cancel] at hi'
    refine hi'.congr' ?_
    filter_upwards [b.back i] with j hj
    simp [hj]

lemma Weave.factor (hw : g.Weave s V h) (ht : g.Twine s b h x y) :
    ∃ p : I → s.Packet → TimeGroup K, g.Weave s U p ∧
      g.WindNear s b h (p ∘ b.base) ∧ Redo b (g.relagRamp s p x) y := by
  obtain ⟨p, hp, hn⟩ := hw.windNear b
  refine ⟨p, hp, hn, ht.shape, ?_⟩
  intro a ha
  filter_upwards [(hn.twine ht).weft a ha] with i hi
  have h := hi.add (tendsto_const_nhds (x := (g.relagRamp s p x).col a i))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [b.back i] with j hj
  rw [Function.comp_apply, hj]
  exact sub_add_cancel _ _

end Config

namespace Excursion

lemma redo_hues (hw : Redo b x y) (e : Excursion g K s I) :
    Redo b (e.hues x) ((e.map b.base).hues y) where
  shape := hw.shape
  cols a ha := by
    filter_upwards [hw.cols a ha] with i hi
    refine (((g.clock.continuous_shift_right (g.lag s (e.pre i))).tendsto _).comp hi).congr' ?_
    filter_upwards [b.back i] with j hj
    subst i
    rfl

lemma Eligible.redo (he : e.Eligible S U x) (hw : Redo b x y) :
    (e.map b.base).Eligible S V y := by
  refine ⟨⟨hw.shape ▸ he.nonempty, ?_⟩, he.ok.map b.reindex⟩
  intro a ha
  have ha' := hw.shape.symm ▸ ha
  obtain ⟨_, ht, hr⟩ := he.all _ ha'
  exact ⟨_, Over.tendsto_fiber b ((redo_hues hw e).cols _ ha') ht, hr⟩

variable {L : Type} {W : UFrame L} {d : V.Branch W} {z : Ramp g.clock L}

/-- Same exposure after redo: compose branches, no new mission.
`drives` agrees definitionally. -/
lemma Exposure.of_redo {q} (he : e.Eligible S U x) (hw : Redo b x y)
    (hE : (e.map b.base).Exposure S d q y z) :
    e.Exposure S (b.trans d) q x z := by
  refine ⟨he, ?_, (redo_hues hw e).trans hE.redo⟩
  filter_upwards [b.cascade hE.escapes] with i hi
  exact ⟨fun a => (d.restage (b.over i)).limits (hi.mono fun _ h => h.high a),
    fun _ _ hn => (d.restage (b.over i)).limits (hi.mono fun _ h => h.sep hn)⟩

end Excursion
end OAI.NumberTheory.Langlands.ArithmeticShtukas

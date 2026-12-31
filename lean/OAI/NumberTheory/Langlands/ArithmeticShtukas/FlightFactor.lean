module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ExposureOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Over
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Specialize through lag

Each visit after a flight can be matched by an exposure (with exactly
the same folded clocks), **after** prepending a compact motion.
The composite motion differs from the flight only by an infinitesimal
after each year.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

/-- Folded ramp for a long visit. -/
abbrev LongVisit.foldRamp (v : LongVisit g K I) (x : Ramp g.clock I) :=
  x.shift (fun i => -v.lag i)

lemma LongVisit.foldRamp_colors (v : LongVisit g K I) (x : Ramp g.clock I) (i a) :
    (v.foldRamp x).colors i a = g.clock.fold v.d.p (v.fold i) (x.colors i a) :=
  rfl

variable {x : Ramp g.clock I} {y : Ramp g.clock J}
    {h : J → s.Packet → TimeGroup K}
    {e : Excursion g K s I} {k : J → s.Packet → ℤ}

namespace Config

variable {b : U.Branch V} {q : Lander g K s J}

private lemma motion_redo {p : I → s.Packet → TimeGroup K}
    (ht : g.Twine s b ((p ∘ b.base) * q.motion) x y) :
    Redo b (g.relagRamp s p x) (q.visit.foldRamp y) where
  shape := ht.shape
  cols a ha := by
    let z := g.relagRamp s p x
    have hw : g.Weft s b q.motion (z.col a) (y.col a) :=
      Weft.relag_iff.mpr (ht.weft _ ha)
    filter_upwards [hw] with i hi
    have hm (j) : g.lag s (q.motion j) = q.visit.lag j := g.lag_frobs _ s _
    have hh := hi.add (tendsto_const_nhds (x := z.col a i))
    rw [zero_add] at hh
    refine hh.congr fun j => ?_
    rw [hm]
    change _ = g.clock.shift (-q.visit.lag j) (y.col a j)
    funext c
    simp only [Pi.add_apply, Pi.sub_apply, ClockData.shift_apply, ClockData.extend_neg,
      Pi.neg_apply]
    abel

lemma Buffets.windNear (hq : g.Buffets S s b h q)
    (hs : ∀ᶠ j in V.f, g.Stabilizes s (h j)) :
    ∃ p : I → s.Packet → TimeGroup K, g.Weave s U p ∧
      g.WindNear s b h ((p ∘ b.base) * q.motion) := by
  obtain ⟨z, hz⟩ := hq.offset
  refine ⟨fun _ => z, Weave.const ?_, ?_⟩
  · have he := g.stabilizes_eventually s (b.limits hz)
    obtain ⟨_, hs, hr, he⟩ := (hs.and (hq.visit.restores.and he)).exists
    exact he.mp (hs.mul (Stabilizes.inv hr))
  · filter_upwards [hz] with i hi
    simpa [mul_assoc] using hi.mul (tendsto_const_nhds (x := z⁻¹))

lemma Buffets.exposure (hq : g.Buffets S s b h q)
    (hs : ∀ᶠ j in V.f, g.Stabilizes s (h j))
    (ht : g.Twine s b h x y)
    (hy : _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Variegated (q.visit.Color V) y) :
    ∃ p, g.Weave s U p ∧ g.WindNear s b h ((p ∘ b.base) * q.motion) ∧
      (Excursion.straight g s I q.d).Exposure S b q.k
        (g.relagRamp s p x) (q.visit.foldRamp y) := by
  obtain ⟨p, hp, hn⟩ := hq.windNear hs
  have hw := motion_redo (hn.twine ht)
  refine ⟨p, hp, hn,
    ⟨⟨?_, ?_⟩, Excursion.straight_ok hq.prime⟩,
    hq.ok.mono (fun _ h => h.escapes), ?_⟩
  · exact ht.shape.symm ▸ hy.nonempty

  · intro a ha
    obtain ⟨_, hr, ht'⟩ := hy.all a (ht.shape ▸ ha)
    exact Excursion.straight_color.mpr
      ⟨_, Over.tendsto_of_fiber b (hw.cols _ ha) ht', hr⟩
  · simpa only [Excursion.hues, Excursion.straight, relagRamp_one] using hw

lemma Flight.factor {a} (hf : g.Flight S s b h a)
    (ht : g.Twine s b h x y)
    (hy : _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Variegated (a.Color V) y)
    {v} (hv : v ∈ a.visits) :
    ∃ p k, (∀ j, k j ∘ s.pack = v.k j) ∧ g.Weave s U p ∧
      let e := Excursion.straight g s I v.d
      e.Exposure S b k (g.relagRamp s p x) (v.foldRamp y) ∧
      g.WindNear s b h ((p ∘ b.base) * e.drives b k) := by
  obtain ⟨q, rfl, hq⟩ := hf.visits _ hv
  obtain ⟨p, hp, hn, he⟩ := hq.exposure hf.stabilizes ht
    ⟨hy.nonempty, fun _ ha => hy.all _ ha _ hv⟩
  refine ⟨p, q.k, fun _ => rfl, hp, he, ?_⟩
  have eq : (Excursion.straight g s I q.visit.d).drives b q.k = q.motion :=
    funext fun j => one_mul (q.motion j)
  rwa [eq]

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas

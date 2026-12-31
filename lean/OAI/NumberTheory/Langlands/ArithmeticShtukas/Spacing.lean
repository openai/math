module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cases
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Separating packets

Take any offset motion at each packet. A sufficient spacing criterion
for having the shifted clocks in the regular range is expressed using
a bound on all the old clocks.

We provide a simple integer bound on any palette for which a choice
year by year stabilizes for eligible generic palettes.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace Spacing

open Supply

/-- Spacing for packet offsets, given clock bound `B`, range `P`. -/
structure Gaps {m : ℕ} (f : Fin m → ℝ) (B P : ℝ) : Prop where
  low : 1/2 ≤ P
  start (a) : B + 1/2 ≤ f a
  stop (a) : f a + B < P
  gap {a b} : a < b → f a + 2 * B < f b

lemma range {t : g.clock.Color} {B P : ℝ} {f : s.Packet → ℝ}
    (ht : g.d.Packets g.clock s.pack t)
    (hb : ∀ j, |t j| ≤ B) (h : Gaps f B P) :
    g.d.Range g.clock P (g.clock.shift (g.d.highOnly (f ∘ s.pack)) t) := by
  let t' := g.clock.shift (g.d.highOnly (f ∘ s.pack)) t
  have ht' : g.d.Packets g.clock s.pack t' := ht.shift f
  have high (i j) : g.clock.time t' (.inl (.inr i)) j ∈
      Set.Icc (f (s.pack i) - B) (f (s.pack i) + B) := by
    let k : g.clock.Jump := ⟨.inl (.inr i), j⟩
    change t k + f (s.pack i) ∈ _
    constructor
    · linarith [(abs_le.mp (hb k)).1]
    · linarith [(abs_le.mp (hb k)).2]

  have low (i j) : 1/2 ≤ g.clock.time t' (.inl (.inr i)) j :=
    le_trans (by linarith [h.start (s.pack i)]) (high i j).1
  refine ⟨⟨⟨ht'.basic, ?_⟩, ?_, fun i j => (ht'.low i j).2⟩, ?_⟩
  · refine (g.d.order_pairwise _).mpr ⟨ht'.low_order, ?_,
      fun i k j l => (ht'.low i j).2.trans_le (low k l)⟩
    intro i k hik
    rcases (s.pack_mono hik.le).eq_or_lt with e | e
    · exact ht'.high_order _ _ hik e
    intro j l
    exact ((high i j).2.trans_lt (by linarith [h.gap e])).trans_le (high k l).1
  · rintro ⟨((i|i)|i), j⟩
    · exact (ht'.low i j).1
    · exact (by norm_num : (0:ℝ) < 1/2).trans_le (low i j)
    · exact isEmptyElim i
  · rintro ⟨((i|i)|i), j⟩
    · exact (ht'.low i j).2.trans_le h.low
    · exact (high i j).2.trans_lt (h.stop _)
    · exact isEmptyElim i

/-- A crude clock bound. -/
def size (g : Config F) (z : Face) (t : Col → g.clock.Color) : ℕ :=
  z.sup fun a => Finset.univ.sup fun j => ⌈|t a j|⌉₊

lemma size_le {z : Face} {t : Col → g.clock.Color} {N : ℕ} :
    size g z t ≤ N ↔ ∀ a ∈ z, ∀ j, |t a j| ≤ N := by
  simp [size, Finset.sup_le_iff, Nat.ceil_le]

lemma size_stable {x : Ramp g.clock I} (hx : g.Variegated s U x) :
    ∃ N, ∀ᶠ i in U.f, size g x.shape (x.colors i) = N := by
  let t a := U.f.limUnder (x.col a)
  let N := size g x.shape t + 1
  have he : ∀ᶠ i in U.f, ∀ a ∈ x.shape, ∀ j, |x.col a i j| ≤ N := by
    refine (eventually_all_finite x.shape.finite_toSet).mpr
      fun a ha => eventually_all.mpr fun j => ?_
    have ht : Tendsto (x.col a) U.f (𝓝 (t a)) := by
      obtain ⟨_, ht, _⟩ := hx.all _ ha
      rwa [show t a = _ from ht.limUnder_eq]
    refine (tendsto_pi_nhds.mp ht j).abs.eventually (ge_mem_nhds ?_)
    exact (size_le.mp le_rfl _ ha j).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  have hf : ∃ᶠ i in U.f, ∃ n : Fin (N+1), size g x.shape (x.colors i) = n :=
    he.frequently.mono fun i hi => ⟨⟨_, Nat.lt_succ_of_le (size_le.mpr hi)⟩, rfl⟩
  obtain ⟨n, hn⟩ := frequently_exists.mp hf
  exact ⟨n, Ultrafilter.frequently_iff_eventually.mp hn⟩

end Spacing
end OAI.NumberTheory.Langlands.ArithmeticShtukas

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Expedition
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Verse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park

/-!
# Matching views at hosted rows

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

variable {H : Type} {X : UFrame H} {M : Manifest V X}
    {x y z : Lander g K s H} {v : H → Vista g K}
    {p : Spark g}

variable {δ : g.d.Leg → ℝ} {d : H → g.d.Leg → ℝ}
variable {q : Fuel} {t : Tempo V} {i j : R.Pad V}

abbrev Lander.halo (x : Lander g K s H) (X : UFrame H) (p : Spark g)
    (d : H → g.d.Leg → ℝ) :=
  (x.visit.foldRamp (p.spin X d).toRamp).colors

namespace Manifest

omit [Serre.Available]

lemma Expedition.shows (h : M.Expedition v x δ) :
    ∀ᶠ k in X.f, ((M.solo v x).plan k).Shows x.d (x.turns k) := by
  filter_upwards [h.room, h.visit.stop_ok, h.visit.nonneg, h.visit.mono,
    h.visit.visit.restores] with k hk hs h0 hm hr
  exact ⟨Or.inr List.mem_cons_self, ⟨hs.left, fun j =>
    lt_of_lt_of_le (lt_add_of_pos_left _ (by norm_num : (0 : ℝ) < 1/2)) (hk.room j)⟩,
    h0, hm, hr⟩

lemma Sojourn.range (h : M.Sojourn v x δ p d) :
    ∀ᶠ k in X.f, ∀ z ∈ p.face, g.d.Range g.clock x.d.P (x.halo X p d k z) := by
  rw [Filter.eventually_all_finset]
  intro z hz
  have c := (h.opens.out.spin h.short).all z hz x.visit List.mem_cons_self
  exact c.range.mono fun k hk => by
    unfold Lander.halo
    rw [LongVisit.foldRamp_colors]
    exact hk


abbrev vane (M : Manifest V X) (p : Spark g) (d : H → g.d.Leg → ℝ) (k) :=
  M.patch (M.flag p d) k

lemma halo (M : Manifest V X) (x : Lander g K s H) (p : Spark g) (d) (k l) (z) :
    g.clock.fold x.d.p (x.fold k) ((M.vane p d k).colors l z) = x.halo X p d k z := by
  unfold Lander.halo
  rw [LongVisit.foldRamp_colors]
  change g.clock.fold x.d.p (x.fold k) ( (p.spin X d).colors (M.row (M.slice k l)) z) = _
  rw [M.row_slice]
  rfl

lemma view (M : Manifest V X) (x : Lander g K s H) (p : Spark g) (d) (k) :
    FoldView x.d (x.turns k) (M.vane p d k) (x.halo X p d k) :=
  fun l z _ => M.halo x p d k l z

end Manifest
end OAI.NumberTheory.Langlands.ArithmeticShtukas

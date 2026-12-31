module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SparkPlan
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galaxy
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Absolute geometry at a split donor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable (g K) in
/-- A good split donor. -/
structure Pole where
  d : Donor K
  good : d.p ∉ g.S₀
  split : g.SplitAt d

namespace Pole

variable (q : Pole g K) (G : Galaxy g K)

abbrev orbit := G.orbit q.d q.good

variable (k : g.d.High → ℤ)

abbrev lag := g.d.highLag q.d.p k

/-- The exact-lag placement of a spark. -/
def atLag (b : Spark g) := b.atTurn (q.lag k)

/-- Transport to the cut at zero. -/
def back := (q.orbit G).move (-k)

/-- State sent to the creator by exact-lag placement. -/
def z := q.back G k (q.orbit G).z

lemma cycles (i) : g.cyclesAt q.d i = 1 := by
  have : g.perm q.d.F = 1 := by rw [g.perm_apply, q.split, map_one]
  simp [Config.cyclesAt, this]

lemma turns : g.turnsAt q.d k = k := by funext; simp [Config.turnsAt, q.cycles]
lemma laps : g.lapsAt q.d k = k := by funext; simp [Config.lapsAt, q.cycles]

lemma fixes : g.Fixes (q.d.frobs k) :=
  q.turns k ▸ g.fixes_turnsAt q.d k

lemma z_eq : q.z G k = G.refund q.d q.good k := by
  unfold Galaxy.refund DetOrbit.refund
  rw [q.laps]
  rfl

lemma back_z (l) : q.back G k (q.z G l) = q.z G (k + l) := by
  unfold z back
  rw [neg_add, DetOrbit.move_add]
  rfl

abbrev visit : Visit g K := .high q.d k
abbrev cut (v : Vista g K) := v.cut q.d (g.d.highFold k)

/-- Turns that preserve high order and have room for all short sparks. -/
structure Site (v : Vista g K) : Prop where
  fresh : v.Fresh q.d
  nonneg : 0 ≤ k
  mono : Monotone k
  margin : ∀ j, 1/2 + q.lag k j ≤ v.B - 1

variable {q k} {v : Vista g K}

namespace Site

lemma zero (h : v.Fresh q.d) (hb : 3/2 ≤ v.B) : q.Site 0 v where
  fresh := h
  nonneg := le_rfl
  mono := monotone_const
  margin j := by simpa [lag] using (show (1/2 : ℝ) ≤ v.B - 1 by linarith)

variable (h : q.Site k v) {b : Spark g}
include h

lemma room (j) : 1/2 + q.lag k j ≤ v.B :=
  (h.margin j).trans (sub_le_self _ zero_le_one)

lemma vista : v.OK := h.fresh.vista

lemma safe : v.Safe q.d (g.d.highFold k) where
  alcove := Lists.alcove_highFold h.nonneg h.mono
  bound i := lt_of_lt_of_le (lt_add_of_pos_left _ (by norm_num)) (h.room i)

lemma visit : (q.visit k).OK :=
  ⟨q.good, h.safe.alcove, h.safe.alcove, Or.inl rfl⟩

lemma ok : (q.cut k v).OK := h.fresh.cut h.safe.alcove

lemma fits (hb : b.Short) : (q.atLag k b).All (q.cut k v).Fits := by
  refine (b.atTurn_all _).mpr fun a => Vista.cut_fits.mpr ?_
  refine ⟨⟨⟨(hb.short a).range.regular.shift_highLag h.nonneg h.mono _, ?_⟩,
    (hb.rat a).shift_lag q.d.p.property.pos _⟩,
    (hb.short a).chamber_shift q.d.p.property.one_lt _⟩
  rintro ⟨j | j, l⟩
  · exact (add_lt_add_left ((hb.short a).range.lt _) _).trans_le (h.room j)
  · exact isEmptyElim j

lemma plain (hb : b.Short) : (q.atLag k b).All v.plain.Fits :=
  fun i => (h.fits hb i).vista.plain

end Site

variable (q) in
/-- The states over available sites span the pole orbit. -/
def Full (v : Vista g K) : Prop :=
  Submodule.span ℂ ((q.z G) '' {k | q.Site k v}) = ⊤

end Pole
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

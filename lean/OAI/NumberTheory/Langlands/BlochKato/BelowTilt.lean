module

public import OAI.NumberTheory.Langlands.BlochKato.Energy
public import OAI.NumberTheory.Langlands.BlochKato.Below
import OAI.NumberTheory.Langlands.BlochKato.CopiesTilt
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # Tilts of stage plans -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter _root_.MeasureTheory
open scoped Topology

lemma rate_below [ReplicaAPI] {K : LabelKit} (X : Geo K) (A) (d n) :
    rate X (rep n A) = (repScale d n ^ 2)⁻¹ * rate (replica d X) A := by
  induction n with
  | zero =>
    rw [(ReplicaAPI.isReplica d X).rate, repScale_zero, inv_mul_cancel_left₀
      (pow_ne_zero _ d.property.ne')]
    rfl
  | succ n ih =>
    rw [show rep (n+1) A = (rep n A).prod (rep n A) by rfl, rate_prod, ih,
      repScale_succ, mul_pow, inv_pow, Real.sq_sqrt (by norm_num), mul_inv_rev, inv_inv]
    ring

set_option backward.isDefEq.respectTransparency.types false in
lemma Tone.copies_bound {A : Lab finiteKit} {t : Tone A} {C : ℝ}
    (h : ∀ a b, |t a b| ≤ C) (n) : ∀ a b, |t.copies n a b| ≤ C := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro a b
    rw [copies, product]
    split_ifs
    · exact ih ..
    · exact ih ..
    rcases max_choice (t.copies n a.1 b.1) (t.copies n a.2 b.2) with e|e <;>
      rw [e] <;> exact ih ..

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {A : Lab finiteKit}
  {p : Nat.Primes} {M : Mesh}

namespace Bend

def below (t : Bend G M p A) (d : PosReal) (n) : Bend G M p (rep n A) where
  active := t.active
  target j z := Tone.copies n (t.target j z)
  twice z := (repScale d n ^ 2)⁻¹ * t.twice z

lemma below_bill (t : Bend G M p A) (d n) :
    (t.below d n).bill = (repScale d n ^ 2)⁻¹ * t.bill := by
  simp only [below, bill, integral_const_mul]

lemma Valid.below [ReplicaAPI] {t : Bend G M p A} {d} {X : Geo finiteKit} {s : Script B.D A}
    (h : t.Valid (rate (replica d X)) s) (n) :
    (t.below d n).Valid (rate X) (s.copies n) where
  active := h.active
  meas j := (Tone.continuous_copies _).measurable.comp (h.meas j)
  bounded := h.bounded.imp fun _ hb j z => Tone.copies_bound (hb j z) n
  meas_twice := measurable_const.mul h.meas_twice
  bounded_twice := by
    obtain ⟨C,hc⟩ := h.bounded_twice
    refine ⟨|(repScale d n ^ 2)⁻¹| * C,fun z => ?_⟩
    simp only [Bend.below, abs_mul]
    exact mul_le_mul_of_nonneg_left (hc z) (abs_nonneg _)
  can z hz := by
    have e : (s.copies n).beam z = fun b => Tone.copies n (s.beam z b) := by
      funext b; cases b <;> simp [Script.beam]
    rw [e]
    exact (h.can z hz).copies n (by positivity) (fun L => rate_below X L d n)

end Bend

variable {F : Fan} {L : Lottery}

def Tilts.below (t : Tilts G F L A) (d : PosReal) (n) : Tilts G F L (rep n A) :=
  fun k p => (t k p).below d n

set_option backward.isDefEq.respectTransparency.types false in
lemma Tilts.below_bill (t : Tilts G F L A) (d n) :
    (t.below d n).bill = (repScale d n ^ 2)⁻¹ * t.bill := by
  simp only [bill, below, Bend.below_bill, ← Finset.mul_sum, Lottery.avg_mul_left]

lemma Pickup.Valid.below {t : Tilts G F L A} {s : Pickup G F L}
    (h : s.Valid B t) (d n) : s.Valid B (t.below d n) :=
  ⟨h.test,h.meas,h.bounded,h.supported⟩

namespace Engine

variable {d : PosReal} {P : Plan (E.repl d).remote A} {t : Tilts G F P.both A}

lemma Allows.below [ReplicaAPI] (h : (E.repl d).Allows P t) (hp : P.Valid) (n v) :
    E.Allows (P.below n v) (t.below d n) where
  good := h.good
  valid k p := by
    rw [hp.cell_below]
    exact (h.valid k p).below n

lemma Pays.tendsto_net (h : E.Pays d) (hp : P.Valid) (t : Tilts G F P.both A)
    {v} (hv : E.remote.RepRefs v P.rig) :
    Tendsto (fun n => repScale d n ^ 2 * E.net (P.below n (v n)) (t.below d n))
      UFrame.omega.f (𝓝 ((E.repl d).net P t)) := by
  refine ((h.tendsto_cost hp hv).sub_const (t.bill / 2)).congr fun n => ?_
  rw [net, mul_sub, Tilts.below_bill, ← mul_div_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero _ (repScale_pos d n).ne')]

end Engine
end OAI.NumberTheory.Langlands.BlochKato

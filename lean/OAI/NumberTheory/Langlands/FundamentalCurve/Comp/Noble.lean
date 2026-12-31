module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Palace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo.Mechanism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-! Packed primal label data for building a Shirt. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Reversal Shutter
open scoped Ac

variable {E B : Base} {L : ℝ}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] [Fintype G]
variable {y : Duo E B L} [Full E.R] [Full B.R]

/-- Sector ray compatibility: specialization containment on the selected
evaluations implies reversed containment on the sector place. -/
def Sync (S : SectorRay E G) {r} (sea : B.P.Eval r → G) (g : E.R.Reversal B.R) : Prop :=
  S.r = r ∧
  ∀ (A : E.R.Bundle) (U V : A.Cut) (i) {a b}, a ≤ b →
    (∀ e : B.P.Eval r, sea e = i →
      e.gap (B.P.sp r (-(b-a)) 0 (g.bundle A) (g.cut V))
        (B.P.sp r (-(b-a)) 0 (g.bundle A) (g.cut U)) = 0) →
    (S.v i).canSpec.sp a b A U ≤ (S.v i).canSpec.sp a b A V

structure Noble (y : Duo E B L) (G : Type) [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] [Fintype G] where
  l : y.t.Label G
  m : PrimeMotion B.P G
  phase : l.Phase m
  steady : y.Steady l
  r : Nat.Primes
  sea : B.P.Eval r → G
  palace : Palace l sea
  ray : SectorRay E G
  good : ray.Good
  sync : Sync ray sea y.r
  split : Set Nat.Primes
  splits {p} : p ∈ split → p ≠ r ∧ p ∈ m.retained ∧ ∀ e, m.h p e = 1
  fare : ℝ → ℝ
  tariff (I : Box L) {w} : 0 ≤ w → l.qdeg I w (I.bar (measurableSet_singleton 1)) ≤
    I.mass / Nat.card G * I.band.upper * (w + fare I.band.len * I.age)

namespace Noble
variable (n : Noble y G)

def sel (I w) (s : Set G) : (y.e.S I w).Cut :=
  Classical.choose (y.r.cut_surjective (n.l.cell I w sᶜ))

omit [Full B.R] in
lemma cut_sel (I w s) : y.r.cut (n.sel I w s) = n.l.cell I w sᶜ :=
  Classical.choose_spec (y.r.cut_surjective (n.l.cell I w sᶜ))

def tab (I w) (s : Set G) : Shutter (y.e.S I w).gen where
  lit := n.sel I w s
  dim := n.sel I w sᶜ
  split := by
    rw [isCompl_iff,disjoint_iff,codisjoint_iff]
    have k := (n.phase.label.cell_compl I w (Set.toFinite s).measurableSet).symm
    constructor
    · apply y.r.cut_injective
      rw [cut_inf,cut_sel,cut_sel,_root_.compl_compl,cut_bot,k.sup_eq_top]
    · apply y.r.cut_injective
      rw [cut_sup,cut_sel,cut_sel,_root_.compl_compl,cut_top,k.inf_eq_bot]

def cloth : Shirt y.toYard G := ⟨n.ray, n.split, fun I w => n.tab I w {1}, n.fare⟩

lemma kernel (I w) (h : 0 ≤ w) {s : Set G} (hs : MeasurableSet s) :
    y.r.cut ((y.e.evG I w).push (n.sel I w s)) = n.l.kernel w (I.bar hs) := by
  rw [n.phase.label.kernel_fit n.phase.tape h (Box.bar_le_profile hs),
    n.phase.label.slot_bar_self n.phase.tape, cut_push,cut_sel]
  rw [show y.t.evG I w = _ from ETape.rev_evG ..]

lemma out (I w) (h : 0 ≤ w) :
    y.r.cut (n.cloth.output I w) = n.l.kernel w (I.bar (measurableSet_singleton 1)) :=
  n.kernel I w h _

omit [Full B.R] in
lemma external (I w s i) : (y.axis 1 I w i).External (n.tab I w s) := by
  intro P x
  obtain ⟨Q,d⟩ : ∃ Q, P ≠ Q :=
    (em (P = .infinity)).elim (fun g => ⟨.origin,by rw [g]; simp⟩) (fun g => ⟨_,g⟩)
  let z : Duo.Hit := ⟨i,P,Q,d,x⟩
  have k (s) : (y.shut I w z).Keeps (n.sel I w s) := by
    change (y.shut I w z).iris.push _ ≤ _
    rw [← y.r.cut_le_cut,cut_push,cut_sel,←Mor.push_le_iff]
    exact n.steady ..
  have : (y.shut I w z).Compat (n.tab I w s) := ⟨k _,k _⟩
  exact this.symm.1

end Noble

omit [Full E.R] [Full B.R] in
lemma Duo.mult (y : Duo E B L) : y.t.mult = 1 :=
  (y.laws.mult _).trans (by simp)

omit [Full E.R] [Full B.R] in
lemma Duo.reverse_rk (y : Duo E B L) (A : E.R.Bundle) (X : A.Cut) :
    rk X = (y.r.bundle A).rank - rk (y.r.cut X) := by
  change _ = _ - B.R.rank _
  rw [rank_cut, rank_bundle]
  exact (sub_sub_cancel _ _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp

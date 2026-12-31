module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Chips
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat

/-!
# Adaptive erasure

Localization principle `Erase.patch` (used in EBad): erase f, i.e. find u with Pu=f
at targets, by local steps. Each active point (target where f≠0) must admit an erasure
scale, in the sense of `Works`. The scale may vary from point to point (within a menu).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

lemma tsupport_zero_sub {X A : Type} [TopologicalSpace X] [Zero A] {S : Set X} :
    tsupport (0 : X → A) ⊆ S := tsupport_zero.trans_subset (empty_subset _)

/-- An exact erasure task. -/
structure Erase (K : Scale) (ι : Type) where
  op : ℋ (Twin ι)
  view : View K (X 4)
  order : ℕ
  cap : ℝ
  allow : ℋ (Set (X 4))
  target : (ℋ (X 4)) → Prop

namespace Erase
open scoped Price Sat.Tactic

variable {K : Scale} {ι : Type} [Fintype ι]
    (t : Erase K ι)

abbrev Pair (ι : Type) := Twin.Field ι ℝ

structure Sane : Prop where
  satView : Sat fun p : ℋ (X 4) => ¬ t.view.has p
  satTarget : Sat fun p : ℋ (X 4) => ¬ t.target p

/-- Solution u erasing f at cost b. Smooth and with prescribed bounds and support;
Pu=f required precisely at targets, and only pointwise, no jets. -/
structure Fixes (b : ℝ) (f u : ℋ (Pair ι)) : Prop where
  band : t.view.Band t.order t.cap b u
  smooth : Ev (COn ⊤ u univ)
  supp : Ev (tsupport u ⊆ t.allow)
  eqn (p : ℋ (X 4)) : t.target p → Ev (t.op.act u p = f p)

def Can (b : ℝ) (f : ℋ (Pair ι)) : Prop :=
  ∃ u : ℋ (Pair ι), t.Fixes b f u

/-- Solvable at p with scale q: we can erase χ•f for any cutoff to a ball about p
of radius twice K^(-q), with unit cost and cap q. -/
def Works (b : ℝ) (f : ℋ (Pair ι)) (p : ℋ (X 4)) (q : ℝ) : Prop :=
  ∀ χ : ℋ (X 4 → ℝ), Ev (COn ⊤ χ univ) →
    (View.all K (X 4)).Band 0 q 0 χ →
    Ev (tsupport χ ⊆ Metric.closedBall p (2 * K.val ^ (-q))) →
    t.Can b (fun x => χ x • f x)

variable {t} {b b' : ℝ} {f : ℋ (Pair ι)}

lemma Can.grow (h : t.Can b f) (le : b ≤ b') : t.Can b' f :=
  let ⟨u, hu⟩ := h
  ⟨u, {hu with band := hu.band.grow le}⟩

private lemma choose (st : t.Sane)
    (f : ℋ (ℕ → Pair ι)) :
    ∃ u : ℋ (ℕ → Pair ι), ∀ i : ℋ ℕ, t.Can b (f i) → t.Fixes b (f i) (u i) := by
  apply Sat.selector (R := fun i u => t.Fixes b (f i) u)
  rcases st with ⟨_, _⟩
  sati

lemma Can.sum (st : t.Sane) (s : ℋ (Finset ℕ)) (g : ℋ (ℕ → Pair ι))
    (size : K.Bd b' (Nat.cast (R := ℝ) s.card))
    (can : ∀ i : ℋ ℕ, Ev (i ∈ s) → t.Can b (g i))
    (eqn : ∀ p : ℋ (X 4), t.target p → Ev ((∑ i ∈ s, g i p) = f p)) :
    t.Can (b + b') f := by
  -- Internal solutions by saturation; sum them using linearity.
  obtain ⟨u, hu⟩ := choose (b := b) st g
  have good (i : ℋ ℕ) (hi : Ev (i ∈ s)) := hu i (can i hi)
  have sm : Ev (∀ i ∈ s, COn ⊤ (u i) univ) :=
    Ev.forall_imp.mpr fun i h => (good i h).smooth
  have to_sum [Cur] : (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, u i :=
    funext fun _ => (Finset.sum_apply ..).symm
  refine ⟨fun x => ∑ i ∈ s, u i x,
    .mk (.hsum size fun i h => (good i h).band) ?_ ?_ ?_⟩
  · evt [sm]
    exact fun x hx => ContDiffAt.sum fun i hi => sm i hi x hx
  · have supp : Ev (∀ i ∈ s, tsupport (u i) ⊆ t.allow) :=
      Ev.forall_imp.mpr fun i h => (good i h).supp
    evt [supp]
    rw [to_sum]
    exact Finset.sum_induction u (fun v => tsupport v ⊆ t.allow)
      (fun _ _ a b => (tsupport_add ..).trans (union_subset a b)) tsupport_zero_sub supp
  · intro p hp
    have eqs : Ev (∀ i ∈ s, t.op.act (u i) p = g i p) :=
      Ev.forall_imp.mpr fun i h => (good i h).eqn p hp
    evt [sm, eqs, eqn p hp] with sm eqs h
    rw [to_sum]
    exact (t.op.act_sum fun i hi => (sm i hi p trivial).lower le_top).trans
      ((Finset.sum_congr rfl eqs).trans h)

private lemma can_zero
    (h : ∀ p : ℋ (X 4), t.target p → Ev (f p = 0)) : t.Can b f := by
  refine ⟨0, .mk .zero (Ev.all (fun x _ => CAt.const 0)) ?_ ?_⟩
  · exact Ev.all (fun h => tsupport_zero_sub h)
  · intro p hp
    evt [h p hp] with h
    rw [Twin.act_zero, h]
    rfl

private lemma Works.mul {p : ℋ (X 4)} {q : ℝ} (h : t.Works b f p q)
    (ψ : ℋ (X 4 → ℝ)) (sm : Ev (COn ⊤ ψ univ))
    (band : (View.all K (X 4)).Band 0 q 0 ψ) :
    t.Works b (fun x => ψ x • f x) p q := by
  intro χ s c e
  simp only [← mul_smul]
  apply h (fun x => χ x * ψ x)
  · evt [s, sm]
    exact fun x hx => (s x hx).mul (sm x hx)
  · exact (band.mul_left c).grow (add_zero _).le
  · evt [e]
    exact tsupport_mul_subset_left.trans e

/-- Localization principle for erasure with a finite menu of admissible patch scales.
Partition by smooth chips at the first (widest) scale. Any chip with an active
target admitting that scale is immediately solvable. On the rest repeat with
a shorter menu. Internal choice for the pieces lets us avoid any internality
assumption on the correspondence between points and admissible scales.
The losses telescope because within each chip we only partition that chip. -/
lemma patch (st : t.Sane)
    {l Q : ℝ} (menu : Finset ℝ) (hs : ∀ q ∈ menu, q ∈ Icc l Q)
    (o : ℋ (X 4)) {R : ℋ ℝ} (hB : K.Bd (-l) R)
    (small : ∀ p : ℋ (X 4), t.target p → Ev (f p ≠ 0) → Ev (dist p o ≤ R))
    (ok : ∀ p : ℋ (X 4), t.target p → Ev (f p ≠ 0) → ∃ q ∈ menu, t.Works b f p q) :
    t.Can (b + 4 * (Q - l)) f := by
  induction menu using Finset.induction_on_min generalizing l f o R with
  | empty =>
    apply can_zero
    intro p hp
    by_contra h
    obtain ⟨q, hq, -⟩ := ok p hp (Ev.not_iff.mpr h)
    exact Finset.notMem_empty q hq
  | insert q s hq ih =>
    obtain ⟨lo, hi⟩ := hs q (Finset.mem_insert_self ..)
    have pos : Ev (0 < K.val ^ (-q)) := Ev.all (Real.rpow_pos_of_pos K.pos _)
    obtain ⟨c, vc, size, band⟩ := Chips.on_ball (x := o) pos (K.pow_mag _).lo hB
      (s := Metric.closedBall o R) (Ev.all fun h => h)
    rw [show b + 4 * (Q - l) = b + 4 * (Q - q) + 4 * (q - l) by ring]
    apply Can.sum st c.keys (fun i x => c.cut i x • f x)
      (size.mono (by price only [lo]))
    · intro i him
      have supp : Ev (tsupport (c.cut i) ⊆ Metric.closedBall (c.ctr i) (K.val ^ (-q))) := by
        evt [vc, him]
        exact vc.supp i him
      have sm : Ev (COn ⊤ (c.cut i) univ) := by
        evt [vc, him]
        exact fun _ _ => (vc.smooth i him).contDiffAt
      have near (p : ℋ (X 4)) (nz : Ev (c.cut i p • f p ≠ 0)) :
          Ev (dist p (c.ctr i) ≤ K.val ^ (-q)) := by
        evt [nz, supp]
        exact supp (subset_tsupport _ (show c.cut i p ≠ 0 from
          fun h => nz (by rw [h, zero_smul])))
      -- If this chip cannot be solved, no active point in it can use radius q.
      -- So the induction applies: contradiction.
      by_contra no
      apply no
      apply ih
        (fun x hx => ⟨(hq x hx).le, (hs x (Finset.mem_insert_of_mem hx)).2⟩)
        (c.ctr i) (K.pow_mag _).bd
        (fun p _ nz => near p nz)
      intro p hp nz
      have nonzero : Ev (f p ≠ 0) := by
        evt [nz]
        exact fun h => nz (by rw [h, smul_zero])
      obtain ⟨w, hw, works⟩ := ok p hp nonzero
      rcases Finset.mem_insert.mp hw with eq | mem
      · -- If this radius worked there, that directly solves our piece
        subst w
        refine False.elim (no ((works (c.cut i) sm (band i) ?_).grow (by price only [hi])))
        evt [supp, near p nz] with supp d
        intro x hx
        rw [Metric.mem_closedBall, two_mul]
        exact (dist_triangle_right x p (c.ctr i)).trans (add_le_add (supp hx) d)
      · exact ⟨w, mem, works.mul _ sm ((band i).widen (hq w mem).le)⟩
    · intro p hp
      by_cases h : Ev (f p = 0)
      · evt [h]
        rw [← Finset.sum_smul, h, smul_zero]
      · evt [vc, small p hp (Ev.not_iff.mpr h)] with vc mem
        rw [← Finset.sum_smul, vc.sum p mem, one_smul]

end Erase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

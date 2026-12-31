module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SobolevSlab
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.Level
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Strata
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Low
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Weight
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCap
import Mathlib.Tactic.FinCases
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.WeightFacts

/-!
# Sobolev consequences for low-order budgets
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section
open scoped SmoothBranching.Ultra.Grow

/-!
## Sobolev estimates on the compact region

Here Cartesian and conormal derivative estimates are interchangeable.
-/

section
namespace Sobolev

open SmoothBranching.Ultra Filter
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : Jet d.zone E} {k : ℕ} {θ : Bool} {t : d.Time} {ε : Hy ℝ}

public theorem compact_slice {z : ∀ [UIdx], d.zone.Loc}
    (hz : Ev (z.val 0 = t.val)) (hx : 1 ≲ x z.val)
    (hp : ∀ᶠ p in t.slice.probes, 1 ≲ x p.x.val →
      Jet.PCap p.x (k+3) θ f (ε * p.A)) :
    Jet.PCap z k θ f ε := by
  have hp' : Ev (0 < x z.val) := .of_forall (d.good.x_pos z.property)
  refine ((point_slice (f := f) (r := ε) hz ?_).pcap hx).trans (by ugrow [hx, hp'])
  filter_upwards [hp] with p h q
  exact (h (hx.trans (local_facts q).2.2.1.1)).zcap

private lemma local_weight {z q : ∀ [UIdx], d.zone.Loc} (l : Level)
    (h : Ev (Local z.val q.val)) :
    (l.weight (z.val 0) ≲ l.weight (q.val 0)) ∧ Ev (0 < l.weight (z.val 0)) := by
  refine ⟨?_, .of_forall (l.weight_pos z.property.1.1)⟩
  fin_cases l <;> simp only [Level.weight, Level.expo] <;> ugrow [local_facts h]

private lemma compact_local {z q : ∀ [UIdx], d.zone.Loc} {A : Hy ℝ} {l : Level}
    (hp : 1 ≲ x q.val → Jet.PCap q k θ f (ε * A / l.weight (q.val 0)))
    (h : Ev (Local z.val q.val)) (hx : 1 ≲ x z.val) :
    Jet.ZCap q k θ f (ε / l.weight (z.val 0) * √(x z.val) * A) :=
  (hp (hx.trans (local_facts h).2.2.1.1)).zcap.trans
    (by ugrow [local_weight l h, (local_facts h).1, hx])

public theorem compact_slab {l : Level}
    (hs : ∀ s ≤ t, ∀ᶠ p in s.slice.probes, 1 ≲ x p.x.val →
      Jet.PCap p.x (k+3) θ f (ε * p.A / l.weight (p.x.val 0)))
    (hb : ∀ᶠ p in t.bulk.probes, 1 ≲ x p.x.val →
      Jet.PCap p.x (k+4) θ f (ε * p.A / l.weight (p.x.val 0))) :
    Often fun n A =>
      ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab t.val n) → 1 ≲ x z.val →
        Jet.PCap z k θ f (ε * A / l.weight (z.val 0)) := by
  refine (point_slab (f := f) (fun z => 1 ≲ x z.val)
    (fun z => ε / l.weight (z.val 0))
    (fun s ht => (hs s ht).mono fun _ hp _ h hx _ => compact_local hp h hx)
    (hb.mono fun _ hp _ => compact_local hp)).mono fun _ _ h z ht hx =>
      ((h z ht hx).pcap hx).trans (by ugrow [])

end Sobolev
end

/-!
## Consequence of the last compact stratum
-/

section
namespace Err
open SmoothBranching.Ultra Filter
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

public theorem Strata.low {d : Drum} {e : Err d} {M N : ℕ} {ε : Hy ℝ} {b : Bool} {t : d.Time}
    (h : e.Compact N ε b t 3) (hN : 25 ≤ N) (hM : M ≤ N+1) :
    e.Low M ε b t := by
  have hb : M - 25 + 4 ≤ (3 : Level).order N - 1 := by
    have := (3 : Level).order_ge N
    omega
  have hs : M - 25 + 3 ≤ (3 : Level).order N - 1 := by omega
  have a := Sobolev.compact_slab (f := e.a)
    (fun s ht => (h.slice s ht).mono fun _ hp hx => (hp hx).all.a.mono hs)
    (h.bulk.mono fun _ hp hx => (hp hx).all.a.mono hb)
  have w := Sobolev.compact_slab (f := e.w)
    (fun s ht => (h.slice s ht).mono fun _ hp hx => (hp hx).all.w.mono hs)
    (h.bulk.mono fun _ hp hx => (hp hx).all.w.mono hb)
  exact (a.and w).mono fun _ _ h z ht hx => ⟨h.1 z ht hx, h.2 z ht hx⟩

end Err
end

/-!
## Preliminary far bound for curvature in the extraction argument

This uses the last level. Only the coarse lower bound on the weight
(keeping the term with maximal time weight) is needed here.
-/

open SmoothBranching.Ultra Far Sobolev
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}

private abbrev price (z : ∀ [UIdx], d.zone.Loc) : Hy ℝ :=
  x z ^ (-23/8 : ℝ) / (3 : Level).weight (z.val 0)

private lemma comparison (z q : ∀ [UIdx], d.zone.Loc) (l : Ev (Local z.val q.val)) :
    (1 / √(farWeight 3 q) ≲ price z * √(x z)) ∧
    (1 / √(bulkWeight (farWeight 3) true q) ≲ price z * √(x z)) := by
  have lw := (local_weight 3 l).1
  simp only [bulkWeight, ↓reduceIte, price]
  ugrow [weight_far_pos 3 q, weight_far_lower 3 q, lw, weight_level 3 z, local_facts l, weight_x q]

public theorem Err.thin {e : Err d} {k : ℕ} {ε : Hy ℝ} {t : d.Time}
    (h : FarCost e.w (farWeight 3) true k ε false t) (hk : 4 ≤ k) :
    e.Thin ε t := by
  refine (h.trace_slab (k := 0) hk price
    (fun z q l _ => (comparison z q l).1) (fun z q l => (comparison z q l).2)).mono ?_
  intro n A hp z htime hx
  exact (hp z htime hx).val.bound.trans (by unfold price; ugrow [])

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

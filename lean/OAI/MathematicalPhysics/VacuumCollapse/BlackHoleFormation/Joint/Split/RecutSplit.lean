module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev

/-!
# Temporal splitting and compact recutting

For completing the slice (§21) and proving stability on the prescribed data slice, following
the enclosure proof where an acausal spacelike strip is extended to a smooth Cauchy surface (Bernal–Sánchez
type result); also need a smooth Cauchy temporal splitting through any chosen slice and MG
preserved by a compact graph change. The `complete` lemma handles a C¹ graph prescribed
on a closed set with compact support there, so can also impose agreement with old marking at
the tail without an extra annulus patching step.

## Overview of proof

The main lemma (`Temp.clock` in Split.Temporal) constructs a temporal function on
a smooth globally hyperbolic spacetime. Aim: function C^m (1 ≤ m ≤ ∞) vanishing
on a given `Piece` S, and *steep*: plus or minus a fixed smooth proper exhaustion φ
it stays temporal. This steepness gives Cauchy levels and complete threading: on a
causal segment, the absolute change of φ cannot exceed the elapsed coordinate time.

This is a direct construction with smooth functions on compact sets, not via smoothing a
continuous time function. Fix a compact D and a protected relatively closed set Z. Call a
point bright if it has a smooth boost: vanishes on Z, derivative nonnegative on future
causal directions all over D and temporal at the point. Brightness is open; by adding,
one boost can serve a compact set of bright points; positive multiples make it arbitrarily
steep on them without doing any harm elsewhere in D.

* Key (`bright_out`): if Z is causally convex then all points in D outside Z are
  bright. Otherwise take a non-bright one. Reversing time if needed, its past cone misses
  Z. Take x minimal in the causal past among non-bright points of D; this uses compactness
  and closed causality. We derive a contradiction by constructing a boost for x.

  Take a sufficiently small normal neighborhood disjoint from Z, a cutoff supported
  there and equal to one near x, then q sufficiently close just to the timelike future
  of x. Take the local negative cone bump from q (flattening the signed squared
  separation at a strictly negative threshold), temporal at x. Apply cutoff. Possible
  cutoff errors in D are confined to a compact subset of the causal past of q outside a
  fixed neighborhood of x; by minimality and closed causality, all points of D there
  are already bright. Add a boost steep enough there.

* Build the function (starting at zero) along a compact exhaustion. Enlarge each compact:
  add its future/past shadows on S (compact by hypothesis), take causal diamond (compact
  by GH). The union of such an enlarged compact and S is causally convex.

  To extend steepness from one such compact to the next D, protect Z = previous compact ∪ S.
  Repair in two passes:

  1. Make steep on D ∩ Z. Bad points there form a compact subset in S outside the previous
     compact. We only need boosts of class C^m, weak temporal on D ∩ Z and vanishing on Z.
     Here we use the local temporal germs vanishing on S; cutoff creates no error at such
     zeros.

  2. Now make steep on D. Remaining bad points, again compact, are outside Z; apply the key.

  The sequence stabilizes locally, giving our function.

Split.Assembly:

* Apply with S the mark; steep smooth temporal and normalized gradient flow give
  `Split`. The flow covers because the zero level is exactly S: a line through a zero
  meets S there.
* For a general piece, read the zero level as a graph in this pre-existing splitting.
  Indeed each thread meets it uniquely; apply implicit function theorem.
* `complete`: to prescribe a closed graph as above and zero at the tail, apply to the union
  piece (shrinking the tail if needed: use the compactness of both shadows of the compact
  change on the mark).
* For an arbitrary smooth compact modification through spacelike immersions (only endpoint
  required), projection along the threading is a homeomorphism by transversality and
  compact change. The resulting graph lies between Cauchy levels and has a local temporal germ
  through each point. This suffices for Cauchy: causal curves can cross only upwards.
* Transfer maximality by existing theory: embed the old MG into a maximal development
  for the new marking. Existing `CBG40.transfer` extends the inverse embedding;
  hence transfer terminality.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false
noncomputable section
open SmoothBranching

open Filter Set
open scoped Topology ContDiff Matrix

variable {M : Mfd 4} {g : Lor M} {U : Set M}

/-- Global product chart ℝ × ℝ³ splitting the development. -/
structure Split (g : Lor M) (U : Set M) (σ : V 3 → M) where
  e : OpenPartialHomeomorph (V 4) M
  source : e.source = univ
  target : e.target = U
  chart : IsChart M ∞ e.symm
  mark (x) : e (tx 0 x) = σ x
  temporal : g.TemporalOn (fun p => e.symm p 0) U
  cauchy (t) : g.Cauchy U (range (e ∘ tx t))
  timelike (q) : (g.pullback (flat 4) e).time q (Pi.single 0 1)

namespace Split

variable {σ : V 3 → M} (p : Split g U σ)

def graph (f : V 3 → ℝ) (x : V 3) : M := p.e (tx (f x) x)

/-- Spacelike immersion at x. -/
abbrev Spacelike (f : V 3 → ℝ) (x : V 3) : Prop :=
  (g.first (flat 3) (p.graph f) x).PosDef

abbrev lor : Lor (flat 4) := g.pullback (flat 4) p.e

lemma src (q : V 4) : q ∈ p.e.source := p.source.symm ▸ mem_univ q

lemma mem (q : V 4) : p.e q ∈ U := p.target.subset (p.e.map_source (p.src q))

lemma left (q : V 4) : p.e.symm (p.e q) = q := p.e.left_inv (p.src q)

lemma right {x} (hx : x ∈ U) : p.e (p.e.symm x) = x :=
  p.e.right_inv (p.target.symm ▸ hx)

lemma cd : Cd (flat 4) M ∞ p.e := by
  have h : CdOn (flat 4) M ∞ p.e p.e.source := p.chart.symm_cdOn
  rw [p.source] at h
  exact fun q => h q trivial

lemma cd_symm : CdOn M (flat 4) ∞ p.e.symm U := by
  have h : CdOn M (flat 4) ∞ p.e.symm p.e.target := p.chart.cdOn
  rwa [p.target] at h

/-- A piece of a spacelike surface; "proper" from/to compact sets. -/
structure Piece (g : Lor M) (U S : Set M) (m : ℕ∞ω := ∞) : Prop where
  subset : S ⊆ U
  isOpen : IsOpen (U \ S)
  acausal : g.Acausal U S
  future {K : Set M} : IsCompact K → K ⊆ U → IsCompact (g.future U K ∩ S)
  past {K : Set M} : IsCompact K → K ⊆ U → IsCompact (g.past U K ∩ S)
  germ (x) : x ∈ S → ∃ t : M → ℝ, g.TemporalAt t x ∧
    ∀ᶠ y in 𝓝 x, CdAt M line m t y ∧ (y ∈ S → t y = 0)

class API : Prop where
  /-- Bernal–Sánchez: global Cauchy temporal splitting through the marked slice. -/
  split {M : Mfd 4} {g : Lor M} {U : Set M} {σ : V 3 → M} :
    g.Dev U σ → Nonempty (Split g U σ)
  /-- Compactly changing to another spacelike immersion preserves MG.
  (In particular it is an embedding and still Cauchy.) -/
  recut {M : Mfd 4} {g : Lor M} {U : Set M} {σ τ : V 3 → M} :
    g.MG U σ →
    (∀ x, τ x ∈ U) →
    Cd (flat 3) M ∞ τ →
    (∀ x, (g.first (flat 3) τ x).PosDef) →
    τ =ᶠ[cocompact _] σ →
    g.MG U τ
  /-- Completing the slice from prescribed closed acausal spacelike graph.
  If f is C¹ just on a neighborhood of K, first extend with a cutoff. -/
  complete {M : Mfd 4} {g : Lor M} {U : Set M} {σ : V 3 → M}
      (p : Split g U σ) (h : g.Dev U σ)
      {K : Set (V 3)} {f : V 3 → ℝ}
      (hK : IsClosed K)
      (hf : ContDiff ℝ 1 f)
      (ht : ∀ᶠ x in cocompact (V 3), x ∈ K → f x = 0)
      (hs : ∀ x ∈ K, p.Spacelike f x)
      (ha : g.Acausal U (p.graph f '' K)) :
      ∃ F : V 3 → ℝ, ContDiff ℝ 1 F ∧ EqOn F f K ∧
        (∀ᶠ x in cocompact (V 3), F x = 0) ∧ ∀ x, p.Spacelike F x
  /-- Recut through a possibly noncompact acausal spacelike piece. -/
  recut_large {M : Mfd 4} {g : Lor M} {U S : Set M} {σ : V 3 → M} :
    g.MG U σ → Piece g U S → ∃ τ, g.MG U τ ∧ S ⊆ range τ

export API (split recut complete recut_large)

end Split

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

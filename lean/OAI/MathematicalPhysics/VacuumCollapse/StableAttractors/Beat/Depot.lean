module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Shell
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

/-!
# Controlled amplitudes

`Depot`: a differential subalgebra. The demodulation and interference
arguments have to do with several such "control" properties (e.g.
horizontal wavefront, or slow strength), often in parallel, through
the same formulas.

This file includes:

* Jet control (also under `RPass`).
* `RLink.Regular`: control of the shell data. We prove it's automatic
  from control of the metric jet and regularity of the base.
* `RPass.Covers`: all controlled amplitudes are in the domain of
  this map. Useful for reduction to principal part.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Diff
open scoped DualNumber Quick

variable {R : Type} [CommRing R] [Algebra ℚ R]

variable {ι : Type}

/-- Presentation of a controlled class, closed under differential
ℚ-algebra operations, as the *diagonal* `b.has x := b.rel x x`
of an `RLink`. This loses nothing (a unary predicate can just ignore
the second argument). Thus we inherit all naturality of tensor and
geometric operations as closure properties.

In applications we'll write e.g. `b.mv h k` where `h : b.hasM g`
and `k : b.hasV v`. The output `b.vec (mv g v) (mv g v)` happily
means `b.hasV (mv g v)`. For inference, try to have the inputs or
expected output stated via `b` and thus specifying *both* arguments
of the relation, not reduced to a concrete control predicate that
forgets one. -/
abbrev Depot (D : Diff ι R) := RLink D D

namespace RLink
open scoped TensRing

section
variable {D : Diff ι R} (b : Depot D) {κ : Type} {x y : R}

abbrev has (x : R) := b.rel x x
abbrev hasV (v : κ → R) := b.vec v v
abbrev hasM (g : κ → κ → R) := b.mat g g

/-- The inverse is available (does not assert that `x` itself is available). -/
def HasInv (x : R) := ∃ y, x*y = 1 ∧ b.has y

theorem cancel (u : b.HasInv x) (h : b.has (x*y)) : b.has y := by
  obtain ⟨i, e, hi⟩ := u
  have := b.mul hi h
  rwa [← mul_assoc, mul_comm i x, e, one_mul] at this

theorem inv_two : b.HasInv 2 := ⟨algebraMap ℚ R (1/2), by tens_ring, b.rat _⟩

end

/-! ## Jets -/

open TrivSqZeroExt

variable {D : Diff ι R} (b : Depot D)

theorem inv_dual {x : R[ε]} (hx : b.dual.has x) (h : b.HasInv x.fst) :
    b.dual.HasInv x := by
  obtain ⟨a, e, y⟩ := h
  refine ⟨⟨a, -(a*a*x.snd)⟩, ext e ?_, y, b.neg (b.mul (b.mul y y) hx.2)⟩
  erw [DualNumber.snd_mul]
  simp only [fst_mk, snd_mk, snd_one]
  tens_ring [e]

theorem has_jets {x} :
    b.jets.has x ↔ b.has (jb x) ∧ (∀ c, b.has (js c x)) ∧ b.has (jc x) :=
  b.jets_iff

theorem dual_metric_u {m : GPair R[ε]} (hg : b.dual.hasM m.g) (hu : b.hasM (m.map db).u) :
    b.dual.hasM m.u := by
  intro i j
  refine ⟨hu i j, ?_⟩
  change b.has (mmap snd m.u i j)
  rw [m.snd_u]
  exact b.dInv hu (fun a c => (hg a c).2) i j

theorem jets_metric_u {m : GPair (Jet R)} (hg : b.jets.hasM m.g) (hu : b.hasM (m.map jb).u) :
    b.jets.hasM m.u :=
  b.dual.dual_metric_u hg (b.dual_metric_u (fun i j => (hg i j).1) hu)

/-! ## Shell control -/

/-- Regular shell data. -/
structure Regular (s : Shell R) : Prop extends b.shell s s where
  inv : b.HasInv (s.ell 0)

theorem regular_dual {s : Shell R[ε]} (n : Diff.bil s.u s.q s.q = 0)
    (p : ∀ a, (s.p a).snd = 0)
    (hg : b.dual.hasM s.g) (r : b.Regular (s.map db)) :
    b.dual.Regular s := by
  have hu := b.dual_metric_u hg r.metric.2
  have hp : b.dual.hasV s.p := fun a => ⟨r.coord a, by rw [p]; exact b.zero⟩
  have h : b.dual.has s.H := by
    refine ⟨r.H, b.cancel r.inv (b.cancel b.inv_two ?_)⟩
    rw [Shell.dual_H n p]
    exact b.neg (b.bil (fun i j => (hg i j).2) r.ell r.ell)

  have t : b.dual.shell s s := ⟨⟨hg, hu⟩, hp, h⟩
  refine ⟨t, b.inv_dual (t.ell 0) ?_⟩
  have v := r.inv
  rw [Shell.map_ell] at v
  exact v

/-- Regularity of shell data through the jet follows by applying
root variation successively on the dual number layers. -/
theorem regular_jets {s : Shell (Jet R)} (n : Diff.bil s.u s.q s.q = 0)
    (p : s.Pinned)
    (hg : b.jets.hasM s.g) (r : b.Regular (s.map jb)) :
    b.jets.Regular s := by
  apply b.dual.regular_dual n (fun a => by rw [p]; rfl) hg
  exact b.regular_dual (Shell.null_map n db)
    (fun a => by erw [Shell.map_p]; unfold vmap; rw [p]; rfl)
    (fun i j => (hg i j).1) r

end RLink

/-! ## Reduction maps -/

variable {S : Type} [CommRing S] [Algebra ℚ S]

namespace RPass

variable {D : Diff ι R} {P : Diff ι S} (p : RPass D P)

/-- Every controlled scalar has an image. -/
abbrev Covers (b : Depot D) : Prop := ∀ ⦃x⦄, b.has x → ∃ y, p.rel x y

variable {p} {b : Depot D}

theorem Covers.dual (h : p.Covers b) : p.dual.Covers b.dual := by
  intro x hx
  obtain ⟨a, ha⟩ := h hx.1
  obtain ⟨c, hc⟩ := h hx.2
  exact ⟨⟨a, c⟩, ha, hc⟩

theorem Covers.jets (h : p.Covers b) : p.jets.Covers b.jets :=
  h.dual.dual

theorem Covers.metric (h : p.Covers b) {m : GPair R}
    (hg : b.hasM m.g) (hu : b.hasM m.u) :
    ∃ n, p.metric m n := by
  choose g ag using fun i j => h (hg i j)
  choose u au using fun i j => h (hu i j)
  exact ⟨⟨g, u, p.pair ag au m.pair⟩, ag, au⟩

theorem Covers.unit (h : p.Covers b) {x y}
    (r : p.rel x y) (u : b.HasInv x) : IsUnit y := by
  obtain ⟨v, e, hv⟩ := u
  obtain ⟨z, hz⟩ := h hv
  exact IsUnit.of_mul_eq_one z (p.eq e (p.mul r hz) p.one)

theorem Covers.shell {r : Shell R} (h : p.Covers b) (hr : b.Regular r) :
    ∃ r', p.shell r r' := by
  obtain ⟨n, m⟩ := h.metric hr.metric.1 hr.metric.2
  choose v hv using fun i => h (hr.coord i)
  obtain ⟨w, hw⟩ := h hr.H
  exact ⟨⟨n, v, w⟩, m, hv, hw⟩

end RPass

section
variable {D : Diff ι R}

abbrev RLink.Larger (a b : Depot D) := ∀ ⦃x⦄, b.has x → a.has x

variable {a b : Depot D}

lemma RLink.Larger.dual (h : a.Larger b) : a.dual.Larger b.dual :=
  fun _ g => ⟨h g.1, h g.2⟩

lemma RLink.Larger.jets (h : a.Larger b) : a.jets.Larger b.jets :=
  h.dual.dual

lemma RLink.Larger.regular (h : a.Larger b) {s} (g : b.Regular s) : a.Regular s where
  metric := ⟨fun i j => h (g.metric.1 i j), fun i j => h (g.metric.2 i j)⟩
  coord i := h (g.coord i)
  H := h g.H
  inv := by obtain ⟨_, e, v⟩ := g.inv; exact ⟨_, e, h v⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

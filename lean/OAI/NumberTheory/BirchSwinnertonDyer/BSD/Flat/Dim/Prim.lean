module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Width
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim.Lookup

/-!
# Primitive operations

An operation u available on input x (type α) as `Honors c x u`:
it honors the view, with cost ≤ c. We can enforce with these many tests that

* whenever the fake sees x as a (even outside actual promise), it sees
  the output u(x) as u(a);
* whenever two fakes agree on all x signals, they agree on all u(x) signals;
* in the latter case, all tested variables agree too.

Thus `.reads` converts to a `Reads` lemma on Ω.
Statements in the `Honors` format facilitate other uses e.g. in nondeterministic verifiers.

Importantly most width bounds are promises on **actual** values; needn't
repeat for fake readings. Uniform width bounds (`Fits`) on combined ranges
(e.g. `Sum.elim x y`) are useful.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

variable {Ω I J : Type} {α : Type} [View α] {b d : ℕ}

namespace Honors

theorem unary (u : Bool → Bool) (x : Ω → Bool) : Honors 1 x u := by
  exact Prim.unary u x

theorem binary (u : Bool × Bool → Bool) (x : Ω → Bool × Bool) :
    Honors 1 x u := by
  exact Prim.binary u x

theorem ite {x y : Ω → α} (s : Ω → Bool) (w : Fits b (Sum.elim x y)) :
    Honors (3*b) (fun ω ↦ (s ω,x ω,y ω)) (fun a ↦ if a.1 then a.2.1 else a.2.2) := by
  exact Prim.mux _ w

theorem eq [DecidableEq α] {x y : Ω → α} (w : Fits b (Sum.elim x y)) :
    Honors (2*b) (fun ω ↦ (x ω,y ω)) (fun a ↦ decide (a.1 = a.2)) := by
  exact Prim.equals _ w

section
variable {x y : Ω → ℕ} (hx : ∀ ω, x ω < 2^b) (hy : ∀ ω, y ω < 2^b)
include hx hy

theorem nat_add :
    Honors (64*(b+1)) (fun ω ↦ (x ω,y ω))
      (fun a ↦ a.1 + a.2) := by
  exact (Prim.addN _ hx hy).mono (by omega)

theorem nat_lt :
    Honors (64*(b+1)) (fun ω ↦ (x ω,y ω))
      (fun a ↦ decide (a.1 < a.2)) := by
  exact (Prim.ltN _ hx hy).mono (by omega)

theorem nat_le :
    Honors (64*(b+1)) (fun ω ↦ (x ω,y ω))
      (fun a ↦ decide (a.1 ≤ a.2)) := by
  exact (Prim.leN _ hx hy).mono (by omega)

theorem nat_sub :
    Honors (64*(b+1)) (fun ω ↦ (x ω,y ω))
      (fun a ↦ a.1 - a.2) := by
  exact (Prim.subN _ hx hy).mono (by omega)

theorem nat_max :
    Honors (64*(b+1)) (fun ω ↦ (x ω,y ω))
      (fun a ↦ max a.1 a.2) := by
  exact (Prim.maxN _ hx hy).mono (by omega)

theorem nat_mul :
    Honors (65536*(b+1)^6) (fun ω ↦ (x ω,y ω))
      (fun a ↦ a.1 * a.2) := by
  exact Prim.mulN_full _ hx hy

theorem nat_div :
    Honors (65536*(b+1)^6) (fun ω ↦ (x ω,y ω))
      (fun a ↦ a.1 / a.2) := by
  exact (Prim.divmod _ hx hy).fst

theorem nat_mod :
    Honors (65536*(b+1)^6) (fun ω ↦ (x ω,y ω))
      (fun a ↦ a.1 % a.2) := by
  exact (Prim.divmod _ hx hy).snd

theorem nat_testBit :
    Honors (65536*(b+1)^6) (fun ω ↦ (x ω,y ω))
      (fun a ↦ a.1.testBit a.2) := by
  exact Prim.testbit _ hx hy

end

section
variable [Fintype I]

theorem nat_sum {x : Ω → I → ℕ} (hx : ∀ ω, ∑ i, x ω i < 2^b) :
    Honors (64*(b+1)*Fintype.card I) x (fun a ↦ ∑ i, a i) := by
  exact Prim.total hx

theorem nat_prefix [LinearOrder I] {x : Ω → I → ℕ} (hx : ∀ ω, ∑ i, x ω i < 2^b) :
    Honors (64*(b+1)*Fintype.card I) x (fun a j ↦ ∑ i with i < j, a i) := by
  exact Prim.prefix_sum hx

end

section
variable [Fintype I] [Fintype J]

/-- Gather, or many-to-one lookup. “Read t at indices q.” -/
theorem lookup [View J] (wi : Thin b J) {t : Ω → J → α}
    (w : Fits b (Function.uncurry t)) (q : Ω → I → J)
    (hi : Fintype.card I ≤ 2^d) (hj : Fintype.card J ≤ 2^d) :
    Honors (65536*(d+2)^2*(b+1)*(Fintype.card I + Fintype.card J))
      (fun ω ↦ (t ω, q ω)) (fun a i ↦ a.1 (a.2 i)) := by
  exact Prim.lookup wi w q hi hj

/-- Prefix sums segmented by key. -/
theorem segmented [LinearOrder I] [DecidableEq α] {xs : Ω → I → α} {ys : Ω → I → ℕ}
    (wx : Fits b (Function.uncurry xs)) (hy : ∀ ω, ∑ i, ys ω i < 2^b)
    (hi : Fintype.card I ≤ 2^d) :
    Honors (65536*(d+2)^2*(b+d+1)*Fintype.card I)
      (fun ω ↦ (xs ω, ys ω)) (fun a j ↦ ∑ i with i < j ∧ a.1 i = a.1 j, a.2 i) := by
  exact Prim.segmented wx hy hi

end

end Honors

/-- Convenience for a query encoded as natural via some injection.
To use `Honors.lookup` directly, one can put a view on J (e.g. custom). -/
theorem Reads.lookup_nat [Fintype I] [Fintype J]
    (e : J → ℕ) (he : Function.Injective e) (wi : ∀ j, e j < 2^b)
    {t : Ω → J → α} (w : Fits b (Function.uncurry t)) (q : Ω → I → J)
    (hi : Fintype.card I ≤ 2^d) (hj : Fintype.card J ≤ 2^d) :
    Reads (65536*(d+2)^2*(b+1)*(Fintype.card I + Fintype.card J))
      (fun ω ↦ (t ω, fun i ↦ e (q ω i))) (fun ω i ↦ t ω (q ω i)) := by
  exact Prim.lookup_nat e he wi w q hi hj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

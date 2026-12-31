module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Ballast

/-!
# Moving the slab estimate from one prime to another

Recover a generic statement by arbitrary durations; specialize
with error paid by the costs of the two intersectands (in a
suitable lattice).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith Audit
open scoped Ac

variable {B : Base} [Venue B]
variable (X : B.R.Bundle)

/-- Length outside the third object. -/
def spill (p : Nat.Primes) (T) (x y z : X.Cut) :=
  let s := sounding B p T
  gap (s.sp X x ⊓ s.sp X y) (s.sp X z)

variable {X} {x y z : X.Cut} {p q : Nat.Primes} {e a b : ℝ}

lemma spill_wall {Y : B.R.Bundle} {g} (h : (B.prime p).Mirror X Y g) (T x y z) :
    spill X p T x y z = spill Y p T (g.hom.push x) (g.hom.push y) (g.hom.push z) :=
  (wall (sounding B p T) h x y z).2

lemma spill_generic (u : X.Rational x) (v : X.Rational y) (w : X.Rational z)
    (f : ∀ T, 0 ≤ T → spill X p T x y z ≤ e*T) :
    gap (x ⊓ y) z ≤ e := by
  let c := x ⊓ y
  let k := charge X c + charge X z - charge X (c ⊓ z) - charge X (c ⊔ z)
  by_contra! n
  obtain ⟨T,t⟩ := exists_gt (max 0 (k / (gap c z - e)))
  obtain ⟨t,h⟩ := max_lt_iff.mp t
  have d := (div_lt_iff₀ (sub_pos.mpr n)).mp h
  let s := sounding B p T
  have i := s.intercept (u.inf v) w
  have j : gap (s.sp X (x ⊓ y)) (s.sp X z) ≤ e*T :=
    (gap_mono_left (le_inf (s.mono X inf_le_left) (s.mono X inf_le_right)) _).trans (f T t.le)
  rw [gap] at d j
  have dur : s.time = T := sounding_time _ t.le
  rw [Span.size,dur] at i j
  linarith only [d,i,j]

lemma spill_transfer (r : Debit X)
    (u : Bill X x a) (v : Bill X y b) (w : X.Rational z)
    (f : ∀ T, 0 ≤ T → spill X p T x y z ≤ e*T)
    {T} (t : 0 ≤ T) :
    spill X q T x y z ≤ e*T + a + b := by
  have j := mul_le_mul_of_nonneg_left (spill_generic u.rat v.rat w f) t
  let s := sounding B q T
  have i := s.intercept u.rat v.rat
  have k := rk_mono
    (le_inf (le_inf (s.mono X (show x ⊓ y ⊓ z ≤ x from inf_le_left.trans inf_le_left))
      (s.mono X (inf_le_left.trans inf_le_right))) (s.mono X inf_le_right))
  have dur : s.time = T := sounding_time _ t
  rw [Span.size,dur] at i k
  rw [gap] at j
  change gap (s.sp _ x ⊓ s.sp _ y) (s.sp _ z) ≤ _
  rw [gap]
  linarith only [i,j,k,u.bound,v.bound,r.nn (x ⊓ y),r.nn (x ⊔ y)]

lemma widen_spill {Y : B.R.Bundle} {g} (h : (B.prime p).Mirror X Y g)
    (i : (B.prime q).Mirror X Y g)
    (r : Debit X) (u : Bill X x a) (v : Bill X y b)
    {z'} (w : Y.Rational z')
    {x' y'} (dx : g.hom.push x = x') (dy : g.hom.push y = y')
    (f : ∀ T, 0 ≤ T → spill Y p T x' y' z' ≤ e*T)
    {T} (t : 0 ≤ T) :
    spill Y q T x' y' z' ≤ e*T + a + b := by
  subst x' y'
  have dz : g.hom.push (g.inv.push z') = z' := by
    rw [←Mor.seq_push,g.inv_hom,Mor.aid_push]
  obtain ⟨_,_,k⟩ := h.inv
  rw [←dz,←spill_wall i]
  refine spill_transfer (p:=p) r u v (k.rational_push w) ?_ t
  intro T n
  rw [spill_wall h,dz]
  exact f T n

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Prefix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI

/-!
# Prefix formulas

Paper 2 `fc:O7:displacement`. `len_slide_sup` gives the length of
the sum (slide prefix)+(reduced subobject). Thus:

* Lower at s ≥ 0 iff reduced image always contained in prefix (omit
  suffix s), modulo evaluated length zero.
* Done at s iff reduced image contains that prefix on any longer window.

Also, `len_push_ker` computes how much reduced kernel is outside
a prefix; in particular upper depth confines that kernel to the prefix
of said duration.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Place
open scoped Ac

class PrefixKit (R : Arith) : Prop extends TraceKit R where
  len_reduce_sub {v : Place R} (e : v.Eval) (a b) {X} (U : Sb X) :
    e.len ((v.reduce a b).sub U).obj = e.trace X (b - a) - e.trace U.quot (b - a)
  len_slide_prefix {v : Place R} (e : v.Eval) (a b X) {s} (hs : 0 ≤ s) :
    e.len (v.slide a (b - s) a b X).range.obj = e.trace X (b - a) - e.trace X (min s (b - a))
  len_slide_sup {v : Place R} (e : v.Eval) (a b) {X} (U : Sb X) {s} (hs : 0 ≤ s) :
    e.len ((v.slide a (b - s) a b X).range ⊔ (v.reduce a b).sub U).obj =
      e.trace X (b - a) - e.trace U.quot (min s (b - a))
  len_reduce_ker {v : Place R} (e : v.Eval) {A B} [IsBundle A] [IsBundle B] (f : Mor A B)
      (h : R.rk A = R.rk B) (a b) :
    e.len ((v.reduce a b).map f).ker.obj = e.trace f.range.quot (b - a)
  len_push_ker {v : Place R} (e : v.Eval) {A B} [IsBundle A] [IsBundle B] (f : Mor A B)
      (h : R.rk A = R.rk B) {a b c} (hab : a ≤ b) (hbc : b ≤ c) :
    e.len ((v.slide a c b c A).push ((v.reduce a c).map f).ker).obj =
      e.trace f.range.quot (c - a) - e.trace f.range.quot (b - a)
  lower_mono {v : Place R} (e : v.Eval) {X} {U : Sb X} {t s} (hst : s ≤ t) :
    e.Lower U t → e.Lower U s
  lower_of_push {v : Place R} (e : v.Eval) {A B} [IsBundle A] [IsBundle B] {f : Mor A B}
      (h : R.rk A = R.rk B) {U : Sb A} {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    e.Done f.range.quot t → e.Lower (f.push U) (s + t) → e.Lower U s

namespace Place.Eval
export PrefixKit (len_reduce_sub len_slide_prefix len_slide_sup len_reduce_ker len_push_ker
  lower_mono lower_of_push)
end Place.Eval

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

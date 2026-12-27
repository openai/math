module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Decoder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Total

/-!
# Testing models and Euler factors: interfaces

The search takes:

* A **ledger**: recursively enumerable validation of models at levels N,
  ensuring agreement with reduction counts away from N.
* A **counter**: predicts Euler factors (correct away from N);
  order to be used for `Decoder`.
* A **tester**: yields a proposed factor at each time, with eventual correctness;
  used to get remaining factors.

Also FP wiring for models.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
open FP

@[fun_prop] theorem fast_n : F Data.n :=
  (F.copy Data.unpack).fst

@[fun_prop] theorem fast_g : F Data.g :=
  (F.copy Data.unpack).snd.fst

@[fun_prop] theorem fast_eqns : F Data.eqns :=
  (F.copy Data.unpack).snd.snd.fst

@[fun_prop] theorem fast_origin : F Data.origin :=
  (F.copy Data.unpack).snd.snd.snd.fst

@[fun_prop] theorem fast_d : F Data.d :=
  (F.copy Data.unpack).snd.snd.snd.snd.fst

@[fun_prop] theorem fast_charts : F Data.charts :=
  (F.copy Data.unpack).snd.snd.snd.snd.snd

@[fun_prop] theorem fast_Data {α : Type} [Code α]
    {n g d : α → ℕ} {e : α → List Equation} {o : α → List ℚ} {c : α → List Chart}
    (hn : F n) (hg : F g) (he : F e) (ho : F o) (hd : F d) (hc : F c) :
    F (fun x => Data.mk (n x) (g x) (e x) (o x) (d x) (c x)) :=
  (F.uncopy Data.unpack).comp (hn.pair (hg.pair (he.pair (ho.pair (hd.pair hc)))))

@[fun_prop] theorem fast_ofDegree {α R I : Type} [Code α] [Code R] [Code I]
    {d : α → ℕ} {f : α → Terms R I} (hd : F d) (hf : F f) :
    F (fun x => ofDegree (d x) (f x)) := by
  unfold ofDegree
  with_reducible_and_instances fun_prop

def modelAt : ℕ → Data := FP.enum Data

theorem surjective_modelAt : Function.Surjective modelAt := enum_surjective Data

@[fun_prop] theorem fast_modelAt : F modelAt := by
  unfold modelAt
  fun_prop

/-- Its reduction counts agree with this target's eigenvalues at this prime. -/
def Data.Counted (M : Data) (T : Target) (p : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ K : Type, ∀ [Field K], Nat.card K = p ^ k →
    (M.count K : ℂ) / (p : ℂ) ^ (k*T.g) =
      ((eigen (T.P p)).map (fun z : ℂ => 1 - (z/p)^k)).prod

/-- Properties of an entry at level N, showing T. -/
structure Data.Entry (M : Data) (N : ℕ) (T : Target) : Prop where
  even : 2 ∣ N
  bound : T.Bound N
  shows : M.Shows T
  counts (p : ℕ) : p.Prime → ¬ p ∣ N → M.Counted T p

structure Ledger where
  valid : ℕ × ℕ → Prop
  accepts : RE valid
  sound (a N) : valid (a,N) → ∃ T, (modelAt a).Entry N T
  complete (T) : ∃ a N, valid (a,N) ∧ (modelAt a).Entry N T

structure Counter where
  order : ℕ → ℕ
  run : ℕ × ℕ × ℕ → List ℤ
  fast_order : F order
  fast_run : F run
  predicts (a : ℕ) (T : Target) (p : ℕ) (hg : (modelAt a).g = T.g) (hp : p.Prime)
    (hc : (modelAt a).Counted T p) : run (a,p,p ^ order a) = row (T.P p)

namespace Counter
attribute [local fun_prop] fast_order fast_run

variable (c : Counter)

def predict (x : ℕ × ℕ) : List ℤ := c.run (x.1, x.2, x.2 ^ c.order x.1)

@[fun_prop] theorem r_predict : R c.predict := by unfold predict; fun_prop

theorem predict_entry {a N T} (he : (modelAt a).Entry N T)
    {p : ℕ} (hp : p.Prime) (hn : ¬ p ∣ N) :
    c.predict (a,p) = row (T.P p) :=
  c.predicts a T p he.shows.2 hp (he.counts p hp hn)

end Counter

structure Tester where
  run : Data × ℕ × ℕ → List ℤ
  fast_run : F run
  predicts (M : Data) (T) : M.Shows T → ∀ p : ℕ, p.Prime →
    ∀ᶠ t in Filter.atTop, run (M,p,t) = row (T.P p)

/-- Intermediate for the counter: brute-force point counts
for field extensions, tightly controlling the input regime. -/
structure Tally where
  order : ℕ → ℕ
  run : ℕ × ℕ × ℕ × ℕ → ℚ
  fast_order : F order
  fast_run : F run
  correct (a p k : ℕ) : p.Prime → 0 < k → k ≤ 48 * ((modelAt a).g + 1) →
    ∃ (K : Type) (_ : Field K), Nat.card K = p^k ∧
      run (a,p,k,p ^ order a) = (modelAt a).count K

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model

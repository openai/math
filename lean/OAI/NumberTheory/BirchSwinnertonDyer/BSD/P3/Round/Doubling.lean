module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round.Witness


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
open Common Spanning Selmer Raw _root_.CategoryTheory CategoryTheory

variable {K : Type} [Field K] [NumberField K] [Places K]

structure Pair (A : AV K) (p : Nat.Primes) {d : ℕ} (x : Fin d → A.pts K)
    (m : ℕ) : Prop where
  pt : Nonempty (gap x ≃+ ZMod (p.val ^ m))
  sha (j : ℕ) : Early p A.Sha j ↔ m ≤ j

section

variable {A : AV K} {p : Nat.Primes} {d : ℕ} {x : Fin d → A.pts K}
  {m : ℕ} (w : Pair A p x m)
include w

theorem Pair.twice {C : Type*} [Category* C] [Abelian C] {r : Ref K}
    (D : Screen (sequences A p r) C) :
    D.Twice x (moves A p r) m := by
  have := A.sha_finite
  have := A.mordellWeil K
  exact D.twice _ (split A p r).some x w.pt w.sha

variable {S : Finset Nat.Primes} {X : Atlas K S} {C : P4.Context}
  {D : Sheet C} {J : Finset ℝ}

theorem Pair.actual_twice (h : X.Comparison D J) (hJ : 2 ≤ J.card)
    (ready : Ready A p S) (codes : ∀ n, (ready.kummer n X.ref).Codes) :
    (actual h hJ ready codes).Twice x (moves A p X.ref) m :=
  w.twice _

open scoped Formal.Lengths in
theorem Pair.formal_twice (h : X.FComparison D J) (hJ : 2 ≤ J.card)
    (ready : Ready A p S) (codes : ∀ n, (ready.kummer n X.ref).Codes) :
    (formal ready h hJ codes).Twice x (moves A p X.ref) m :=
  w.twice _

end

/-- Arbitrarily late first plateau with doubling necessary.
See `Pair.actual_twice`, `Pair.formal_twice`. -/
theorem doubling (A : AV K) (hd : 0 < A.dim) (hr : 0 < A.rank)
    (p : Nat.Primes) (t : ℕ) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Places E) (_ : Algebra K E),
    let B := A.bc (algebraMap K E)
    Module.finrank K E = p.val ^ t ∧
    ∃ m ≥ t, ∃ (d : ℕ) (x : Fin d → B.pts E), Pair B p x m := by
  obtain ⟨E,_,_,_,_,deg,y,hy⟩ := large A hd p t
  refine ⟨E,_,inferInstance,inferInstance,inferInstance,?_⟩
  intro B
  have := B.sha_finite
  have := B.mordellWeil E
  let f : A.pts K →+ B.pts E := A.map (algebraMap K E) rfl
  have hb : 0 < B.rank := hr.trans_le
    (LinearMap.finrank_le_finrank_of_injective (f := f.toIntLinearMap) (A.map_injective ..))
  obtain ⟨m,hm,d,x,a,b⟩ := arrange hb (show B.Sha from y) hy
  exact ⟨deg,m,hm,d,x,a,b⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round

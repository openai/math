module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Syntax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio
open P2 SharedCat


abbrev hop {I : Type} (w : Wrd I) (y x : I) (b a : ℝ)
    (E : Cut Seam) (t : Bool) (U : Pole) :=
  (WOp.tranSign (.plus .tate) y x b a E t U).right w

abbrev rise {I : Type} (w : Wrd I) (x : I) (a b : ℝ) :=
  (WOp.cutoff (.plus .tate) x a b).right w

variable {R : Realization} [R.World] {p ℓ : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]

/-- Formulas bundled as a `Prop` to lighten imports. -/
structure Formulas (S : Sense R ℓ I) (ps : List (Cut (STw ℓ I))) (p : Nat.Primes)
    (x : I) (E H : Cut Seam) (k : ℕ) : Prop where
  ratio {w y b a t u U V D}
      (he : (hop w y x b a E t U).Admits S ps)
      (hh : (hop w y x b a H u V).Admits S ps)
      (de : STw.ofTT ℓ (hop w y x b a E t U).cost ≤ D)
      (dh : STw.ofTT ℓ (hop w y x b a H u V).cost ≤ D) :
      ((hop w y x b a E t U).eval S ps).relax de =
        (p.val ^ k) • (((hop w y x b a H u V).eval S ps).relax dh)
  trip {w y b a c t u U V}
      (hr : (rise w x c a).Admits S ps)
      (he : (hop w y x b a E t U).Admits S ps)
      (hh : (hop w x y c b (revCut H) u V).Admits S ps)
      (cost : 0 ≤ STw.ofTT ℓ (rise w x c a).cost +
          STw.ofTT ℓ (hop w y x b a E t U).cost +
          STw.ofTT ℓ (hop w x y c b (revCut H) u V).cost) :
      (((rise w x c a).eval S ps).comp ((hop w y x b a E t U).eval S ps)).comp
          ((hop w x y c b (revCut H) u V).eval S ps) =
        (p.val ^ k) • ((Sat.id _).relax cost)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio

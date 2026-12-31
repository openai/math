module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Prism
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Pass

/-!
# Detection after duplication
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

open Studio DC

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
 {F G L : ∀ i, Fabric (src i).R D} {J K N : Set D} {a b c d e : D} {j : ℤ}

variable {V : Type} [Fintype V] {c : V → D}

lemma Prism.case_inj (p : ∀ i, Prism (F i) J c)
    {x y : Case T F J d j}
    (eq : ∀ v,
      inlay T F (Set.subset_insert (c v) J) d j x =
      inlay T F (Set.subset_insert (c v) J) d j y) :
    x = y := by
  rw [← sub_eq_zero]
  funext b
  apply T.ext
  let f v i := ((F i).cut J (c v) d).H j
  let z := (x-y) b
  have hit (v) : T.lin (f v) z = 0 := by
    have g : inlay T F (Set.subset_insert (c v) J) d j (x-y) = 0 := by
      rw [map_sub,eq,sub_self]
    exact congrFun g b
  have all : ∀ᶠ ω in T.env, ∀ v, f v (T.idx ω) (T.rep z ω) = 0 := by
    rw [eventually_all]
    intro v
    have g := T.rep_lin (f v) z
    rw [hit] at g
    filter_upwards [g,T.rep_zero (X:=fun i => (((F i).slot (insert (c v) J) d).H j).carrier)] with _ h k using h.symm.trans k
  change ∀ᶠ ω in T.env, T.rep z ω = T.rep (0 : T.Obj (fun i => (((F i).slot J d).H j).carrier)) ω
  filter_upwards [all,T.rep_zero (X:=fun i => (((F i).slot J d).H j).carrier)] with _ h k
  exact ((p _).zero_H _ h).trans k.symm

end OAI.NumberTheory.Langlands.BlochKato.TP.D1

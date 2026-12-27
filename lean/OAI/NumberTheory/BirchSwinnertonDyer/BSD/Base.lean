module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs

/-!
# Metric and arithmetic context

A `Body` is the geometric context on a lattice `X` of *cuts*:
a generic cone, having `X` as its indicators; local spaces with
specialization from the cone; heights with the AR axioms.
Everything in emitter orientation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Restrict
open H2 CAT SharedCat

structure Body (X : Type) [CompleteLattice X] [MetricSpace X]
    [LengthLattice X] {V : Type} (wt : V → ℝ) where
  /-- Generic cone. -/
  C : Type
  [lat : Lattice C]
  [sh : Shifted C]
  [met : MetricSpace C]
  [loose : Loose C]
  [zero : Zero C]
  [based : Based C]
  [cat0 : CAT0 C]
  [complete : CompleteSpace C]
  [cone : IsCone C]
  [tight : Tight C]

  /-- Local spaces. -/
  L : V → Type
  [latL : ∀ v, Lattice (L v)]
  [shL : ∀ v, Shifted (L v)]
  [metL : ∀ v, MetricSpace (L v)]
  [looseL : ∀ v, Loose (L v)]
  [zeroL : ∀ v, Zero (L v)]
  [basedL : ∀ v, Based (L v)]
  [cat0L : ∀ v, CAT0 (L v)]
  [completeL : ∀ v, CompleteSpace (L v)]

  R : ∀ v, Solar C (L v)
  h : C → WithTop ℝ
  ar : IsAR wt R h

  χ : X → C
  χ_ind (x) : IsInd (χ x)
  χ_le {x y} : χ x ≤ χ y ↔ x ≤ y
  χ_onto {c} : IsInd c → ∃ x, χ x = c
  χ_vol (x) : vol (χ x) = size x

namespace Body

attribute [instance] lat sh met loose zero based cat0 complete cone tight
  latL shL metL looseL zeroL basedL cat0L completeL
attribute [simp] χ_le χ_vol

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}
variable (A : Body X wt)

/-- Cut height. -/
def cost (x : X) : WithTop ℝ := A.h (A.χ x)

/-- Reduction of a cut, at duration d. -/
def red (v : V) (d : ℝ) (x : X) : A.L v :=
  A.R v (scale d (A.χ x))

/-- Sector objective minimizer: prox with one generic reference `c`
and a common reference specialized from `z`. -/
def mini (s : Finset V) (c z : A.C) : A.C :=
  prox (expense wt A.R A.h s (fun v => A.R v z) c)

end Body
end BSD.H.Restrict

namespace BSD.H2
open CAT

variable {C : Type*} [Lattice C] [Shifted C] [MetricSpace C] [Zero C]
    [CAT0 C] [IsCone C]
variable {V V' : Type*} {Y : V → Type*}
    [∀ v, Lattice (Y v)] [∀ v, Shifted (Y v)] [∀ v, MetricSpace (Y v)]
    [∀ v, Zero (Y v)] [∀ v, CAT0 (Y v)] [∀ v, CompleteSpace (Y v)]
variable {wt : V → ℝ} {wt' : V' → ℝ}
  {R : ∀ v, Solar C (Y v)} {h : C → WithTop ℝ}
variable (e : V' ↪ V) (we : ∀ v, wt' v = wt (e v))

include we

lemma aug_ports (s : Finset V') (z : ∀ v, Y v) :
    aug wt' (fun v => R (e v)) h s (fun v => z (e v)) =
      aug wt R h (s.map e) z := by
  funext x
  simp only [aug, Jsum, Finset.sum_map, we]

lemma expense_ports (s : Finset V') (z : ∀ v, Y v) :
    expense wt' (fun v => R (e v)) h s (fun v => z (e v)) =
      expense wt R h (s.map e) z := by
  funext _ _
  rw [expense, expense, aug_ports e we]

lemma IsAR.ports (ha : IsAR wt R h) : IsAR wt' (fun v => R (e v)) h where
  wt_pos v := by rw [we]; exact ha.wt_pos _
  zero := ha.zero
  nonneg := ha.nonneg
  lsc := ha.lsc
  map_scale := ha.map_scale
  map_shift := ha.map_shift
  aug_submod s z := by
    obtain ⟨z,rfl⟩ : ∃ z' : ∀ v, Y v, z = fun v => z' (e v) := by
      have h (v) : ∃ y : Y v, ∀ x (p : v = e x), z x = p ▸ y := by
        by_cases hv : ∃ x, v = e x
        · obtain ⟨x,rfl⟩ := hv
          refine ⟨z x, fun x' p => ?_⟩
          obtain rfl := e.injective p
          rfl
        · exact ⟨0, fun x p => (hv ⟨x,p⟩).elim⟩
      choose y hy using h
      exact ⟨y, funext fun x => hy _ x rfl⟩
    rw [aug_ports e we]; exact ha.aug_submod _ _

end BSD.H2

namespace BSD.H.Restrict.Body
open H2 SharedCat
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}

variable (A : Body X wt)
variable {V' : Type} {wt' : V' → ℝ} (e : V' ↪ V) (we : ∀ v, wt' v = wt (e v))

@[instance_reducible] def ports : Body X wt' where
  C := A.C
  L v := A.L (e v)
  R v := A.R (e v)
  h := A.h
  ar := A.ar.ports e we
  χ := A.χ
  χ_ind := A.χ_ind
  χ_le := A.χ_le
  χ_onto := A.χ_onto
  χ_vol := A.χ_vol

theorem mini_ports (s : Finset V') (c z) :
    (A.ports e we).mini s c z = A.mini (s.map e) c z := by
  have h := expense_ports (h := A.h) (R := A.R) e we s (fun v => A.R v z)
  exact congrArg prox (congrFun h c)

end BSD.H.Restrict.Body

end OAI.NumberTheory.BirchSwinnertonDyer

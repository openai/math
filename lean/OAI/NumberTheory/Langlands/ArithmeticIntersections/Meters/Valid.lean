module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Ordinary
public import OAI.NumberTheory.Langlands.Digit.API
public import OAI.NumberTheory.Langlands.Digit.Geometry.Distance

/-!
# Extracting the digit models from scripts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Lab Filter

private lemma onDigit {K : LabelKit} {G : Geo K} {A : Lab K} {X : Type} [Lattice X]
    {w : ℝ} {g : Geometry X} [g.Laws] {f : X → State G A}
    (hs : ∀ U, g.valid U →
      dist (f U) 0 ^ 2 = w * g.dSq U g.std ∧
      lon (f U) = w * g.cost U ∧ G.rate A = w * g.mass)
    (hd : ∀ {U V}, g.valid U → g.valid V →
      dist (f U) (f V) ^ 2 = w * g.dSq U V) :
    OnDigit w g f where
  std := by simpa [g.dSq_self g.valid_std] using (hs _ g.valid_std).1
  dSq := hd
  lon h := (hs _ h).2.1
  rate := (hs _ g.valid_std).2.2
  delta t U h := by
    have v := g.valid_delta t h
    symm
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [dist_warm_sq, hd h v, g.dSq_comm, g.dSq_delta h h, g.dSq_self h,
      (hs _ h).2.1, (hs _ v).2.1, (hs _ h).2.2, g.cost_delta t h]
    ring


namespace Physical

variable {T : PlaceTower} {p : Nat.Primes} {G : Geo finiteKit}
    {P : Acting (script T) p (State G)} {w : ℝ}

lemma stats (h : P.GoodAt rate w .always) (D : ALab finiteKit) [PPower p D]
    (U) (hv : (physical p D).valid U) :
    dist ((model P).read D U) 0 ^ 2 = w * (physical p D).dSq U (physical p D).std ∧
    lon ((model P).read D U) = w * (physical p D).cost U ∧
    G.rate D.lab = w * rate D.lab := by
  classical
  let i : Name p := ⟨D, U⟩
  have hi : i.ok := ⟨inferInstance, hv⟩
  simpa only [script, samples, ite_eq_left hi] using! h.sample i

lemma valid [Digit.API] (h : P.GoodAt rate w .always) (hw : 0 < w) (hr : HasRate G w) :
    (model P).Valid w where
  pos := hw
  hasRate := hr
  laws D _ := by
    apply onDigit _ (fun hx hy => h (.test (Test.dist D hx hy)))
    intro U hv
    rw [mass_physical]
    exact stats h D U hv
  direct D E _ _ _ _ hx hy := h.eq (Test.direct D E hx hy)
  project D E _ e _ hx := h.eq (Test.project D E e hx)

end Physical

namespace Ordinary

variable {o : OrdFrame} {p : Nat.Primes} {G : Geo o.kit} {Y : Shots o.kit}
    {E : Extra o Y} {P : Acting (script o Y E) p (State G)} {w : ℝ}


lemma valid_of_laws
    (laws : ∀ (D : o.replica) [∀ i, PPower p (D.seq i)], (o.digit p D).Laws)
    (h : P.GoodAt o.labScale.rate w .always)
    (hw : 0 < w) (hr : ∀ A, G.rate A = w * o.labScale.rate A) :
    (model P).Valid w where
  pos := hw
  rate := hr
  laws D _ := by
    let := laws D
    refine onDigit ?_ (fun hx hy => h (.test (.inl ⟨rfl, Test.dist D hx hy⟩)))
    intro U hv
    classical
    let i : Name o p := ⟨D, U⟩
    have hi : i.ok := ⟨inferInstance, hv⟩
    simpa only [script, samples, ite_eq_left hi] using! h.sample i
  direct D D' _ _ _ _ hx hy := h.eq (.inl ⟨rfl, Test.direct D D' hx hy⟩)
  project D D' _ _ f e _ hr' hf hx :=
    h.eq (.inl ⟨rfl, Test.project D D' f e hr' hf hx⟩)

end Ordinary

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Links

/-! # Sweeping bundle maps through a limit -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

open Filter Topology MeasureTheory
open scoped NNReal

/-- Numerical data: strong after a degree rescaling. -/
structure Zoom {R S : Arith} (m : TMap R S) (c : ℝ) : Prop where
  pos : 0 < c
  faithful : m.c.Faithful
  rank (P) : S.rank (m.g P) = R.rank P
  deg (X) : S.deg (m.c X) = c * R.deg X
  d (A : R.Bundle) (Y : A.Cut) :
    (m.bundle A).d (m.g.sub Y) = c * A.d Y
  tilt (A : R.Bundle) (J : List (ℝ≥0 × A.Cut)) (x : ℝ) :
    (m.bundle A).tiltSup
        (J.map (fun p => (c.toNNReal * p.1, m.g.sub p.2))) (c * x) =
      c * A.tiltSup J x
  slope [R.Coherent] [S.Coherent] (A : R.Bundle) :
    (m.bundle A).slope = A.slope.map (c * ·)

section
variable {I : Type} {U : UFrame I} {R S : I → Arith} {T T' : Arith}

/-- Like `Arith.Induced`, but for tensor maps without requiring degree
preservation (we use with `Zoom`). -/
structure ByTerms (p : Passage U R T) (q : Passage U S T')
    (a : ∀ i, TMap (R i) (S i)) (m : TMap T T') where
  ride {A B} : Bridge p A B → Bridge q (fun i => (a i).bundle (A i)) (m.bundle B)
  cut {A B} (b : Bridge p A B) {X Y} :
    b.Cut X Y → (ride b).Cut (fun i => (a i).g.sub (X i)) (m.g.sub Y)
  mor {A B A' B'} (b : Bridge p A B) (b' : Bridge p A' B') (f) :
    (ride b).mor (ride b') (fun i => (a i).c.map (f i)) = m.c.map (b.mor b' f)
  tensor {A B A' B'} (b : Bridge p A B) (b' : Bridge p A' B') :
    ((ride b).tensor (ride b')).mor (ride (b.tensor b'))
      (fun i => ((a i).tc.mul _ _).hom) = (m.tc.mul _ _).hom
  unit : q.unit.mor (ride p.unit) (fun i => (a i).tc.unit.hom) = m.tc.unit.hom

structure Sweep (p : Passage U R T) (q : Passage U S T')
    (a : ∀ i, TMap (R i) (S i)) (c : ℝ) (m : TMap T T') : Prop extends Zoom m c where
  terms : Nonempty (ByTerms p q a m)

end

abbrev Wide {I : Type} (U : UFrame I) (R : I → Arith) (T : Arith) :=
  ALim U R (Map.id T)

structure SweepLaw : Prop where
  of_strong
      {R S : Arith} [R.Coherent] [S.Coherent]
      (m : Map R S) (h : m.Strong) :
    Zoom m.toTMap 1
  of_equivalence
      {R S : Arith} [R.Coherent] [S.Coherent]
      (m : TMap R S) (c : ℝ) (hc : 0 < c)
      (rank : ∀ P, S.rank (m.g P) = R.rank P)
      (deg : ∀ X, S.deg (m.c X) = c * R.deg X)
      (n : TMap S R)
      (left : Nonempty ((m.seq n).Iso (Map.id _).toTMap))
      (right : Nonempty ((n.seq m).Iso (Map.id _).toTMap)) :
    Zoom m c
  sweep
      {I : Type} {U : UFrame I} {R S : I → Arith} {T T' : Arith}
      (u : Wide U R T) (v : Wide U S T')
      {a : ∀ i, TMap (R i) (S i)}
      {c : I → ℝ} {r : ℝ} (ha : ∀ i, Zoom (a i) (c i))
      (hc : Tendsto c U.f (𝓝 r)) (hr : 0 < r) :
    ∃ m, Sweep u.pass v.pass a r m

structure Synchrony : Prop where
  iso
      {I : Type} {U : UFrame I} {R S : I → Arith} {T T' : Arith}
      {u : Wide U R T} {q : Passage U S T'}
      {a : ∀ i, TMap (R i) (S i)}
      {m : TMap T T'}
      (k : ByTerms u.pass q a m)
      {b : ∀ i, TMap (R i) (S i)}
      {n : TMap T T'}
      (l : ByTerms u.pass q b n) (e : ∀ i, Nonempty ((a i).Iso (b i))) :
    Nonempty ((bus m).Link (bus n))
  unit
      {I : Type} {U : UFrame I} {R : I → Arith} {T : Arith}
      {u : Wide U R T}
      {a : ∀ i, TMap (R i) (R i)}
      {m : TMap T T}
      (k : ByTerms u.pass u.pass a m) (e : ∀ i, Nonempty ((a i).Iso (Map.id _).toTMap)) :
    Nonempty ((bus m).Link (.id _))
  seq
      {I : Type} {U : UFrame I} {R S : I → Arith} {T T' : Arith}
      {u : Wide U R T} {q : Passage U S T'}
      {a : ∀ i, TMap (R i) (S i)}
      {m : TMap T T'}
      (k : ByTerms u.pass q a m)
      {W : I → Arith} {T'' : Arith} {r : Passage U W T''}
      {b : ∀ i, TMap (S i) (W i)}
      {c : ∀ i, TMap (R i) (W i)}
      {n : TMap T' T''} {o : TMap T T''}
      (l : ByTerms q r b n) (s : ByTerms u.pass r c o)
      (e : ∀ i, Nonempty (((a i).seq (b i)).Iso (c i))) :
    Nonempty (((bus m).seq (bus n)).Link (bus o))

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

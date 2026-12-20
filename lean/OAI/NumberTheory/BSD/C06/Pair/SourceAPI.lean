module

public import OAI.NumberTheory.BSD.C06.Pair.Config
public import OAI.NumberTheory.BSD.C06.Pair.Trial
public import OAI.NumberTheory.BSD.C06.Ice.Target
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Display
public import OAI.NumberTheory.BSD.C07.Rays.DualEuler

/-!
# Trials: target API

Conjunction of matched cones in the marked box trial
and its normalized dual length polynomial.
General estimates and the Ice inequality (see ../Ice).
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC (Geo)
namespace OAI.NumberTheory.BSD.C06.Pair
open C07 EP

variable [RFClosed]

namespace Source

variable {S : ArithSys} {E : Geo} {c : Color} {ι : Type} [Fintype ι]
variable {δ s : ℚ}
variable (D : Source S E c ι) (A : Span c ι) (x : Single δ s)

@[expose] def cut (M : Finset ι) :=
  (D.coupled A x).diags (fun i : M => i.val) Subtype.val 0 (fun _ => x.l) (fun _ => x.e)

@[expose] def poly (M : Finset ι) : Poly :=
  normalize A x (D.cut A x M).dualEuler

lemma cut_mono {M N : Finset ι} (h : M ⊆ N) : D.cut A x M ≤ D.cut A x N := by
  rw [cut, cut, Coupled.diags, Coupled.diags]
  exact iSup_le fun i => le_iSup_of_le (⟨i.val, h i.property⟩ : N) le_rfl

structure Law : Prop where
  display {M a b} (h : Ready δ M a b) :
    (D.coupled A x).Display (s • a) ((x.r*s) • b)
      (D.cut A x M) (D.diags x a b M)
  diagLaw [DecidableEq ι] (M) : DiagLaw A δ M (D.poly A x M)
  diff {M N : Finset ι} (h : M ⊆ N) {a b} (r : Ready δ N a b) :
    (D.poly A x M - D.poly A x N).Nonneg (A.diag a b)
  real (f : Focus ι) (z : ℤˣ) :
    (u (f.dir A.y (z : ℤ)) * u (f.dir A.z (z : ℤ))) • D.poly A x f.pair = 0

end Source

class SourceAPI : Prop where
  law {S : ArithSys} {E : Geo} {c : Color} {ι : Type} [Fintype ι]
    {D : Source S E c ι} (h : D.Valid) (A : Span c ι) {δ s} (x : Single δ s) :
    D.Law A x
  ice {S : ArithSys} {E : Geo} {ι : Type} [Fintype ι]
    {D : Source S E .M ι} (h : D.Valid) (A : Span .M ι)
    (p : Nat.Primes) (good : auxCurve.Good p) (inert : p.val % 4 = 3)
    {δ s} (lo hi : Single δ s) (cross : Cross p lo hi) (f : Focus ι) :
    IceBound A δ f (D.poly A lo f.pair + D.poly A hi f.pair)

end OAI.NumberTheory.BSD.C06.Pair

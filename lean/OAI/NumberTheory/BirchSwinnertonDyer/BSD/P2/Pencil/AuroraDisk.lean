module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Base


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open PowerSeries Real

/-- A frame on the residue disk through x, a local parameter
given by a section, and expansion in this parameter (in that frame). -/
structure Disk (P : Pencil) (v : AbsPlace) (x : P.Point) where
  E : P.USec
  T : P.USec
  at_E : P.At 1 E
  at_T : P.At P.very T
  whole_E : P.WholeAt v E
  whole_T : P.WholeAt v T
  expansion (n : ℕ) : P.USec →ₗ[Qbar] Qbar⟦X⟧
  mul (k n s t) : expansion (k+n) (s*t) = expansion k s * expansion n t
  one : expansion 0 1 = 1
  expansion_E : expansion 1 E = 1
  expansion_T : expansion P.very T = X
  constant (k s) : constantCoeff (expansion k s) = P.nVal v k x s
  order (k s) : (expansion k s).order = s.order () x
  integral {k s} (h : P.At k s) (hw : P.WholeAt v s) (j) :
    v.abs (coeff j (expansion k s)) ≤ 1
  cost : ∃ (F : Level) (p : Pole), p.IsPin ∧ 0 ≤ p ∧
    ∀ (n j : ℕ) (m : P.HMon n) (w : AbsPlace),
      coeff j (expansion n (P.uMon m.1)) ∈ F.toIntermediateField ∧
      w.abs (coeff j (expansion n (P.uMon m.1))) ≤
        exp (((n : ℝ) + j + 1) * p (.inl w))
  val_E (y) (hy : P.chord v x y < 1) : P.nVal v 1 y E = 1
  isometry {y z} (hy : P.chord v x y < 1) (hz : P.chord v x z < 1) :
    v.abs (P.nVal v P.very y T - P.nVal v P.very z T) = P.chord v y z
  simple {y} (hy : P.chord v x y < 1) :
    (T - P.nVal v P.very y T • E ^ P.very).order () y = 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

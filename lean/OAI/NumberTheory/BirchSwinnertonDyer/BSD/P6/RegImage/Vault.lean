module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Plant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Bank.Port

/-!
# The regulator with its Euler formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate


open PathMark Thom Cord BSDSpec.RegImage Slat

/-- Image group (Yoneda classes of cord extensions). -/
abbrev Target (E : EC ℚ) (m : ℕ) :=
  (unit meshQ).Ext (E.qp.cordOne.twist m)

abbrev GroupOf (E : EC ℚ) (r : ℕ) := SquareGL (SymPair E.sap.S) r

variable {E : EC ℚ}

abbrev diag (E : EC ℚ) (r : ℕ) : GroupOf E r →* SquareGL E.sap.S r :=
  SquareGL.map (symPairDiag E.sap.S).toRingHom r

abbrev down {p : E.qp.Pool} (h : p ≤ E.sap) (r : ℕ) :
    GroupOf E r →* SquareGL p.S r :=
  SquareGL.map ((QP.Pool.res h).comp (symPairDiag E.sap.S).toRingHom) r

lemma down_self (E : EC ℚ) (r : ℕ) :
    down (le_refl E.sap) r = diag E r := by
  rw [down,QP.Pool.res_refl]; rfl

def factor (n : ℕ) : ℚ := (-1)^n / (2 * n.factorial)

lemma factor_ne_zero (n : ℕ) : factor n ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (mul_ne_zero (by norm_num) (by exact_mod_cast n.factorial_ne_zero))

abbrev SourceK (E : EC ℚ) (n : ℕ) :=
  RationalK (SymPair E.sap.S) (2*n)

abbrev Ensemble {n} (K : SourceK E n) := ↥(K.motivic (n+1))

abbrev localize (p : E.qp.Pool) (m : ℕ) :=
  (((Dia.ofHom p.ι).cordBQPiece 1 1 (add_zero _)).twist m).push (X := unit meshQ)

/-- A motivic source model and its regulator; the property states
how to compute it. -/
structure Ledger (E : EC ℚ) (n : ℕ) where
  K : SourceK E n
  reg : Ensemble K →ₗ[ℚ] Target E (n+1)
  compute {p : E.qp.Pool} (h : p ≤ E.sap) (r : ℕ)
    (β : Primitive (GroupOf E r) (2*n))
    (B : Bank (GroupOf E r)) (z : B.Cell → ℤ)
    (hz : B.Presents z β.val)
    (x : Ensemble K) (hx : K.cls r β = x.val) :
    localize p (n+1) (reg x) =
      factor n •
        ((capture p.a p.smooth
          (flag (down h r) (B.port β z hz))
          (routeTip (down h r) B)).wt (n+1:ℕ)).spark 1 (n+1:ℕ)
  projection : Projection.{0} K (n+1)

lemma cover {n} (K : SourceK E n) (x : Ensemble K) :
    ∃ r, n+1 ≤ r ∧
      ∃ (β : Primitive (GroupOf E r) (2*n)) (B : Bank (GroupOf E r)) (z : B.Cell → ℤ),
        B.LE (2*n) ∧ B.Presents z β.val ∧ ∃ q : ℚ, q ≠ 0 ∧ K.cls r β = q • x.val := by
  obtain ⟨r,hr,β,h⟩ := K.cover (n+1) x
  obtain ⟨B,b,q,hq,z,hz⟩ := Bank.covers β
  exact ⟨r,hr,q • β,B,z,b,hz,q,hq,by rw [map_smul,h]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

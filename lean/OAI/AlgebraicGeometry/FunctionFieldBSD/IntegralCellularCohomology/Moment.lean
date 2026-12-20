module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Kummer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.L
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Det
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Fiber

/-!
# Integral cellular matrices

Free coordinates for the cells with Frobenius given by one integral
matrix each, independent of level.

Using the finite trace formula and the identification of fiber
traces, we express the moments as ghost coordinates of the ratio of
the two cellular determinants.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Elle La Sel

variable {p ℓ : ℕ} [Fact p.Prime]
variable [Fact ℓ.Prime]

section

variable {S : Site} {L : ShLattice S ℓ} {D : Obs S}

structure Coordinates (L : ShLattice S ℓ) (D : Obs S) where
  rank : ℕ
  F : Matrix (Fin rank) (Fin rank) ℤ_[ℓ]
  e (n : ℕ) : D.obj (L.F n) ≃+ (Fin rank → ZMod (ℓ^n))
  commute (n : ℕ) (x) : e n (D.phi _ x) = (F.map (PadicInt.toZModPow n)).mulVec (e n x)

lemma coordinates (L : ShLattice S ℓ) (good : ∀ n, D.Good (ℓ^n)) :
    Nonempty (Coordinates L D) := by
  have h := L.lattice good
  have := h.finite
  have := h.free
  let b := Module.finBasis ℤ_[ℓ] (L.tower D).Lim
  exact ⟨⟨_, _, h.coord b, h.coord_hom b (L.phi D)⟩⟩

lemma Coordinates.trace (c : Coordinates L D) (n r : ℕ) :
    ztr (ℓ^n) (D.iter r (L.F n)) = PadicInt.toZModPow n (c.F^r).trace := by
  let M := (c.F^r).map (PadicInt.toZModPow n)
  have free := (zfree_pi _ _).of_equiv (c.e n).symm
  have eq (x) : c.e n (D.iter r (L.F n) x) = ((c.F^r).map (PadicInt.toZModPow n)).mulVec
      (c.e n x) := by
    let f : AddMonoid.End _ := D.phi (L.F n)
    change c.e n ((f^r) x) = _
    induction r with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]; rfl
    | succ r ih =>
      rw [pow_succ', pow_succ', Matrix.map_mul, ← Matrix.mulVec_mulVec, ← ih]
      exact c.commute _ _
  refine (ztr_conj free (e := (c.e n).toAddMonoidHom) (c.e n).bijective
    (g := M.toLin'.toAddMonoidHom) eq).trans ?_
  rw [ztr_pi]
  simp [Matrix.trace, M]

end

variable {A : AGp (Sp (G p))} {h : Ready A ℓ}

/-- Ratio of Frobenius determinants. -/
def ratio {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : Matrix ι ι ℤ_[ℓ]) (G : Matrix κ κ ℤ_[ℓ]) : PolyFrac ℚ_[ℓ] :=
  ((PolyFrac.det F) * (PolyFrac.det G)⁻¹).map (algebraMap _ _)

/-- Moment formula. -/
theorem moment [FFPoly.Available] (ne : ℓ ≠ p) (hA : A.Good)
    (C : Cells p ℓ)
    (c₁ : Coordinates h.lattice C.C1) (c₂ : Coordinates h.lattice C.C2)
    (r : ℕ) (hr : 0 < r) :
    (ratio c₁.F c₂.F).ghost r = traceSum A (GaloisField p r) := by
  have card := GaloisField.card p r hr.ne'
  have : NeZero r := ⟨hr.ne'⟩
  have hℓ : (ℓ : GaloisField p r) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (GaloisField p r) p]
    exact fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp d).symm
  have := C.fixed_finite r hr
  let := Fintype.ofFinite (Fix p r)
  let e := fixEquiv (fixGF p r) card
  let := Fintype.ofEquiv _ e.symm
  choose t tr red using h.trace_fiber hA (fixGF p r) card hℓ
  have eq : -(c₁.F^r).trace + (c₂.F^r).trace = ∑ x, t x := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [map_add, map_neg, ← c₁.trace, ← c₂.trace,
        ← C.trace n (h.lattice.localFree n) r hr (h.fiber n),
        finsum_eq_sum_of_fintype, ← e.sum_comp, map_sum]
    exact Finset.sum_congr rfl fun x _ => red x n
  rw [ratio, PolyFrac.ghost_map, PolyFrac.ghost_mul, PolyFrac.ghost_inv,
      PolyFrac.ghost_det _ hr, PolyFrac.ghost_det _ hr, neg_neg, eq,
      map_sum, traceSum, finsum_eq_sum_of_fintype, Rat.cast_sum]
  exact Finset.sum_congr rfl fun x _ => tr x

end OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell

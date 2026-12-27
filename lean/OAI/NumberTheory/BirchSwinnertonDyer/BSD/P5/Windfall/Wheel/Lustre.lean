module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.RealizationTorus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps

/-! # The Weil spectral estimate for an even winding -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Common P4

/-- Read ℓ-adic integers in ℂ, given the algebra on the field. -/
@[expose] public def watch (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    ℤ_[ℓ] →+* ℂ :=
  (algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])

variable {p ℓ : Nat.Primes} {A B C : Coeff}

private def Away (A : Coeff) (p : Nat.Primes) : Prop :=
  ∀ (ℓ : Nat.Primes), ℓ ≠ p → (ratPlace p).inertia ≤ (A.act ℓ).ker


private lemma Away.of_good (h : A.GoodAt p) : Away A p := by
  rintro ℓ hl g ⟨g,hg,rfl⟩; exact h.unram hl hg

private lemma Away.switch (e : A.KIso B) (odd : p.val ≠ 2) (h : Away A p) : Away B p := by
  intro ℓ hl g hg
  have s := e.isKEquivariant ℓ g (inertia_le_gaussSub (ratPlace p) odd hg)
  rw [show A.act ℓ g = 1 from h ℓ hl hg, Matrix.mul_one] at s
  change B.act ℓ g = 1
  rw [← Matrix.mul_one (B.act ℓ g), ← Matrix.castInt_one, ← e.matrix.val_inv,
    Matrix.castInt_mul,← Matrix.mul_assoc,s]

section
variable {i : A ⟶ B} {j : B ⟶ C} (e : Matrix.Splitting i.matrix j.matrix)
include e

private lemma Away.ends (h : Away B p) : Away A p ∧ Away C p := by
  constructor
  · intro ℓ hl g hg
    have s := i.act ℓ g
    rw [show B.act ℓ g = 1 from h ℓ hl hg, Matrix.one_mul] at s
    change A.act ℓ g = 1
    rw [← Matrix.one_mul (A.act ℓ g),← Matrix.castInt_one,← e.ri,
      Matrix.castInt_mul, Matrix.mul_assoc, ← s]
  · intro ℓ hl g hg
    have s := j.act ℓ g
    rw [show B.act ℓ g = 1 from h ℓ hl hg, Matrix.mul_one] at s
    change C.act ℓ g = 1
    rw [← Matrix.mul_one (C.act ℓ g),← Matrix.castInt_one,← e.ps,
      Matrix.castInt_mul,← Matrix.mul_assoc,s]

private lemma thread (g) :
    (B.act ℓ g).trace = (A.act ℓ g).trace + (C.act ℓ g).trace := by
  rw [← Matrix.mul_one (B.act ℓ g), ← Matrix.castInt_one, ← e.id,
    Matrix.castInt_add, Matrix.castInt_mul, Matrix.castInt_mul,
    Matrix.mul_add, Matrix.trace_add,
    ← Matrix.mul_assoc,i.act, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.castInt_mul,e.ri,Matrix.castInt_one,Matrix.one_mul,
    ← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    ← j.act,Matrix.mul_assoc,← Matrix.castInt_mul,e.ps,Matrix.castInt_one,Matrix.mul_one]

end

private def Bright (A : Coeff) (p : Nat.Primes) : Prop :=
  ∃ s : Multiset ℂ,
    (∀ x ∈ s, IsIntegral ℤ ((p : ℂ)*x) ∧ ‖x‖ ≤ 1) ∧
    ∀ (ℓ : Nat.Primes), ℓ ≠ p → ∀ [Algebra ℚ_[ℓ] ℂ] (n : ℕ),
      watch ℓ (A.act ℓ ((ratPlace p).arithFrob⁻¹ ^ n)).trace =
        (s.map (· ^ n)).sum

private lemma stitch {i : A ⟶ B} {j : B ⟶ C} (e : Matrix.Splitting i.matrix j.matrix)
    (l : Bright A p) (r : Bright C p) : Bright B p := by
  obtain ⟨s,g,k⟩ := l
  obtain ⟨t,h,w⟩ := r
  refine ⟨s+t, fun x m => (Multiset.mem_add.mp m).elim (g x) (h x), ?_⟩
  intro ℓ ne _ n
  rw [thread e, map_add,k ℓ ne,w ℓ ne,Multiset.map_add,Multiset.sum_add]

private lemma pp (p : Nat.Primes) : (p : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr p.prop.ne_zero

private lemma lume [Algebra ℚ_[ℓ] ℂ] (n : ℕ) (ne : ℓ ≠ p) :
    watch ℓ (cyc ℚ ℓ ((ratPlace p).arithFrob⁻¹ ^ n)).val = (p : ℂ)⁻¹ ^ n := by
  rw [map_pow,map_inv,Units.val_pow_eq_pow_val,map_pow]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [← map_natCast (watch ℓ),← show _ = (p : ℤ_[ℓ]) from cyc_arithFrob (ratPlace p) ne.symm,
    ← map_mul,Units.inv_mul,map_one]

private lemma twinkle (e : MIso B.ι A.ι ℤ) {g}
    (h : B.act ℓ g * e.val.castInt _ = e.val.castInt _ * A.act ℓ g) :
    (B.act ℓ g).trace = (A.act ℓ g).trace := by
  rw [← Matrix.mul_one (B.act ℓ g), ← Matrix.castInt_one, ← e.val_inv,
    Matrix.castInt_mul,← Matrix.mul_assoc,h,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.castInt_mul,e.inv_val,Matrix.castInt_one,Matrix.one_mul]

private lemma point (x) : Bright (.triv x) p := by
  refine ⟨Multiset.replicate (Fintype.card (Coeff.triv x).ι) 1, ?_,?_⟩
  · simp [Multiset.mem_replicate, isIntegral_natCast (R := ℤ)]
  · simp

private lemma tor (T : GS ℚ) [h : T.IsSplitTorus] : Bright T.cof p := by
  obtain ⟨n,⟨i⟩⟩ := h.split
  let A := (GS.splitTorus ℚ (Fin n)).cof
  let e : A ≅ T.cof := GS.cofIso i.symm
  have hp : (1:ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  refine ⟨Multiset.replicate (Fintype.card A.ι) (p:ℂ)⁻¹, ?_,?_⟩
  · intro x h
    rw [(Multiset.mem_replicate.mp h).2,mul_inv_cancel₀ (pp p), norm_inv,Complex.norm_natCast]
    exact ⟨isIntegral_one,inv_le_one_of_one_le₀ hp⟩
  · intro ℓ ne _ r
    rw [twinkle (Coeff.toMIso e) (e.hom.act ..),GS.splitTorus.cof_act,
      Matrix.trace_smul,smul_eq_mul,map_mul,lume r ne]
    simp [mul_comm]

public lemma spectral_sum [Algebra ℚ_[ℓ] ℂ] {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : Matrix ι ι ℤ_[ℓ]) (n : ℕ) :
    watch ℓ (m ^ n).trace = ((m.charpoly.map (watch ℓ)).roots.map (· ^ n)).sum := by
  rw [AddMonoidHom.map_trace,Matrix.map_pow, ← Matrix.trace_toLin'_eq,
    Matrix.toLin'_pow,trace_pow,Matrix.charpoly_toLin', Matrix.charpoly_map]

private lemma ab (Y : AV ℚ) (u : Away Y.cof p) : Bright Y.cof p := by
  let h := Y.eulerCompatible
  refine ⟨(Y.euler (ratPlace p)).roots, fun x m => ⟨h.root_integral _ m,?_⟩,?_⟩
  · have hp : (1:ℝ) ≤ (ratPlace p).q := by
      exact_mod_cast (show 1 ≤ (ratPlace p).q from p.prop.one_lt.le)
    rcases h.weight _ m with e|e <;> rw [e]
    · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hp)
    · exact inv_le_one_of_one_le₀ hp
  · intro ℓ ne _ n
    have un : (ratPlace p).inertia ≤ (Y.cof.matRep ℓ).V.ρ.ker := by
      rw [MatRep.ker_V]
      exact u ℓ ne
    rw [map_pow,spectral_sum,← h.map_eulerQ]
    have em : algebraMap ℚ ℂ =
        (algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℚ ℚ_[ℓ]) := Subsingleton.elim ..
    rw [em, ← Polynomial.map_map,h.map_eulerQ_of_iso ne (Y.vpCofIso ℓ),
      frobPoly_unramified _ _ _ un, watch, ← Polynomial.map_map,
      ← Matrix.charpoly_map, ← Matrix.charpoly_toLin']
    rfl

private lemma lit (Y : GS ℚ) [h : Y.IsSplitSemiAV] {x : Shape} (M : OneMotive Y x)
    (u : Away M.cof p) : Bright M.cof p := by
  obtain ⟨T,Z,i,j,hT,e⟩ := h.exists_split_extension
  have a := ((u.ends M.splitting).1.ends e.cofSplitting).2
  exact stitch M.splitting (stitch e.cofSplitting (tor T) (ab Z a)) (point _)

private lemma transpose (A : Coeff) [Algebra ℚ_[ℓ] ℂ] (ne : ℓ ≠ p) (n : ℕ) :
    (p : ℂ)^n * watch ℓ (A.cartier.act ℓ ((ratPlace p).arithFrob⁻¹ ^ n)).trace =
      watch ℓ (A.act ℓ ((ratPlace p).arithFrob ^ n)).trace := by
  rw [Coeff.cartier_act,Matrix.trace_smul,Matrix.trace_transpose,smul_eq_mul,
    map_mul,lume n ne,← mul_assoc,← mul_pow,mul_inv_cancel₀ (pp p),one_pow,
    one_mul,inv_pow,inv_inv]


/-- Common integral spectrum for arithmetic Frobenius to the n-th power, n even. -/
public theorem lustre (l : A.IsLow) (odd : p.val ≠ 2) (good : A.GoodAt p)
    {n : ℕ} (h : Even n) :
    ∃ s : Multiset ℂ,
      (∀ z ∈ s, IsIntegral ℤ z ∧ ‖z‖ ≤ (p : ℝ)^n) ∧
      ∀ (ℓ : Nat.Primes), p ≠ ℓ → ∀ [Algebra ℚ_[ℓ] ℂ],
        ((A.act ℓ ((ratPlace p).arithFrob ^ n)).charpoly.map (watch ℓ)).roots = s := by
  obtain ⟨Y,x,M,hY,⟨e⟩⟩ := l.cartier.geometric
  obtain ⟨s,b,w⟩ := lit Y M (Away.switch e odd (.of_good good.cartier))
  refine ⟨s.map (fun z => ((p:ℂ)*z)^n), ?_, ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    refine ⟨(b z hz).1.pow _, ?_⟩
    rw [norm_pow,norm_mul,Complex.norm_natCast]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) (b z hz).2) _
  · intro ℓ ne _
    apply eq_of_power_sums
    intro r
    have g : (ratPlace p).arithFrob⁻¹ ^ (n*r) ∈ gaussSub := by
      obtain ⟨d,rfl⟩ := h
      rw [← gaussChar_eq_one,map_pow,← two_mul,mul_assoc,pow_mul,Int.units_sq,one_pow]
    rw [← spectral_sum,← map_pow,← pow_mul,← transpose A ne.symm,
      ← twinkle e.matrix (e.isKEquivariant ℓ _ g),w ℓ ne.symm]
    simp [← pow_mul,mul_pow, Multiset.sum_map_mul_left]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel

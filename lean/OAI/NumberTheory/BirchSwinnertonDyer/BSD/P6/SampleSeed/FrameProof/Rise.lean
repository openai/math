module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ACrisLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.CoeffTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsOps

/-!
# Frame construction: twist induction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common P4 Hodge Module CategoryTheory
open scoped _root_.Matrix ComplexConjugate

namespace FrameProof

lemma dr (Y : SampleSeed) (n : ℕ) (p : Nat.Primes) : ((Y.obj n).localRep p).IsDR := by
  induction n with
  | zero =>
    cases Y with
    | tate =>
      change (Coeff.tate.localRep p).IsDR
      rw [Coeff.localRep_tate]
      exact MatRep.IsDR.tate p Unit
    | rose => exact ((MatRep.drWeights_iff ..).mp (Rose.Y_weights.localRep p)).1
    | ell E => exact (MatRep.isDR_iff _).mpr (E.cof_isPotST p)
  | succ n ih =>
    change ((Y.obj n).twist.localRep p).IsDR
    rw [Coeff.localRep_twist]
    exact ih.tateTwist

section
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] (A : LocalRep p ι)

def coords : DR (base p) A.V →ₗ[ℚ_[p]] (ι → BDR p) where
  toFun x := Periods.col p x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma basis_at_p (ha : A.IsDR) (x : ι → DR (base p) A.V)
    (hx : (A.columns .dr (base p) x).det ≠ 0) :
    ∃ b : Basis ι ℚ_[p] (DR (base p) A.V), ⇑b = x := by
  have hi : LinearIndependent ℚ_[p] x :=
    .of_comp (coords A) ((Matrix.linearIndependent_cols_of_det_ne_zero hx).restrict_scalars
      (by simpa [Algebra.smul_def] using (algebraMap ℚ_[p] (BDR p)).injective))
  have hd : finrank ℚ_[p] (DR (base p) A.V) = Fintype.card ι :=
    ha.adm.finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℚ_[p])
  exact ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank' x hi hd.symm⟩

lemma column_at_p (x : ι → BDR p)
    (hx : ∀ g : Gp p, (A.act g).map (algebraMap _ (BDR p)) *ᵥ (g • x) = x) :
    ∃ u : DR (base p) A.V, Periods.col p u.val = x := by
  obtain ⟨y, rfl⟩ := Periods.col_surjective x
  exact ⟨⟨y, (A.mem_DR_iff (base p) _).mpr hx⟩, rfl⟩

lemma tato (g : Gp p) : g • BDR.t p =
    algebraMap ℤ_[p] (BDR p) (cyc ℚ_[p] p g).val * BDR.t p := by
  rw [BDR.smul_t, Algebra.smul_def]

lemma column_up (x : ι → BDR p)
    (hx : ∀ g : Gp p, (A.act g).map (algebraMap _ (BDR p)) *ᵥ (g • x) = x) :
    ∃ u : DR (base p) A.tateTwist.V, Periods.col p u.val = (BDR.t p)⁻¹ • x := by
  apply column_at_p
  intro g
  have hx' : g • ((BDR.t p)⁻¹ • x) = (g • BDR.t p)⁻¹ • (g • x) :=
    funext fun i => by simp [smul_mul']
  rw [hx', tato, MatRep.tateTwist_act, Matrix.map_smul' _ _ _ (map_mul _), Matrix.smul_mulVec,
    Matrix.mulVec_smul, hx, smul_smul, mul_inv, ←mul_assoc, mul_inv_cancel₀, one_mul]
  exact ((cyc ℚ_[p] p g).isUnit.map _).ne_zero

end

lemma bar_framePeriod : conj framePeriod = -framePeriod := by simp [framePeriod, map_ofNat]

lemma tate_c (T : LocalFrame tate 0) :
    T.bc.col () () = framePeriod⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv₀]
  have h : T.bc.det * framePeriod ^ 1 = 1 := T.bc_norm
  have : Unique tate.coeff.ι := inferInstanceAs (Unique Unit)
  rw [Matrix.det_unique, pow_one] at h
  exact h
  exact framePeriod_ne

lemma tate_p (T : LocalFrame tate 0) (p : Nat.Primes) :
    T.cp p () () = (BDR.t p)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv₀]
  have h := T.bp_norm p
  have : Unique tate.coeff.ι := inferInstanceAs (Unique Unit)
  rw [Matrix.det_unique, show tate.w 0 = 1 from rfl, pow_one] at h
  exact h
  exact BDR.t_ne_zero p

variable {Y : SampleSeed} {n : ℕ}

/-- Construct a frame by giving columns and checking normalization. -/
lemma frame (f : ∀ p : Nat.Primes, Y.coeff.ι → DR (base p) ((Y.obj n).localRep p).V)
    (hn : ∀ p, (((Y.obj n).localRep p).columns .dr (base p) (f p)).det *
      (BDR.t p) ^ (Y.w n) = Y.turnP p)
    (z : Matrix Y.coeff.ι Y.coeff.ι ℂ)
    (hr : ∀ i, (Y.obj n).conj.castInt ℂ *ᵥ z.col i = fun j => conj (z.col i j))
    (hz : z.det * framePeriod ^ (Y.w n) = Y.turnC) :
    ∃ X : LocalFrame Y n, X.bc = z ∧ ∀ p, ⇑(X.bp p) = f p := by
  choose b hb using fun p => basis_at_p _ (dr Y n p) (f p)
    (left_ne_zero_of_mul (by rw [hn]; exact turnP_ne Y p))
  exact ⟨⟨b, z, fun p => by erw [hb p, hn p], hr, hz⟩, rfl, hb⟩

lemma scale {ι R : Type} [Fintype ι] [DecidableEq ι] [Field R]
    {A : Matrix ι ι R} {t d : R} {a : ℕ} (h : A.det * t ^ a = d) (ht : t ≠ 0) :
    (t⁻¹ • A).det * t ^ (a + Fintype.card ι) = d := by
  rw [Matrix.det_smul, inv_pow, pow_add, mul_assoc, ← mul_assoc A.det,
    h, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ ht), mul_one]

lemma up (X : LocalFrame Y n)
    (hw : Y.w (n+1) = Y.w n + Fintype.card Y.coeff.ι) :
    ∃ X', Rises X X' := by
  have he (p : Nat.Primes) (i : Y.coeff.ι) :
      ∃ u : DR (base p) ((Y.obj (n+1)).localRep p).V,
        Periods.col p u.val = (BDR.t p)⁻¹ • X.cp p i := by
    erw [Coeff.localRep_twist (Y.obj n)]
    exact column_up _ _ (((Y.obj n).localRep p).act_col (base p) (X.bp p i))
  choose f hf using he
  refine (frame f ?_ (framePeriod⁻¹ • X.bc) ?_ ?_).imp ?_
  · intro p
    have heq : ((Y.obj (n+1)).localRep p).columns .dr (base p) (f p) =
        (BDR.t p)⁻¹ • ((Y.obj n).localRep p).columns .dr (base p) (X.bp p) :=
      Matrix.ext_col (hf p)
    rw [heq, hw]
    exact scale (X.bp_norm p) (BDR.t_ne_zero p)
  · intro i
    change (-(Y.obj n).conj).castInt ℂ *ᵥ (framePeriod⁻¹ • X.bc.col i) = _
    rw [Matrix.castInt_neg, Matrix.neg_mulVec, Matrix.mulVec_smul, X.bc_real]
    funext j
    change -(framePeriod⁻¹ * conj (X.bc.col i j)) = conj (framePeriod⁻¹ * X.bc.col i j)
    rw [map_mul, map_inv₀, bar_framePeriod, inv_neg, neg_mul]
  · rw [hw]
    exact scale X.bc_norm framePeriod_ne
  · rintro X' ⟨hc, hp⟩
    refine ⟨hc, fun p i => ?_⟩
    rw [LocalFrame.cp, hp]
    exact hf p i

private lemma line (Y : SampleSeed) [Unique Y.coeff.ι] (hw : Y.w 0 = 1)
    (hp : ∀ p : Nat.Primes, ∃ u : DR (base p) ((Y.obj 0).localRep p).V,
      Periods.col p u.val = fun _ => Y.turnP p / BDR.t p)
    (hc : (Y.obj 0).conj.castInt ℂ *ᵥ (fun _ => Y.turnC / framePeriod) =
      fun _ => conj (Y.turnC / framePeriod)) :
    Nonempty (LocalFrame Y 0) := by
  choose f hf using hp
  refine (frame (fun p _ => f p) ?_ (Matrix.of fun _ _ => Y.turnC / framePeriod)
    (fun _ => hc) ?_).nonempty
  · intro p
    rw [Matrix.det_unique, hw, pow_one]
    change Periods.col p (f p).val default * _ = _
    rw [hf, div_mul_cancel₀ _ (BDR.t_ne_zero p)]
  · rw [Matrix.det_unique, hw, pow_one]
    exact div_mul_cancel₀ _ framePeriod_ne

lemma exists_tate : Nonempty (LocalFrame tate 0) := by
  have : Unique tate.coeff.ι := inferInstanceAs (Unique Unit)
  apply line tate rfl
  · intro p
    simp only [turnP, one_div]
    exact Rose.tate_frame p
  · change (-1 : Matrix Unit Unit ℤ).castInt ℂ *ᵥ _ = _
    rw [Matrix.castInt_neg, Matrix.castInt_one, Matrix.neg_mulVec, Matrix.one_mulVec]
    funext j
    simp [turnC, bar_framePeriod]

lemma exists_rose : Nonempty (LocalFrame rose 0) := by
  have : Unique rose.coeff.ι := inferInstanceAs (Unique Unit)
  apply line rose rfl Rose.exists_u
  have h : (rose.obj 0).conj = 1 := Rose.Y_conj
  rw [h, Matrix.castInt_one, Matrix.one_mulVec]
  simp [turnC, bar_framePeriod, neg_div, div_neg]

lemma col_map {p : Nat.Primes} {A B : Coeff} (f : A ⟶ B)
    (x : DR (base p) (A.localRep p).V) :
    Periods.col p (DR.map (base p) (f.localV p) x).val =
      f.matrix.castInt (BDR p) *ᵥ Periods.col p x.val := by
  refine ((f.isEquivariant.atPrime p p).col_map (K := base p) (k := .dr) x).trans ?_
  have : (f.matrix.castInt ℤ_[p]).map (algebraMap _ (BDR p)) = f.matrix.castInt (BDR p) :=
    Matrix.ext fun i j => map_intCast (algebraMap ℤ_[p] (BDR p)) (f.matrix i j)
  rw [this]

open GS.Gm

/-- Tate calibration input. -/
def TMinus : Prop := ∀ p : Nat.Primes, ∀ x : DR (base p) ((GS.Gm ℚ).cof.localRep p).V,
  Periods.col p x.val = (fun i => (BDR.t p)⁻¹ * (cofGen i : BDR p)) →
    (GS.Gm ℚ).cofLieChart p (Tangent.mk _ _ x) =
      (GS.Gm ℚ).lieExtend ℚ_[p] ((dlog ℚ).symm (-1))

lemma base_tate (h : TMinus) (T : LocalFrame tate 0) : Nonempty (FrameTate T) := by
  let b := (Basis.singleton Unit ℚ).map ((LinearEquiv.neg ℚ).trans (dlog ℚ).symm)
  have e : b () = (dlog ℚ).symm (-1) := by rw [Basis.map_apply, Basis.singleton_apply]; rfl
  refine ⟨⟨b, ?_, fun p => ?_⟩⟩
  · apply (dlog ℂ).injective
    rw [dlog_cofIso, tate_c, e, dlog_lieExtend, LinearEquiv.apply_symm_apply,
      show 2 * Real.pi * Complex.I = -framePeriod by rw [framePeriod, neg_neg],
      mul_neg, inv_mul_cancel₀ framePeriod_ne, map_neg, map_one]
  · rw [e]
    apply h
    rw [col_map, cofIso_hom_mulVec_cast]
    change (T.cp p () ()) • _ = _
    rw [tate_p]
    rfl

lemma pack (h : TMinus) (card : ∀ E : EC ℚ, Fintype.card E.cof.ι = 2)
    (elliptic : ∀ T : LocalFrame tate 0, ∀ E : EC ℚ,
      ∃ X : LocalFrame (ell E) 0, Nonempty (FrameEll T X)) :
    Nonempty FramePack := by
  have hw (Y : SampleSeed) (n : ℕ) : Y.w (n+1) = Y.w n + Fintype.card Y.coeff.ι := by
    cases Y with
    | tate | rose => rfl
    | ell E => change 2*(n+1)+1 = 2*n+1 + Fintype.card E.cof.ι; rw [card]; omega
  obtain ⟨T⟩ := exists_tate
  obtain ⟨R⟩ := exists_rose
  choose t ht using elliptic T
  choose s hs using fun Y n (X : LocalFrame Y n) => up X (hw Y n)
  let b : ∀ Y, LocalFrame Y 0
    | .tate => T
    | .rose => R
    | .ell E => t E
  let f (Y : SampleSeed) (n : ℕ) : LocalFrame Y n := Nat.rec (b Y) (s Y) n
  exact ⟨⟨f, fun Y n => hs Y n (f Y n), Classical.choice (base_tate h T),
    fun E => Classical.choice (ht E)⟩⟩

end FrameProof
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

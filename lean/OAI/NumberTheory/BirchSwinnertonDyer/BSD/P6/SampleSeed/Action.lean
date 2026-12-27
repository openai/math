module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Class
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Iso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common P4 Hodge CategoryTheory Module
open scoped _root_.Matrix

section Weights

variable (Y : SampleSeed) (n : ℕ)

/-- Period coordinates of a column of `bp`. -/
abbrev cp (p : Nat.Primes) (i : Y.coeff.ι) : Y.coeff.ι → BDR p :=
  Periods.col p (Y.bp n p i).val

lemma bc_zero_twist (i : Y.coeff.ι) :
    (Y.bc n).col i = (framePeriod ^ n)⁻¹ • (Y.bc 0).col i := by
  induction n with
  | zero => rw [pow_zero, inv_one, one_smul]
  | succ n ih =>
    rw [pow_succ, mul_inv_rev, mul_smul, ← ih]
    exact congrArg (fun m => m.col i) (frames.ord Y n).ord_c

lemma cp_zero_twist (p : Nat.Primes) (i : Y.coeff.ι) :
    Y.cp n p i = (BDR.t p ^ n)⁻¹ • Y.cp 0 p i := by
  induction n with
  | zero => rw [pow_zero, inv_one, one_smul]
  | succ n ih =>
    rw [pow_succ, mul_inv_rev, mul_smul, ← ih]
    exact (frames.ord Y n).ord_p p i

lemma bc_tate : (tate.bc n).col () () = (framePeriod ^ (n+1))⁻¹ := by
  have : Unique tate.coeff.ι := inferInstanceAs (Unique Unit)
  rw [← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ framePeriod_ne)]
  have h := (frames.atSeed tate n).bc_norm
  rw [Matrix.det_unique] at h
  exact h

lemma cp_tate (p : Nat.Primes) :
    tate.cp n p () () = (BDR.t p ^ (n+1))⁻¹ := by
  have : Unique tate.coeff.ι := inferInstanceAs (Unique Unit)
  rw [← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ (BDR.t_ne_zero p))]
  have h := tate.bp_norm n p
  rw [Matrix.det_unique] at h
  exact h

/-- The tensor identification. Index `n` here means we add
`n+1` twists to the base coefficient. -/
def turn : (Y.obj 0).tensor (tate.obj n) ≅ Y.obj (n+1) :=
  Coeff.permIso (Equiv.prodPUnit _).symm (by
    intro p g i j
    rw [Coeff.tensor_act, Matrix.kroneckerMap_apply]
    change ((Y.coeff.shift (n+1)).act p g) i j = (Y.coeff.act p g) i j *
      ((Coeff.tate.shift n).act p g) () ()
    rw [Coeff.shift_act, Coeff.shift_act, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, Coeff.tate_act_apply, pow_succ, mul_comm])

private lemma turn_grid {R : Type} [CommRing R]
    (x : Y.coeff.ι → R) (y : Unit → R) :
    (Y.turn n).hom.matrix.castInt R *ᵥ grid x y = y () • x := by
  rw [turn, Coeff.permIso_hom_matrix]
  change ((MIso.perm _ _).map (Int.castRingHom R)).val *ᵥ _ = _
  rw [MIso.map_perm, MIso.val_perm]
  funext i
  exact (congrFun (Matrix.one_mulVec (grid x y)) (i, ())).trans (mul_comm _ _)

lemma turn_c (i : Y.coeff.ι) :
    (Y.turn n).hom.matrix.castInt ℂ *ᵥ grid ((Y.bc 0).col i) ((tate.bc n).col ()) =
      (Y.bc (n+1)).col i := by
  rw [turn_grid, bc_tate, bc_zero_twist Y (n+1)]

lemma turn_p (p : Nat.Primes) (i : Y.coeff.ι) :
    (Y.turn n).hom.matrix.castInt (BDR p) *ᵥ grid (Y.cp 0 p i) (tate.cp n p ()) =
      Y.cp (n+1) p i := by
  rw [turn_grid, cp_tate, cp_zero_twist Y (n+1)]

lemma turn_inv_p (p : Nat.Primes) (i : Y.coeff.ι) :
    (Y.turn n).inv.matrix.castInt (BDR p) *ᵥ Y.cp (n+1) p i =
      grid (Y.cp 0 p i) (tate.cp n p ()) := by
  rw [← turn_p, Matrix.mulVec_mulVec, ← Matrix.castInt_mul, Coeff.iso_inv_mul_hom,
    Matrix.castInt_one, Matrix.one_mulVec]
  rfl

end Weights

section Polarization

variable (E : EC ℚ) (n : ℕ)

/-- The column order `(u,v)`. -/
abbrev idx : Fin 2 ≃ (ell E).coeff.ι := (frames.ellBase E).e

private lemma tensor_ell_act (p : Nat.Primes) (g : GalAbs ℚ) :
    (((ell E).obj 0).tensor ((ell E).obj n)).act p g =
      ((E.cof.tensor E.cof).shift n).act p g := by
  change ((E.cof.tensor (E.cof.shift n)).act p) g = _
  rw [Coeff.tensor_act, Coeff.shift_act, Matrix.kronecker_smul, Coeff.shift_act, Coeff.tensor_act]

/-- Polarization between the elliptic object and its n-th twist. -/
def cross : ((ell E).obj 0).tensor ((ell E).obj n) ⟶ tate.obj n :=
  ⟨(frames.ellBase E).pair.matrix, fun p g => by
    rw [tensor_ell_act]
    exact (frames.ellBase E).pair.isEquivariant.shift n p g⟩

def cocross : tate.obj n ⟶ ((ell E).obj 0).tensor ((ell E).obj n) :=
  ⟨(frames.ellBase E).copair.matrix, fun p g => by
    rw [tensor_ell_act]
    exact (frames.ellBase E).copair.isEquivariant.shift n p g⟩

private lemma grid_smul {R ι : Type} [CommRing R] (x y : ι → R) (s : R) :
    grid x (s • y) = s • grid x y :=
  funext fun _ => mul_left_comm _ _ _

lemma cross_c : (cross E n).matrix.castInt ℂ *ᵥ
      grid (((ell E).bc 0).col (idx E 0)) (((ell E).bc n).col (idx E 1)) =
      (tate.bc n).col () := by
  rw [bc_zero_twist _ n, bc_zero_twist tate n, grid_smul, Matrix.mulVec_smul]
  exact congrArg (_ • ·) (frames.ellBase E).pair_c

lemma cross_c_zero : (cross E n).matrix.castInt ℂ *ᵥ
      grid (((ell E).bc 0).col (idx E 1)) (((ell E).bc n).col (idx E 1)) = 0 := by
  rw [bc_zero_twist _ n, grid_smul, Matrix.mulVec_smul]
  exact (congrArg (_ • ·) (frames.ellBase E).pair_c_zero).trans (smul_zero _)

lemma cross_p (p : Nat.Primes) : (cross E n).matrix.castInt (BDR p) *ᵥ
      grid ((ell E).cp 0 p (idx E 0)) ((ell E).cp n p (idx E 1)) =
      tate.cp n p () := by
  rw [cp_zero_twist _ n, cp_zero_twist tate n, grid_smul, Matrix.mulVec_smul]
  exact congrArg (_ • ·) ((frames.ellBase E).pair_p p)

lemma cross_p_zero (p : Nat.Primes) : (cross E n).matrix.castInt (BDR p) *ᵥ
      grid ((ell E).cp 0 p (idx E 1)) ((ell E).cp n p (idx E 1)) = 0 := by
  rw [cp_zero_twist _ n, grid_smul, Matrix.mulVec_smul]
  exact (congrArg (_ • ·) ((frames.ellBase E).pair_p_zero p)).trans (smul_zero _)

lemma cocross_p (p : Nat.Primes) :
    (cocross E n).matrix.castInt (BDR p) *ᵥ tate.cp n p () =
      grid ((ell E).cp 0 p (idx E 0)) ((ell E).cp n p (idx E 1)) +
        grid (Periods.col p (-(ell E).bp 0 p (idx E 1)).val) ((ell E).cp n p (idx E 0)) := by
  rw [cp_zero_twist tate n, cp_zero_twist _ n, cp_zero_twist _ n, Matrix.mulVec_smul,
    grid_smul, grid_smul, ← smul_add]
  exact congrArg (_ • ·) ((frames.ellBase E).copair_p p)

end Polarization

section Flag

/-! The v column spans the step of filtration. -/

private lemma flag_shift (Y : SampleSeed) (n : ℕ) (p : Nat.Primes) (i : Y.coeff.ι) :
    Y.bp n p i ∈ DR.fil (base p) _ (-n) ↔ Tangent.mk (base p) _ (Y.bp 0 p i) = 0 := by
  rw [Tangent.mk_eq_zero]
  have h (m : ℕ) (k : ℤ) : Y.bp m p i ∈ DR.fil (base p) _ k ↔
      ∀ j, Y.cp m p i j ∈ BDR.fil p k :=
    Periods.mem_fil_iff_col k _
  rw [h, h, cp_zero_twist Y n]
  refine forall_congr' (fun j => ?_)
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv, ← zpow_natCast,
    BDR.div_t_mem_fil_iff, neg_add_cancel]

private lemma mem_two {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]
    (b : Basis ι k V) (e : Fin 2 ≃ ι) (W : Submodule k V)
    (hu : b (e 0) ∉ W) (hv : b (e 1) ∈ W) (x : V) :
    x ∈ W ↔ b.coord (e 0) x = 0 := by
  nth_rw 1 [← b.sum_repr x, ← e.sum_comp]
  rw [Fin.sum_univ_two, W.add_mem_iff_left (W.smul_mem _ hv), Basis.coord_apply]
  constructor
  · intro hx
    by_contra h
    exact hu ((W.smul_mem_iff h).mp hx)
  · intro h
    rw [h, zero_smul]
    exact W.zero_mem

lemma flag_iff (E : EC ℚ) (n : ℕ) (p : Nat.Primes)
    (x : DR (base p) (((ell E).obj n).localRep p).V) :
    x ∈ DR.fil (base p) _ (-n) ↔ ((ell E).bp n p).coord (idx E 0) x = 0 := by
  apply mem_two
  · rw [flag_shift]
    intro h
    apply (frames.ellBase E).gen.ne_zero ()
    apply E.lieExtend_injective ℚ_[p]
    rw [map_zero (E.lieExtend _)]
    refine ((frames.ellBase E).project_p p).symm.trans ?_
    exact (congrArg (E.cofLieChart p) h).trans (map_zero _)
  · rw [flag_shift]
    apply (E.cofLieChart p).injective
    exact ((frames.ellBase E).project_p_zero p).trans (map_zero _).symm

end Flag

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

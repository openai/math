module
public import OAI.NumberTheory.BSD.C10.Pair.Joint
public import OAI.NumberTheory.BSD.C10.Pair.Fusion
public import OAI.NumberTheory.BSD.C10.DSL.Elimination
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Quaternion.Det
import OAI.NumberTheory.BSD.C09.Spread.Test
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open QHerm C09 HeckeWeil.AR ShaFiniteness Stage Transport Function
open scoped Quaternion Matrix

variable [EliminationLaws] (e : Engine) [e.Good] [e.N.CenterBasic]

namespace Attach

omit [EliminationLaws] in
private theorem mixedV (N : Numerics) [N.CenterBasic]
    {p : Pack palette} {ι : Type} [Fintype ι] (ε : ι ≃ p.Vert)
    (he : IsEmpty p.aux.ix) (D : QHerm p.Row) :
    N.mixedV p.bg D = N.V (p.bg.sub ε) (D.submatrix (index ε)) := by
  rw [N.mixedV_empty, ← N.V_reindex _ _ ε]
  rfl

variable (g h : OrdGroup) (p : PConfig) (i : g.supp ↪ p.A) (j : h.supp ↪ p.A)

omit [EliminationLaws] in
private theorem oneEmpty : IsEmpty (pack g).aux.ix := inferInstanceAs (IsEmpty Empty)

omit [EliminationLaws] in
private theorem twoEmpty : IsEmpty (both g h).aux.ix := inferInstanceAs (IsEmpty (Empty ⊕ Empty))

theorem sec_add :
    (e.sec (add g p.cfg i)).lim.vol =
      (e.sec p.cfg).lim.vol * e.N.V g.bg (remainder g (p.floor.submatrix i)) := by
  rw [e.sec_elim p (via g i), mixedV _ (vert g) (oneEmpty g), bg, via_res]

def residual :=
  block (remainder g (p.floor.submatrix i)) (coupling g h (p.floor.off i j))
    (remainder h (p.floor.submatrix j))

theorem sec_both :
    (e.sec (add h (add g p.cfg i) j)).lim.vol =
      (e.sec p.cfg).lim.vol * e.N.V (g.bg.join h.bg) (residual g h p i j) := by
  rw [e.sec_elim p (joint g h i j), mixedV _ (bothVert g h) (twoEmpty g h), bothBg,
    joint_res]
  rfl

variable (x : Exit (pack g)) (v : g.I)

theorem ker_via (hv : ∀ w, w = v) :
    len (e.exit (via g (C := p.cfg) i) x).lim.ker =
      (e.sec p.cfg).lim.vol * e.N.V g.bg (remainder g (p.floor.submatrix i) -
        .spike v ((x.ord (vert g v)).len / e.a)) := by
  rw [e.ker_ord_one p (via g i) x (vert g v) ?_ (oneEmpty g),
    ← e.N.V_reindex _ _ (vert g), bg, submatrix_sub,
    submatrix_spike _ _ (vert g).injective, ← via_res g (C := p.cfg)]
  · rfl
  · exact (vert g).surjective.forall.mpr fun _ => congrArg (vert g) (hv _)

theorem len_inf_gate (hv : ∀ w, w = v) :
    len ((gate h e (add g p.cfg i) j).lim.range ⊓ e.pull (via g i) x ⊥) =
      (e.sec p.cfg).lim.vol * e.N.V (g.bg.join h.bg) (residual g h p i j -
        .spike (.inl v) ((x.ord (vert g v)).len / e.a)) := by
  have s := (via g (C := p.cfg) i).square_addOrd (list h) (fun _ => j)
  refine (e.len_range_inf_pull_bot s.flip x).trans ?_
  refine (e.ker_ord_elim p (joint g h i j) _ ((pack g).inl (pack h))
    (((via g (C := p.cfg) i).composite_trans
      (via h (C := add g p.cfg i) j)).left.symm.trans s.rest)
    x (vert g v) ((vert g).surjective.forall.mpr fun _ => congrArg (vert g) (hv _))
    (oneEmpty g)).trans ?_
  rw [mixedV _ (bothVert g h) (twoEmpty g h), bothBg, submatrix_sub, joint_res]
  rw [show Sum.inl (((pack g).inl (pack h)).vert (vert g v)) =
        index (bothVert g h) (.inl v) from rfl,
      submatrix_spike _ _ (index (bothVert g h)).injective]
  rfl

end Attach

open Attach

omit [EliminationLaws] in
section

private theorem spike_unit (r : ℝ) : spike () r = scalar r := by
  rw [spike_eq, scalar_eq_diagonal]
  congr 1
private theorem spike_block {ι : Type} (r : ℝ) :
    spike (.inl ()) r = block (scalar r) 0 (0 : QHerm ι) := by
  classical
  rw [spike_eq, scalar_eq_diagonal, ← diagonal_zero, block_diagonal]
  congr 1
  funext i
  cases i with
  | inl _ => exact Pi.single_eq_same ..
  | inr _ => exact Pi.single_eq_of_ne (by simp) _

private theorem sub_scalar (r s : ℝ) : scalar r - scalar s = scalar (r-s) := by
  ext _ _ : 2; simp

private theorem v_scalar (N : Numerics) [N.CenterBasic] (r : ℝ) :
    N.V 0 (scalar r) = max 0 (N.a * r) := by
  rw [scalar_eq_diagonal, N.V_zero_diagonal, Fintype.prod_unique]

end

omit [EliminationLaws] [e.Good] [e.N.CenterBasic] in
theorem apos : 0 < (e.a : ℝ) := Nat.cast_pos.mpr e.N.pos

variable {I : Idx}

omit [EliminationLaws] in
private theorem perm_empty : IsEmpty (pack I).Vert := ⟨fun v => Empty.elim v.1⟩

namespace Show

theorem vol_old (s : Show I) {S : QHerm I} (hv : s.j.cov = cov S) (hS : S.PD) :
    (e.sec s.old.cfg).lim.vol = (e.sec s.q.cfg).lim.vol * S.det^e.a := by
  rw [e.sec_aux s.old s.perm perm_empty (by rw [s.res hv hS]; exact hS.inv),
    s.res hv hS, det_inv, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hS.det_pos.ne'),
    mul_one]

variable [FormulaLaws] (s : Show two) (n : ℕ) {S : QHerm Bool}

theorem T_lump (hv : s.j.cov = cov S) :
    len (s.T (lump e n)) = (e.sec s.q.cfg).lim.vol * fixedVol e.N n := by
  rw [T_eq, lump, len_eval]
  refine (sec_add e (merged e.N n) s.q s.left).trans ?_
  rw [remainder_merged, (s.shape hv).low]
  rfl

theorem oldT_lump (hv : s.j.cov = cov S) (hS : S.PD) :
    len (s.oldT (lump e n)) = (e.sec s.old.cfg).lim.vol * freeVol e.N n S := by
  rw [oldT, lump, len_eval]
  refine (sec_add e (merged e.N n) s.old s.left).trans ?_
  rw [remainder_merged, s.old_floor, (s.shape hv).minus_low hS]
  rfl

theorem corner_lump {η : ℝ} (hη : η ∈ Set.Ioc 0 2)
    (hv : s.j.cov = cov (cornerS η)) :
    len (s.K (lump e n) η) = 0 := by
  have hi := e.exit_critical s.old s.perm (cost e two η) perm_empty (by
    rw [s.res hv (pd_one.smul (inv_pos.mpr hη.1)), corner_inv hη.1,
      show (cost e two η).aux = _ from funext (cost_aux hη)]
    exact (diagonal_const (ι := Bool) η).symm)
  exact s.K_zero _ _ (by rw [Obj.Hom.ker_eq_bot.mpr hi.1, Obj.Cut.len_bot])

end Show

/-- Extra query on a realization. -/
structure Probe (S : QHerm I) (x : QCol I) (r : ℝ) extends Show I where
  room : Room S
  hv : j.cov = cov S
  hr : 0 < r
  d : ℝ
  hd : 0 < d
  pin : Unit ↪ q.A
  link : Coupled q.floor toShow.left toShow.right pin x
  scalar_eq : scalar d - q.floor.submatrix pin = scalar (r / e.a)

namespace Probe
variable {e} {S : QHerm I} {x : QCol I} {r : ℝ} (p : Probe e S x r)

abbrev g := query p.d
abbrev ask := via p.g (C := p.q.cfg) p.pin
abbrev askOld := via p.g (C := p.old.cfg) p.pin
abbrev ticket (l : NNReal) : Exit (Attach.pack p.g) := Shot.unit.exit p.d (.front l)

omit [EliminationLaws] [e.Good] [e.N.CenterBasic] in
theorem ticket_len (l : NNReal) : ((p.ticket l).ord (vert p.g ())).len = l := rfl

omit [EliminationLaws] [e.Good] [e.N.CenterBasic] in
private theorem remainder_old (l : ℝ) :
    (show QHerm Unit from remainder p.g (p.old.floor.submatrix p.pin)) - scalar (l / e.a) =
    scalar ((S⁻¹).eval x - (l-r) / e.a) := by
  rw [remainder_query p.hd, p.old_floor,
    (p.shape p.hv).minus_diag p.room.pd p.link, sub_sub_eq_add_sub]
  rw [add_sub_right_comm, p.scalar_eq, add_comm, ← sub_sub_eq_add_sub,
    sub_scalar, sub_scalar, sub_div]

open scoped Matrix.Norms.Frobenius

theorem coarse_zero (l : NNReal) (hl : r + e.a * ‖x‖^2 ≤ l) :
    len (e.exit p.askOld (p.ticket l)).lim.ker = 0 := by
  rw [ker_via e p.g p.old p.pin (p.ticket l) () (fun _ => rfl), ticket_len,
    spike_unit, remainder_old, show p.g.bg = (0 : WGraph Unit) from rfl,
    v_scalar, max_eq_left, mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (apos e).le
    (sub_nonpos.mpr ((p.room.eval_inv x).trans
      ((le_div_iff₀' (apos e)).mpr (le_sub_iff_add_le'.mpr hl))))

section Two
variable {S : QHerm Bool} {x : QCol Bool} (p : Probe (I := two) e S x r)
variable [FormulaLaws] (n : ℕ)

theorem len_probe :
    len ((lump e n).eval (p.newBase.hom.trans p.ask.toHom)).lim =
      r * len (p.T (lump e n)) := by
  rw [Show.T_lump _ _ _ p.hv, lump, len_eval]
  refine (sec_both e p.g (merged e.N n) p.q p.pin p.left).trans ?_
  rw [Attach.residual, coupling_merged, remainder_merged, remainder_query p.hd,
    p.scalar_eq, (p.shape p.hv).low, p.link.low, Matrix.mul_zero,
    Matrix.conjTranspose_zero, neg_zero, e.N.V_join, show p.g.bg = (0 : WGraph Unit) from rfl,
    v_scalar,
    mul_div_cancel₀ _ (apos e).ne', max_eq_right p.hr.le, mul_left_comm]
  rfl

theorem short_probe (l : NNReal) (hl : ↑l = r + (targetForm e.a S).eval x) :
    len (((lump e n).eval (p.oldBase.trans p.askOld.toHom)).lim ⊓
      e.pull p.askOld (p.ticket l) ⊥) =
      (e.sec p.old.cfg).lim.vol * shortVol e.N n S x := by
  rw [eval_lump, External.Hom.range_lim]
  refine (len_inf_gate e p.g (merged e.N n)
    p.old p.pin p.left (p.ticket l) () (fun _ => rfl)).trans ?_
  rw [Attach.residual, coupling_merged, remainder_merged, ticket_len, spike_block,
    ← block_sub, sub_zero, sub_zero, remainder_old, hl]
  rw [add_sub_cancel_left, targetForm, eval_smul, mul_div_cancel_left₀ _ (apos e).ne',
    p.old_floor, (p.shape p.hv).minus_low p.room.pd,
    (p.shape p.hv).minus_cross p.room.pd p.link,
    Matrix.mul_neg, Matrix.conjTranspose_neg, neg_neg]
  rfl

end Two

end Probe
end OAI.NumberTheory.BSD.C10.Pair

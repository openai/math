module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Amount
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.API

/-! Jacobian law for long volume. Unitaries are clear; for diagonal
scores use convexity from Price. Compare the given diagram with
columns at the origin: each comes from the other by a fixed
column operation of bounded price. Thus after affine correction
the convex function on the line is bounded above and hence constant. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Flat H H.Row Filter Topology
open scoped Classical

open scoped _root_.Matrix Kronecker
variable {I J K L A B C D : Type} {lam : ℝ}
variable {s : Finset Base} {p q : Base}
variable {R : Rack I} {S : Rack J}

open Long
variable [Fintype A] [Fintype B] [Fintype I]
variable [DecidableEq A] [DecidableEq B]
variable {X : Matrix A I ℂ}

namespace Long

def boost (v : A → ℝ) : Matrix A A ℂ :=
  Matrix.diagonal (fun a => (Real.exp (v a) : ℂ))

omit [Fintype A] in
@[simp] theorem boost_zero : boost (0 : A → ℝ) = 1 := by
  ext i j
  simp [boost,Matrix.diagonal_apply,Matrix.one_apply]

theorem full_boost (v : A → ℝ) : Full (boost v) := by
  refine Full.iff.mpr ⟨boost (-v),?_⟩
  rw [boost,boost,Matrix.diagonal_mul_diagonal,← boost_zero,boost]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  simp

theorem bbox (f : ℝ → ℝ) (c : ℝ) (h : ∀ t, f t ≤ c)
    (mid : ∀ t u, f ((t+u)/2) ≤ (f t + f u)/2) :
    f 1 = f 0 := by
  have hb : BddAbove (Set.range f) := ⟨c,by rintro _ ⟨t,rfl⟩; exact h t⟩
  have e t : f t = ⨆ x, f x := by
    refine le_antisymm (le_ciSup hb t) ?_
    have hi : (⨆ x, f x) ≤ (f t + (⨆ x, f x))/2 := by
      apply ciSup_le
      intro x
      have hm := mid t (2*x-t)
      rw [show (t+(2*x-t))/2=x by ring] at hm
      linarith [le_ciSup hb (2*x-t)]
    linarith
  exact (e _).trans (e _).symm

end Long
namespace Price.Sharp

variable {P : Price Base lam} (hp : P.Sharp) (d : Bool)

include hp

theorem boost_wire (q) (v : A → ℝ) :
    P ((Rack.leg 0 A).tensor (boost v) q) =
      lse (dist q 0 + lam/2) (fun i => ↑(lam * v i)) := by
  rw [Rack.tensor,Rack.leg,Rack.pad_full]
  rw [P.stack (Ten.isStack_points _ (fun i => (Real.exp (v i) : ℂ))
    (s:={q,0}) (Finset.insert_nonempty ..)
    (Box.On.prod (Format.leg_on (by simp) _) (Format.leg_on (by simp) _))
    (fun i => (i,i)) ?_ ?_ ?_), hp.width_pair]
  · congr 1
    funext i
    rw [P.scalar,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,fee_exp]
  · intro p hp i j e
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    exacts [e.1 rfl,e.2 rfl]
  · intro i
    exact Matrix.diagonal_apply_eq _ _
  · rintro ⟨i,j⟩ h
    exact Matrix.diagonal_apply_ne _ (show i ≠ j by rintro rfl; exact h ⟨i,rfl⟩)

theorem mass_boost_wire (v : A → ℝ) :
    P.mass d (.leg 0 A) (boost v) = ∑ i, lam * v i := by
  apply (hp.expansion d 0 _ (full_boost v)).unique
  apply (Expansion.lse_const (tariff_top lam) (fun i => lam * v i)).congr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with h hh
  rw [hp.boost_wire, dist_comm, Width.hub_dist_zero,abs_of_nonneg hh]
  rfl

omit hp [Fintype I] in
theorem probe_boost_convex (P : Price Base lam) (R : Rack I) (v : A → ℝ)
    (X : Matrix A I ℂ) (h) :
    ConvexOn ℝ Set.univ (fun t : ℝ => P.probe d 0 R (boost (t • v)*X) h) := by
  apply ConvexOn.sub _ (concaveOn_const _ convex_univ)
  let b := (Box.leg (hub d h 0) A).prod R.box
  let x (a : b.I) := R.pad X a.1 a.2
  have e (t : ℝ) :
      R.tensor (boost (t • v)*X) (hub d h 0) =
      b.tensor (fun a => (Real.exp (t * v a.1) : ℂ) * x a) := by
    apply congrArg b.tensor
    funext ⟨i,a⟩
    by_cases ha : a ∈ Set.range R.code
    · obtain ⟨_,rfl⟩ := ha
      simp [x,boost]
    · simp [x,R.pad_of_not _ _ ha]
  simp_rw [e]
  apply P.convex_score
  exact Format.Local.asep (p:=hub d h 0) (fun _ _ e => congrArg v (e.1 rfl))

theorem mass_boost_mid (R : Rack I) (v : A → ℝ)
    (hx : Full X) (t u : ℝ) :
    P.mass d R (boost (((t+u)/2) • v)*X) ≤
    (P.mass d R (boost (t • v)*X)+P.mass d R (boost (u • v)*X))/2 := by
  unfold Price.mass
  rw [← mul_add,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h w := hp.tendsto_probe d 0 R ((full_boost w).mul hx)
  refine le_of_tendsto_of_tendsto' (h _) (((h _).add (h _)).div_const 2) ?_
  intro y
  have := (probe_boost_convex d P R v X y).2
    (Set.mem_univ t) (Set.mem_univ u)
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  simpa only [smul_eq_mul, ← add_div, ← div_eq_inv_mul] using this

theorem mass_boost (R : Rack I) (v : A → ℝ) (hx : Full X) :
    P.mass d R (boost v * X) = P.mass d R X + lam * ∑ i, v i := by
  obtain ⟨c,hc⟩ := P.right_fixed A (.leg 0 A) R X
  let f (t : ℝ) := P.mass d R (boost (t • v) * X) - lam * t * ∑ i, v i
  have e : f 1 = f 0 := by
    apply bbox f (Nat.card A * c)
    · intro t
      have := hp.mass_slack d ((full_boost (t • v)).mul hx) (full_boost (t • v))
        (Eventually.of_forall fun h => hc _ (hub d h 0))
      rw [hp.mass_boost_wire] at this
      simp only [Pi.smul_apply,smul_eq_mul, ← mul_assoc, ← Finset.mul_sum] at this
      exact sub_le_iff_le_add'.mpr this
    · intro t u
      unfold f
      linarith [hp.mass_boost_mid d R v hx t u]
  simpa only [f,zero_smul,one_smul,boost_zero,Matrix.one_mul,mul_one,mul_zero,
    zero_mul,sub_zero,sub_eq_iff_eq_add] using e

theorem mass_iso (R : Rack I) (hx : Full X) {U : Matrix B A ℂ}
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) :
    P.mass d R (U * X) = P.mass d R X := by
  have e : Nat.card B = Nat.card A := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact le_antisymm
      (Matrix.card_le_of_rdet_pos ((U.rdet_pos_iff).mpr ⟨_,hv⟩))
      (Matrix.card_le_of_rdet_pos ((Uᴴ.rdet_pos_iff).mpr ⟨_,hu⟩))
  have hr : Full U := Full.iff.mpr ⟨_,hv⟩
  have he := hp.expansion d 0 R (hr.mul hx)
  simp only [P.isometry_tensor _ _ hu,e] at he
  exact he.unique (hp.expansion d 0 R hx)

theorem mass_row (R : Rack I) (hx : Full X)
    (M : Matrix B A ℂ) (N : Matrix A B ℂ)
    (h : M * N = 1) (g : N * M = 1) :
    P.mass d R (M * X) =
      P.mass d R X + lam * Real.log M.rdet := by
  have hr := M.rdet_pos_iff.mpr ⟨_,h⟩
  obtain ⟨S⟩ := Matrix.exists_rowSVD_of_rdet_pos hr
  let v (i : B) := Real.log (S.s i)
  have he : S.U * boost v * S.V = M := by
    rw [boost]
    simp only [v,Real.exp_log (S.pos hr _)]
    exact S.eqn
  have hv : S.Vᴴ * S.V = 1 := by
    let L := N * (S.U * boost v)
    have hL : L * S.V = 1 := by unfold L; rw [Matrix.mul_assoc,he,g]
    have e : S.Vᴴ = L := by
      rw [← Matrix.one_mul S.Vᴴ, ← hL, Matrix.mul_assoc, S.coiso, Matrix.mul_one]
    rw [e,hL]
  have hx' : Full (S.V * X) := (Full.iff.mpr ⟨_,S.coiso⟩).mul hx
  rw [S.rdet_eq,Real.log_prod (fun i _ => (S.pos hr i).ne')]
  conv_lhs => rw [← he, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hp.mass_iso d R ((full_boost v).mul hx') S.iso S.unitary.2,
    hp.mass_boost d R v hx', hp.mass_iso d R hx hv S.coiso]

end Price.Sharp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

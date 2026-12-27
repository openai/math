module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Readings

/-!

# Chart agreement at almost all places

At good primes there is an integral basis of comparisons. In this file we
prove integrality of the actual comparisons at almost all primes, using the
near-full graph and the one-digit constraint in `Gap`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

lemma Near.large {P : Probe.{0}} {X : P.RAb} {S : ℝ → X.Part} {d : ℝ}
    (hs : Near S d) (hd : 0 ≤ d) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ENNReal.ofReal (d * log p.val) <
        ENNReal.ofReal (log p.val) + h (S (log p.val + -1)) 0 := by
  have t : Tendsto (fun p : Nat.Primes => log p.val) cofinite atTop := by
    refine tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [(tendsto_atTop_add_const_right _ (-1) t).eventually
    (hs (d-1/2) (by linarith)), t.eventually (eventually_gt_atTop (2*d))] with p hp lp
  refine lt_of_lt_of_le ?_ (ENNReal.ofReal_add_le.trans (add_le_add le_rfl hp))
  have est : d * log p.val < log p.val + (d-1/2)*(log p.val + -1) := by linarith
  exact (ENNReal.ofReal_lt_ofReal_iff
    (lt_of_le_of_lt (mul_nonneg hd (log_prime p).le) est)).mpr est

variable {r : Realization} {p : Nat.Primes} {i j : Type}

lemma FI_mul [Fintype j] {k : Type} {A : Matrix i j (r.F p)} {B : Matrix j k (r.F p)}
    (a : (r.lie p).FI A) (b : (r.lie p).FI B) :
    (r.lie p).FI (A*B) :=
  fun u v => (r.fi p).sum_mem fun w _ => (r.fi p).mul_mem (a u w) (b w v)

variable [Fintype i] [Fintype j] [DecidableEq j]
namespace Readings

def Good (L : Readings r i j) (p : Nat.Primes) :=
  ∃ (u : Matrix j i (r.F p)) (v : Matrix i j (r.F p)),
    (r.lie p).FI u ∧ (r.lie p).FI v ∧
    v * u = L.E.map (r.af p) ∧
    Ordinary (u * L.col p) ∧ Ordinary (L.row p * v)

theorem agreement [r.World] (L : Readings r i j) :
    ∀ᶠ p in cofinite, L.Good p → (r.lie p).FI (L.row p) ∧ (r.lie p).FI (L.col p) := by
  obtain ⟨f,hf⟩ := L.matches_column
  filter_upwards [(L.near_graph hf).large (by positivity)] with p large good
  obtain ⟨u,v,ui,vi,proj,oc,oro⟩ := good
  let s := exp (log p.val + -1)
  have small : s < (p.val:ℝ)^1 := by
    have := p.2.pos
    rw [pow_one,← exp_log (show 0 < (p.val:ℝ) by positivity)]
    exact exp_lt_exp.mpr (show log p.val + -1 < log p.val by linarith)
  let S := ball r j s ⊓ (ball r i s).preimage f
  let x := f ≫ ad r p i ≫ vfin u
  have vx : x ≫ vfin v = f ≫ ad r p i := by
    unfold x
    rw [Category.assoc,Category.assoc,← vfin_mul,proj,← rat_ad,← Category.assoc,
      f_proj (hf.fin p)]
  have ta : Test S (ad r p j) := ⟨fun _ _ h => box_depth (p := p) h.1.1,
    fun _ _ h => ball_depth (p := p) (n := 1) h.1.1 h.2 small⟩
  have tb : Test S x := by
    refine ⟨fun _ _ h => vfin_depth (m := u) ui (box_depth (p := p) h.2.1),?_⟩
    rintro U y ⟨hy,hd⟩
    have vd := vfin_depth (m := v) vi (show depth r p j 1 (x y) from hd)
    rw [← comp_apply,vx,comp_apply] at vd
    change y = 0
    apply injective (ad r p j)
    beta_reduce
    rw [PreAb.Hom.app_zero, ← f_row (hf.fin p),comp_apply, ball_depth hy.2 vd small,
      PreAb.Hom.app_zero]
  constructor
  · have q := scalar_gap tb large oro (by
      rw [vfin_mul,← Category.assoc,vx,Category.assoc, f_row (hf.fin p)]
      exact ta.chart)
    have z := FI_mul q ui
    rwa [Matrix.mul_assoc,proj,← L.col_row, ← Matrix.mul_assoc,L.row_col,Matrix.one_mul] at z
  · have q := scalar_gap ta large oc (by
      rw [vfin_mul,← Category.assoc,← hf.fin,Category.assoc]
      exact tb.chart)
    have z := FI_mul vi q
    rwa [← Matrix.mul_assoc,proj, ← L.col_row, Matrix.mul_assoc, L.row_col, Matrix.mul_one] at z

end Readings
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent

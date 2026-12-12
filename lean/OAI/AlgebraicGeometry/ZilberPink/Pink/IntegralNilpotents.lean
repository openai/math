module

public import Mathlib.Analysis.Matrix.Normed
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieSubquotientFull
import OAI.NumberTheory.Transcendence.Shared.SpecCycle
import OAI.NumberTheory.Transcendence.Groups.Arith.Levels
import OAI.NumberTheory.Transcendence.Groups.Lie.Theory

/-!
# No tiny adjoint vectors without integral nilpotents
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
open scoped Matrix.Norms.Operator
variable {G : QGrp}

abbrev integralNilpotent (G : QGrp) : Subring G.Mat := (⊥ : Subring ℂ).matrix

lemma crust {X : G.Mat} (h : IsNilpotent X) (i : X ∈ G.integralNilpotent) :
    (nilExp (((Fintype.card G.n).factorial : ℂ) • X) |>.val) ∈ G.integralNilpotent := by
  rw [nilExp_val_sum (h.smul _)]
  refine sum_mem fun n hn => ?_
  rcases n with _|n
  · simp
  obtain ⟨c,hc⟩ := Nat.factorial_dvd_factorial (Finset.mem_range.mp hn).le
  rw [smul_pow,← Rat.cast_smul_eq_qsmul ℂ,Rat.cast_inv,Rat.cast_natCast,smul_smul,pow_succ',← mul_assoc]
  let m := (Fintype.card G.n).factorial
  have e : ((n+1).factorial : ℂ)⁻¹ * m = c := by
    unfold m
    rw [hc,Nat.cast_mul,inv_mul_cancel_left₀]
    exact_mod_cast (Nat.factorial_pos _).ne'
  rw [e, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul]
  exact nsmul_mem (pow_mem i _) _

attribute [local instance] TangentTheory.assemblyStep
lemma basalt_nil (fin : Finite (G.pts ℤ)) {X : G.Mat} (h : IsNilpotent X)
    (i : X ∈ G.integralNilpotent) (x : X ∈ G.lie) : X = 0 := by
  let c : ℂ := (Fintype.card G.n).factorial
  let y : G := ⟨_, G.closed.lieAPI.nilExp_mem (h.smul c) (G.lie.smul_mem _ x)⟩
  have j : (y.val⁻¹).val ∈ G.integralNilpotent := by
    simpa [nilExp_neg] using (crust (G := G) h.neg (neg_mem i))
  let z : G.pts ℤ := ⟨y, mem_subpoints_int.mpr <| by
    rintro (⟨_|_,k,l⟩)
    · exact Subring.mem_bot.mp (crust h i k l)
    · exact Subring.mem_bot.mp (j k l)⟩
  have eq := congrArg (fun a : G.pts ℤ => nilLog a.val.val) (pow_orderOf_eq_one z)
  change nilLog (nilExp (c • X) ^ orderOf z) = nilLog 1 at eq
  rw [← nilExp_natCast_smul (h.smul c),nilLog_nilExp ((h.smul c).smul _),nilLog_one] at eq
  have : (orderOf z : ℂ) ≠ 0 := by exact_mod_cast (orderOf_pos z).ne'
  exact (smul_eq_zero_iff_right (show c ≠ 0 from by
    unfold c
    exact_mod_cast (Nat.factorial_pos _).ne')).mp ((smul_eq_zero_iff_right this).mp eq)

lemma basalt_adj (fin : Finite (G.pts ℤ)) :
    ∃ δ > 0, ∀ (X : G.lie), X.val ∈ G.integralNilpotent →
      ∀ g, ‖(G.ad g X).val‖ < δ → X = 0 := by
  obtain ⟨ε,hε,t⟩ := Metric.eventually_nhds_iff.mp
    (show ∀ᶠ Y : G.Mat in 𝓝 0, ‖Y.trace‖ < 1 from
      continuous_id.matrix_trace.norm.continuousAt.eventually
        (gt_mem_nhds (by simp)))
  refine ⟨min ε 1,lt_min hε one_pos,fun X i g e =>
    Subtype.ext (basalt_nil fin ?_ i X.property)⟩
  apply (SpecCycle.matrix_nilpotent_iff_trace_pow _).mpr
  intro n
  have h := t (y := (G.ad g X).val ^ (n+1)) (by
    rw [dist_zero_right]
    exact lt_of_le_of_lt ((norm_pow_le' _ (Nat.succ_pos n)).trans
      (pow_le_of_le_one (norm_nonneg _) (lt_min_iff.mp e).2.le n.succ_ne_zero))
      (lt_min_iff.mp e).1)
  rw [G.ad_val,show G.mat g = g.val.val from rfl,
    show G.mat g⁻¹ = (g.val⁻¹).val from rfl, Units.conj_pow,trace_units_conj] at h
  obtain ⟨z,hz⟩ := Subring.mem_bot.mp (show _root_.Matrix.trace (X.val ^ (n+1)) ∈ (⊥ : Subring ℂ) from
    sum_mem fun j _ => (G.integralNilpotent.pow_mem i (n+1)) j j)
  rw [← hz,Complex.norm_intCast] at h
  have : |z| < 1 := by exact_mod_cast h
  rw [abs_lt] at this
  rw [← hz,show z = 0 by omega,Int.cast_zero]

lemma LieSubquotient.lift_den (p : G.Full) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : p.n → ℤ, c • (p.lift (Int.cast ∘ z)).val ∈ G.integralNilpotent := by
  let e (k : p.n) : p.V := Pi.single k 1
  let f (a : p.n × G.n × G.n) := (p.lift (e a.1)).val a.2.1 a.2.2
  have hr (a) : f a ∈ range (algebraMap ℚ ℂ) := by
    refine isRationalPoint_iff.mp fun σ _ => ?_
    have h : twist σ (e a.1) = e a.1 := by
      funext j
      change σ (e a.1 j) = e a.1 j
      unfold e
      simp only [Pi.single_apply]; split <;> simp
    exact congrArg (fun X : G.lie => X.val a.2.1 a.2.2)
      ((p.lift_gal σ _).symm.trans (congrArg p.lift h))
  choose q hq using hr
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
  have col (k) : (d.val : ℂ) • (p.lift (e k)).val ∈ G.integralNilpotent := by
    intro i j
    let a := (k,i,j)
    obtain ⟨n,hn⟩ := hd a (Finset.mem_univ _)
    refine Subring.mem_bot.mpr ⟨n,?_⟩
    change (n : ℂ) = d.val * f a
    rw [← hq]
    simpa using congrArg (algebraMap ℚ ℂ) hn
  refine ⟨d.val, Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property), fun z => ?_⟩
  let f' : p.V →ₗ[ℂ] G.Mat := (d.val : ℂ) • (G.lie.toSubmodule.subtype ∘ₗ p.lift)
  change f' _ ∈ _
  have v : (Int.cast ∘ z : p.V) = ∑ k, (z k : ℂ) • e k := by
    funext k
    simp [e,Finset.sum_apply,Pi.single_apply]
  rw [v,map_sum]
  refine sum_mem fun k _ => ?_
  rw [map_smul, Int.cast_smul_eq_zsmul]
  exact zsmul_mem (col k) _

lemma LieSubquotient.thick (p : G.Full) (fin : Finite (G.pts ℤ)) :
    ∃ ε > 0, ∀ (g : G) (z : p.n → ℤ), z ≠ 0 →
      ε ≤ ‖(p.rep.rep g).val *ᵥ (Int.cast ∘ z)‖ := by
  obtain ⟨c,n,i⟩ := p.lift_den
  obtain ⟨δ,pδ,t⟩ := basalt_adj fin
  let f : p.V →ₗ[ℂ] G.Mat := c • (G.lie.toSubmodule.subtype ∘ₗ p.lift)
  obtain ⟨ε,pε,h⟩ := Metric.eventually_nhds_iff.mp
    (show ∀ᶠ v in 𝓝 0, ‖f v‖ < δ from
      f.continuous_of_finiteDimensional.norm.continuousAt.eventually (gt_mem_nhds (by simpa)))
  refine ⟨ε,pε,fun g z nz => le_of_not_gt fun e => nz ?_⟩
  let v : p.V := Int.cast ∘ z
  have hz := h (y := stdOp (p.rep g) v) (by rw [dist_zero_right]; exact e)
  change ‖c • (p.lift _).val‖ < δ at hz
  rw [p.stdOp_rep,p.lift_π] at hz
  have ht := (smul_eq_zero_iff_right n).mp
    (t (c • p.lift v) (i z) g (by rw [map_smul]; exact hz))
  have ev : v = 0 := by rw [← p.π_lift v,ht,map_zero]
  funext k
  exact Int.cast_eq_zero (α := ℂ) |>.mp (congrFun ev k)

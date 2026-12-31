module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Stencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Principal

/-!
# Initial stencils over closed tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites Global Via Filter TensorProduct

variable {k : Type} [Field k] [Points k] [HaveOmega k] {R : CommAlgCat.{0} k}
variable {d : Deco R} {ι : Type} [Fintype ι]

private lemma term (a : Reals R) (x : Symbol d) :
    ∃ (y : Symbol d) (b : Complexes R), ‖b‖ ≤ 1 ∧
      Expr.realize (a ⊗ₜ[ℚ] x) = d.act b (Symbol.realize y) := by
  let c := toComplex a
  obtain ⟨n,hn⟩ := exists_nat_gt ‖c‖
  have h : (0:ℝ) < n := (norm_nonneg c).trans_lt hn
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  refine ⟨n • x,(n:ℂ)⁻¹ • c,?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ h,mul_one]
    exact hn.le
  · rw [Expr.realize_tmul,map_nsmul,map_smul d.act,LinearMap.smul_apply,map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn']

private lemma unroll (x : Expr d) :
    ∀ᶠ n in atTop, ∃ (y : Fin n → Symbol d) (b : Fin n → Complexes R),
      (∀ j, ‖b j‖ ≤ 1) ∧ Expr.realize x = ∑ j, d.act (b j) (Symbol.realize (y j)) := by
  classical
  obtain ⟨s,rfl⟩ := TensorProduct.exists_finset x
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ => ⟨0,0,by simp⟩
  | @insert p s h ih =>
    obtain ⟨z,a,ha,e⟩ := term p.1 p.2
    obtain ⟨N,H⟩ := eventually_atTop.mp ih
    refine eventually_atTop.mpr ⟨N+1,?_⟩
    rintro (_|n) hn
    · omega
    obtain ⟨y,b,hb,eq⟩ := H n (by omega)
    refine ⟨Fin.cons z y,Fin.cons a b,Fin.cases (by simpa) (fun j => by simpa using hb j),?_⟩
    rw [Finset.sum_insert h, map_add,e,eq, Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]

private lemma page (z : Col ι d.O) (h : ∀ i, ∃ x, Expr.realize x = z i) :
    ∀ᶠ n in atTop, ∃ p : Ink d ι n, z = p.val := by
  choose x hx using h
  filter_upwards [eventually_all.mpr (fun i => unroll (x i))] with n H
  choose y b hb e using H
  let w (i) : Option (Fin n) → Symbol d
    | none => 0
    | some j => y i j
  exact ⟨⟨w,b,hb⟩,PiLp.ext fun i => by
    change z i = Symbol.realize 0 + ∑ j, d.act (b i j) (Symbol.realize (y i j))
    rw [map_zero,zero_add,← e,hx]⟩

private lemma locally_sim (z : Col ι d.O) :
    Locally d.test fun Y f => ∀ i,
      ∃ x : Expr (Deco.obj Y), Expr.realize x = (Ω k).map f.op (z i) := by
  classical
  have H (s : Finset ι) : Locally d.test fun Y f => ∀ i ∈ s,
      ∃ x : Expr (Deco.obj Y), Expr.realize x = (Ω k).map f.op (z i) := by
    induction s using Finset.induction_on with
    | empty => exact .all (by simp)
    | @insert i s _ ih =>
      exact ((omega_locally (z i)).and ih).mono (by simp)
  simpa using H Finset.univ

lemma stencil_first [DecidableEq ι] (hc : FppfClosed R) (z : Col ι d.O) :
    ∃ n m, m ≤ n ∧ ∃ p : Stencil d ι n m, p.Show z := by
  obtain ⟨s,hs,H⟩ := (locally_sim z).principal_finset hc
  change Finset R at s
  let e := (Fintype.equivFin ↥s).symm
  let x t := (e t).val
  have hx : Ideal.span (Set.range x) = ⊤ := by
    change Ideal.span (Set.range (Subtype.val ∘ e)) = ⊤
    rw [Set.range_comp, e.surjective.range_eq]
    simpa using! hs
  have h t : ∀ᶠ n in atTop, ∃ p : Ink (Patch d (x t)) ι n, cols (d.ores (x t)) z = p.val :=
    page _ (Locally.holds (H _ (e t).property (d.hom_push (toAway R (x t))).arrow
      (toAway_unit ..)))
  obtain ⟨n,J,hn⟩ := ((eventually_all.mpr h).and (eventually_ge_atTop (Fintype.card ↥s))).exists
  choose p hp using J
  exact ⟨_,_,hn,⟨x,hx,p⟩,1,fun t => by rw [paint_one]; exact hp t⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms

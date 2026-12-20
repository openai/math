module
public import OAI.NumberTheory.EllipticRank.Apex.Gas.Vapor
public import OAI.NumberTheory.RankCircuits.Aero.Spool

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas
open Aero Spool

variable {R α : Type}
variable (f : σ → R)

/-- Substitute row letters for gas variables. -/
def insertVars : MvPolynomial σ K →ₐ[K] Wires R K α :=
  aeval (fun i => y (f i))

variable [Finite α] (inj : Function.Injective f)
variable {Z : Set R} {x : Wires R K α}

include inj

private lemma echo_mono (d e : σ → ℕ) (u : Finset σ)
    (fresh : ∀ i ∈ u, f i ∉ Z) (hx : Uses Z x) :
    echo (x * ∏ i ∈ u, (y (f i)^d i * inv (f i)^e i)) =
      if (∀ i ∈ u, d i = e i) then echo x else 0 := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons i u hi ih =>
    have uses : Uses (Z ∪ f '' (u : Set σ))
        (x * ∏ j ∈ u, (y (f j)^d j * inv (f j)^e j)) := by
      refine Uses.mul (fun r h => hx r (fun e => h (.inl e))) ?_
      refine Finset.prod_induction _ _ (fun _ _ => Uses.mul) (uses_one _) (fun j hj => ?_)
      have mem : f j ∈ Z ∪ f '' (u : Set σ) := .inr ⟨j,hj,rfl⟩
      exact ((uses_y mem).pow _).mul ((uses_inv mem).pow _)
    have skip : f i ∉ Z ∪ f '' (u : Set σ) := by
      rintro (hit|⟨j,hj,eq⟩)
      · exact fresh i (by simp) hit
      · obtain rfl := inj eq; exact hi hj
    rw [Finset.prod_cons,mul_comm (_ * inv (f i)^_),←mul_assoc,
      echo_letter uses skip,Polynomial.coeff_X_pow]
    by_cases h : d i = e i
    · simpa [h] using ih (fun j hj => fresh j (by simp [hj]))
    · simp [h,Ne.symm h]

/-- Read coefficient by inverse powers with echo (total constant term). -/
lemma echo_mix (fresh : ∀ i, f i ∉ Z) (hx : Uses Z x)
    (e : σ →₀ ℕ) (p : MvPolynomial σ K) :
    echo (x * ((∏ i, inv (f i)^e i) * insertVars f p)) =
      echo x * p.coeff e := by
  have mon (d : σ →₀ ℕ) :
      echo (x * ((∏ i, inv (f i)^e i) * insertVars f (monomial d 1))) =
        echo x * (monomial d (1 : K)).coeff e := by
    rw [coeff_monomial,monomial_eq,map_one,one_mul,
      Finsupp.prod_fintype _ _ (by simp),map_prod]
    simp_rw [map_pow,insertVars,aeval_X]
    rw [mul_comm (∏ i, _),←Finset.prod_mul_distrib,
      echo_mono f inj _ _ _ (fun i _ => fresh i) hx]
    simp [Finsupp.ext_iff]
  rw [as_sum p,map_sum,coeff_sum,Finset.mul_sum,Finset.mul_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show monomial d (p.coeff d) = (p.coeff d) • monomial d 1 by
    rw [←map_smul,smul_eq_mul,mul_one],map_smul,
    mul_smul_comm,mul_smul_comm,map_smul,mon,coeff_smul,mul_smul_comm]

variable (g : Gas S σ) (P : Price W v)

/-- Taps on inverses, supplying reader. -/
def readerPorts : Rack (sectorMarket P) R α :=
  ∑ i, port P ⟨g.row.site,-g.row.score⟩ (inv (f i))

/-- On fresh variables, rack price adds gas price. By sector product
rule since echo on product factors into echo on old times reading new
(`echo_mix`). -/
theorem splice (fresh : ∀ i, f i ∉ Z)
    {a : Rack (sectorMarket P) R α} (ha : Wound Z a)
    (z : Asset (sectorMarket P) (MvPolynomial σ K)) :
    play (a + (g.readerPorts f P + issue (insertVars f) z)) =
      play a + run (g.out K) z := by
  obtain ⟨A,rfl,hA⟩ := ha
  obtain ⟨D,rfl⟩ := mint_surj _ z
  unfold readerPorts port
  rw [issue_mint,←mint_pi,←mint_prod,←mint_prod,play_mint,play_mint,
    run_mint,←(sectorMarket P).prod]
  exact (sectorMarket P).iso
    (Equiv.prodCongr (.refl _) (Equiv.prodCongr
      Finsupp.equivFunOnFinite.symm (.refl _)))
    (fun _ _ _ h => ⟨h.1,fun e => Finsupp.ext (fun i => h.2.1 i e), h.2.2⟩)
    (fun u => echo_mix f inj fresh (hA u.1)
      (Finsupp.equivFunOnFinite.symm u.2.1) (D.val u.2.2))
    (fun _ => rfl)

end Gas
end OAI.NumberTheory.EllipticRank.Apex

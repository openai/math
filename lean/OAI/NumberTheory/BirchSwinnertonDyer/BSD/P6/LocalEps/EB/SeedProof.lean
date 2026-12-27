module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard

/-!
# Residual local cohomology input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]


open Module (finrank Basis)

section

private lemma trio_rank {k : Type} [Field k] (A : Trio k)
    [Module.Finite k A.X0] [Module.Finite k A.H1]
    (h : finrank k A.H0 + finrank k A.H2 + finrank k A.X0 = finrank k A.H1) :
    Module.Finite k A.Z ∧
    finrank k A.Z = finrank k A.X0 + finrank k A.X0 + finrank k A.H2 := by
  have he : Function.Exact A.d0' A.q1 := fun _ => A.q1_eq_zero'
  have := Module.Finite.of_exact he A.q1_surjective
  refine ⟨this, ?_⟩
  have h1 := A.q1.finrank_range_add_finrank_ker
  rw [he.linearMap_ker_eq, LinearMap.range_eq_top.mpr A.q1_surjective, finrank_top] at h1
  have h0 : finrank k A.d0'.range + finrank k A.H0 = finrank k A.X0 := by
    have ke : LinearMap.ker A.d0' = LinearMap.ker A.d0 := LinearMap.ker_codRestrict ..
    unfold Trio.H0
    rw [ ← ke, LinearMap.finrank_range_add_finrank_ker]
  omega

local notation "rk" => finrank (ZMod p)

private lemma euler {M : CRep (ZMod p) (Gp p)} [DiscreteTopology M] [Finite M] :
    rk (M.H 0) + rk (M.H 2) + rk M = rk (M.H 1) := by
  have (i : ℤ) : Finite (M.H i) := M.finite_H_local i
  have e := M.euler_local p
  have card (X : Type) [AddCommGroup X] [Module (ZMod p) X] [Finite X] :
      Nat.card X = p.1 ^ rk X := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
  have hp : 1 < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
  rw [Module.finrank_self, pow_one, card M, card (M.H 0), card (M.H 1), card (M.H 2)] at e
  simp only [Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow] at e
  apply (pow_right_strictMono₀ hp).injective
  dsimp only
  rw [pow_add, pow_add, e, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (zero_lt_one.trans hp).ne'), one_mul]

variable (M : CRep (ZMod p) (Gp p)) [DiscreteTopology M] [Finite M]

private lemma res_rank :
    Module.Finite (ZMod p) M.liveTrio.Z ∧ Module.Finite (ZMod p) M.liveTrio.H2 ∧
    rk M.liveTrio.Z = rk M + rk M + rk M.liveTrio.H2 := by
  have (i : ℤ) : Finite (M.H i) := M.finite_H_local i
  let e : M.liveTrio.X0 ≃ₗ[ZMod p] M := M.to0.symm
  let e0 := M.liveH0.trans M.h0Equiv.symm
  let e1 := M.liveH1.trans M.h1Equiv.symm
  have : Finite M.liveTrio.X0 := Finite.of_equiv _ e.symm.toEquiv
  have : Finite M.liveTrio.H1 := Finite.of_equiv _ e1.symm.toEquiv
  have : Finite M.liveTrio.H2 := Finite.of_equiv _ M.liveH2.symm.toEquiv
  obtain ⟨hZ,hr⟩ := trio_rank M.liveTrio (by
    rw [e0.finrank_eq, e1.finrank_eq, M.liveH2.finrank_eq, e.finrank_eq]
    exact euler)
  rw [e.finrank_eq] at hr
  exact ⟨hZ, inferInstance, hr⟩

private lemma vanish (z : M.Cochain 3) (hz : M.d 3 z = 0) : ∃ x, M.d 2 x = z := by
  have := M.subsingleton_H_local 3 (by simp)
  have h : M.cochains.cls 3 z ((M.live_d 3 z).trans hz) = 0 := Subsingleton.elim (α := M.H 3) _ _
  rw [CochainComplex.cls_eq_zero_iff' _ 3 2 rfl] at h
  exact h

end

private lemma choose_eval {k X I : Type} [Field k] [AddCommGroup X] [Module k X] [Module.Finite k X]
    (φ : I → Module.Dual k X) (h : ∀ x, (∀ i, φ i x = 0) → x = 0) :
    ∃ (S : Type) (_ : Fintype S) (pt : S → I),
      Function.Bijective (fun x s => φ (pt s) x) ∧ Fintype.card S = finrank k X := by
  obtain ⟨S,pt,_,hp,hl⟩ := exists_linearIndependent' k φ
  have := hl.finite
  let := Fintype.ofFinite S
  let f := LinearMap.pi (φ ∘ pt)
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine h x (fun i => ?_)
    have hm : φ i ∈ Submodule.span k (Set.range (φ ∘ pt)) := hp.symm ▸ Submodule.subset_span ⟨i,rfl⟩
    refine Submodule.span_induction (p := fun ψ _ => ψ x = 0) ?_ rfl ?_ ?_ hm
    · rintro _ ⟨s,rfl⟩; exact congrFun hx s
    · intro a b _ _ ha hb; rw [LinearMap.add_apply, ha, hb, add_zero]
    · intro t a _ ha; rw [LinearMap.smul_apply, ha, smul_zero]
  have hd : finrank k X = finrank k (S → k) := le_antisymm
    (LinearMap.finrank_le_finrank_of_injective hi) (by
      rw [Module.finrank_fintype_fun_eq_card, ← Subspace.dual_finrank_eq]
      exact hl.fintype_card_le_finrank)
  exact ⟨S, inferInstance, pt, ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩,
    by rw [hd, Module.finrank_fintype_fun_eq_card]⟩


lemma seed_exists {c : Coord V} (hc : c.Integral) : Nonempty (Seed hc) := by
  obtain ⟨hZ,h₂,hr⟩ := res_rank (res hc)
  let A := (res hc).liveTrio
  let φ (i : (Fin 1 → Gp p) × c.ι) : Module.Dual (ZMod p) A.Z :=
    { toFun := fun x => x.val i.1 i.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨S,fin,pt,he,hd⟩ := choose_eval φ (fun _ h =>
    Subtype.ext (ContinuousMap.ext fun g => funext fun i => h (g,i)))
  let b := Module.finBasis (ZMod p) A.H2
  choose y hy using fun j => A.q2_surjective (b j)
  have hY : A.q2.comp (columns y) = b.equivFun.symm.toLinearMap :=
    LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, columns_apply, map_sum, LinearEquiv.coe_coe,
        Basis.equivFun_symm_apply]
      simp only [map_smul, hy]
  refine ⟨{ S := S, J := _, pt := pt, y := y, bij := ?_, charge := ?_, vanish := vanish (res hc) }⟩
  · exact system_bijective he (by rw [hY]; exact b.equivFun.symm.bijective)
  · have : finrank (ZMod p) (res hc) = Fintype.card c.ι := Module.finrank_fintype_fun_eq_card _
    rw [hd, hr, this, Fintype.card_fin]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

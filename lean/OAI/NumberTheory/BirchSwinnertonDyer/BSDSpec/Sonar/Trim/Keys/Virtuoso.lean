module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys.Law
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Hymn
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Corner
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianProjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.PoleAPI
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Induction
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.PermFixed

/-!
# The projected realizations
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Choir Center Abelian Trace Filter BSD BSD.Common
open scoped ComplexConjugate Topology RepNotation TensorProduct

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {x y : Voice} {V W : Rho G}

lemma exists_player (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (x : Voice) :
    ∃ V, Player ℓ x V := by
  obtain ⟨H⟩ := H1.nonempty x.av.av ℓ
  obtain ⟨m, hm, r, hr, -⟩ := H1.exists_dual_range x.av.av H x.e
  exact ⟨Rho.of r, H, m, hm, r, hr, .refl _⟩

private lemma Player.iso (h : Player ℓ x V) :
    V.Iso (x.av.av.projRep ℓ (coeffEquiv _ x.e)) := by
  obtain ⟨H, m, hm, r, hr, hV⟩ := h
  obtain ⟨n, hn, s, hs, e⟩ := H1.exists_dual_range x.av.av H x.e
  obtain rfl := hm.unique hn
  obtain rfl := hr.unique hs
  exact hV.trans e

lemma scene {I : Type} [Finite I] {X : I → Voice} {V : I → Rho G}
    (h : ∀ i, Player ℓ (X i) (V i)) : Scene X ℓ V := by
  have hymn := fun i => Moment.hymn (X i).av.av _ _ (X i).idem (X i).proj ℓ
  refine ⟨?_, ?_, ?_⟩
  · choose E hp using fun i => (hymn i).1
    have := fun i => (hp i).finite
    exact ⟨⨆ i, E i, inferInstance, fun i =>
      ((hp i).iso (h i).iso.symm).mono (le_iSup E i)⟩
  · intro i
    exact (h i).iso.semisimple_iff.mpr (Moment.corner_semi (X i).av.av.toGS ℓ (X i).e)
  · refine eventually_all.mpr fun i => ?_
    filter_upwards [FPlace.equivPrime.symm.injective.tendsto_cofinite.eventually
      (hymn i).2] with p ht
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective p
    rw [Equiv.symm_apply_apply] at ht
    rw [show FPlace.equivPrime v = v.toPrime from rfl]
    simp only [ideal, φ_toPrime, show q v.toPrime = v.q from v.q_eq.symm]
    rw [(h i).iso.char_eq, adjoint, ((h i).iso.dual.twist _).char_eq, (h i).iso.dim_eq]
    refine ⟨by rw [map_div₀, Complex.conj_ofReal, ht.2.1], ?_, ?_⟩
    · rw [ht.1, Rho.adj, pow_one]
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (div_le_iff₀ <| Real.sqrt_pos.mpr (by exact_mod_cast v.q_pos)).mpr ht.2.2

/-! ## After base change -/

variable (F : IntermediateField ℚ (AlgebraicClosure ℚ))

private lemma Player.base (h : Player ℓ x V)
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F) :
    (V.pull (GalAbs.restrict i).toMonoidHom).Iso
      ((x.av.av.toGS.bc (algebraMap ℚ F)).projRep ℓ (coeffEquiv _ (projector F x))) := by
  let A := x.av.av.toGS
  let B := A.bc (algebraMap ℚ F)
  let e := coeffEquiv A x.e
  let f := coeffEquiv B (projector F x)
  let π := (GalAbs.restrict i).toMonoidHom
  let z := A.resVpC ℓ i
  have comm (w) : z (A.actVpC ℓ e w) = B.actVpC ℓ f (z w) := by
    simp only [e, f, projector]
    induction x.e using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      rw [LinearMap.baseChange_tmul, coeffEquiv_tmul, coeffEquiv_tmul,
        GS.actVpC_tmul, GS.actVpC_tmul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
      congr 1
      exact A.resVpC_natural ..
    | add _ _ h k => rw [map_add, map_add, map_add, map_add, map_add,
        LinearMap.add_apply, map_add, LinearMap.add_apply, h, k]
  have hs : Restricted (B.ρVC ℓ) (B.projρVC ℓ f) := fun _ _ => rfl
  have hr : Restricted ((A.ρVC ℓ).pull π) ((A.projρVC ℓ e).pull π) := fun _ _ => rfl
  obtain ⟨r,h',he⟩ := hs.transfer z comm
  obtain rfl := h'.unique hr
  exact (h.iso.pull π).trans he

lemma Player.homDim [FiniteDimensional ℚ F] (h : Player ℓ x V) (k : Player ℓ y W) :
    (V.pull F.fixingSubgroup.subtype).homDim (W.pull F.fixingSubgroup.subtype) = hom F x y := by
  obtain ⟨i,hi⟩ := GalAbs.embedding_surjective F.val
  have he : F.fixingSubgroup.subtype.range = (GalAbs.restrict i).toMonoidHom.range := by
    rw [GalAbs.range_restrict, hi, Subgroup.range_subtype]
    exact congrArg IntermediateField.fixingSubgroup (F.fieldRange_val).symm
  rw [V.homDim_pull_of_range W he]
  refine ((h.base F i).homDim_eq (k.base F i)).trans ?_
  have : NumberField F := NumberField.of_module_finite ℚ F
  exact Moment.corner_eq (x.av.av.toGS.bc (algebraMap ℚ F)) (y.av.av.toGS.bc (algebraMap ℚ F))
    ℓ (projector F x) (projector F y)

/-! Apply the moment identification with the permutation representation. -/

private lemma artin_perm (H : Subgroup G) [H.FiniteIndex] (ho : IsOpen (H : Set G)) :
    (Rho.of (Representation.perm ℂ H)).Artin := by
  have ha : ∀ᶠ g in 𝓝 (1 : G), ∀ s : G ⧸ H, g • s = s := by
    refine eventually_all.mpr ?_
    rintro ⟨s⟩
    have hc : Tendsto (fun g : G => s⁻¹ * (g * s)) (𝓝 1) (𝓝 1) := by
      simpa using (show Continuous (fun g : G => s⁻¹ * (g * s)) by fun_prop).tendsto 1
    filter_upwards [hc (ho.mem_nhds (H.one_mem))] with g hg
    symm
    exact QuotientGroup.eq.mpr hg
  apply Subgroup.isOpen_of_mem_nhds
  filter_upwards [ha] with g hg
  change Representation.ofMulAction ℂ G (G ⧸ H) g = 1
  refine (MonoidAlgebra.basis (G ⧸ H) ℂ).ext fun s => ?_
  rw [MonoidAlgebra.basis_apply, Representation.ofMulAction_single, hg]
  rfl

lemma base_change {I : Type} [Finite I] {X : I → Voice} {V : I → Rho G}
    [FiniteDimensional ℚ F] (h : ∀ i, Player ℓ (X i) (V i)) (i j : I) :
    Weight (perm F) ∧ moment X [(i,true),(j,false)] (perm F) = hom F (X i) (X j) := by
  let H : Subgroup G := F.fixingSubgroup
  have ho : IsOpen (H : Set G) := F.fixingSubgroup_isOpen
  have : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff_finite_quotient]
    exact H.quotient_finite_of_isOpen ho
  let τ := Rho.of (Representation.perm ℂ H)
  rw [show perm F = fun g => conj (τ.char g) from funext fun g => by
    change _ = conj ((Representation.perm ℂ H).character g)
    rw [Representation.character_perm, map_natCast]
    rfl]
  obtain ⟨a,b⟩ := (scene h).even_word [(i,true),(j,false)] 1 rfl τ (artin_perm H ho)
  refine ⟨a, b.trans (congrArg _ ?_)⟩
  have e : (tensor ℓ V [(i,true),(j,false)] 1).Iso ((V i).dual.tprod (V j)) := by
    rw [tensor, pow_one]
    dsimp
    rw [adjoint, Rho.twist_tprod, Rho.twist_twist_cancel]
    exact Rho.Iso.tprod (.refl _) (Rho.tprod_triv _)
  rw [(Rho.Iso.refl τ).homDim_eq e]
  let W := (V i).dual.tprod (V j)
  calc
    τ.homDim W = (W.pull H.subtype).invDim := (Representation.permFixed H W.ρ).finrank_eq
    _ = _ := by
      rw [← (h i).homDim F (h j), Rho.homDim_eq_invDim]
      rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys

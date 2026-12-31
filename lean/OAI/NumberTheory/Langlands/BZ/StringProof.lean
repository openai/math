module
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.ProductAdjunction
import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
import OAI.NumberTheory.Langlands.LocalIwasawa
import OAI.NumberTheory.Langlands.LocalChar.Exponent

public import OAI.NumberTheory.Langlands.BZ.PairStep
import OAI.NumberTheory.Langlands.BZ.Compression.CompressionDeformation
import OAI.NumberTheory.Langlands.BZ.CompactProducts
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.BZ.Fusion
import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.BZ.OccursBasic
import OAI.NumberTheory.Langlands.BZ.ProductTwist
import OAI.NumberTheory.Langlands.BZ.ProductDual
import OAI.NumberTheory.Langlands.BZRay
import OAI.NumberTheory.Langlands.SmRep.Admissible

/-!
# The cuspidal string step via deformation of a product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Topology.Langlands

open MGL Compression

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {a : ℕ}

private abbrev twist (π : SmRep (MGL a K)) (t : ℝ) : SmRep (MGL a K) :=
  π.detTwist (.normPow K t)

private abbrev series (π : SmRep (MGL a K)) (t : ℝ) :=
  prod (twist π (-t)) (twist π t)

private abbrev iso (π : SmRep (MGL a K)) (t : ℝ) : prod π π ≃ₗ[ℂ] series π t :=
  compactTwist rfl π π _ _

open scoped TensorProduct

variable (π : SmRep (MGL a K))

private lemma orbit_c (x : prod π π) (L : Module.Dual ℂ (π.V ⊗[ℂ] π.V))
    (g : MGL (a+a) K) :
    Continuous (fun t : ℝ => L (prodEval rfl (twist π (-t)) (twist π t) g (iso π t x))) := by
  obtain ⟨p,k,rfl⟩ := (Blocks.bin a a rfl).iwasawa g
  simp only [twist, iso, prodEval_compactTwist_mul _ _ _ _ _ p k.property, map_smul,
    smul_eq_mul, LocalChar.coe_normPow]
  fun_prop

private lemma level (adm : π.Admissible) (J : Subgroup (MGL (a+a) K))
    (co : IsCO J) (le : J ≤ maxK _ _) : ∃ L : Level (series π), L.K = J := by
  have := adm.prodAt rfl adm J co.isOpen
  let b := (Module.finBasis ℂ ((prod π π).fixed (J : Set _))).equivFun.symm
  have maps (t : ℝ) : ((prod π π).fixed (J : Set _)).map (iso π t).toLinearMap =
      (series π t).fixed (J : Set _) := by
    ext x
    obtain ⟨x,rfl⟩ := (iso π t).surjective x
    simp only [Submodule.mem_map,LinearEquiv.coe_coe,(iso π t).injective.eq_iff,
      exists_eq_right]
    simp only [SmRep.mem_fixed]
    apply forall₂_congr
    intro g h
    rw [← (iso π t).injective.eq_iff]
    erw [compactTwist_ρ _ _ _ _ _ (le h)]
  let u t := b.trans ((iso π t).ofSubmodules _ _ (maps t))
  refine ⟨⟨J,co.isCompact,_,u,?_⟩, rfl⟩
  refine continuous_move _ co.isOpen u
    (fun j : maxK (a+a) K × Module.Dual ℂ (π.V ⊗[ℂ] π.V) =>
      j.2.comp ((prodEval rfl π π j.1).comp
        (Submodule.subtype _ |>.comp b.toLinearMap))) ?_ ?_
  · intro x hx
    apply b.injective
    rw [map_zero]
    apply Subtype.ext
    refine prodAt_ext_maxK _ _ _ (fun g h => ?_)
    rw [ZeroMemClass.coe_zero,map_zero]
    exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      (fun L => hx (⟨g,h⟩,L))
  · rintro ⟨k,L⟩
    refine ⟨fun t => L.comp (prodEval rfl _ _ k),fun t x => ?_,fun g x => ?_⟩
    · exact congrArg L (prodEval_compactTwist rfl π π ((-t:ℝ):ℂ) t k.property (b x)).symm
    · simp only [LinearMap.comp_apply]
      simp_rw [prodEval_ρ]
      exact orbit_c π _ L _

variable [PacketTheory K]

private lemma calc_cross {b : ℕ} {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
    (i : π.Irred) (j : τ.Irred) :
    constituents (prod π τ) = (Irr.ofRep π).cross (Irr.ofRep τ) := by
  rw [constituents_prod i.finiteLength j.finiteLength, constituents_irred i, constituents_irred j,
    fusion_singleton]

variable (x : UPCusp K)
local notation "P" => x.toIrr.rep

omit [PacketTheory K] in
private lemma itw (t : ℝ) : (twist P t).Irred := x.toIrr.irred.detTwist _

omit [PacketTheory K] in
private lemma oft (t : ℝ) : Irr.ofRep (twist P t) = x.toIrr.nu t := by
  rw [Irr.nu, twist, ← Irr.twist_ofRep x.toIrr.irred, Irr.ofRep_rep]

private lemma herm (t : ℝ) (i : (series P t).Irred) :
    (series P t).conjugate.IsIso (series P t).dual := by
  have j := i.dual (BasicTheory.admissible i)
  rw [← Irr.ofRep_eq_ofRep_iff i.conjugate j, ← Multiset.singleton_inj,
    ← constituents_irred i.conjugate, ← constituents_irred j]
  have u := itw x (-t)
  have v := itw x t
  have a := BasicTheory.admissible u
  have b := BasicTheory.admissible v
  rw [series,constituents_congr (conjugate_prodAt rfl _ _), constituents_congr (dual_prod a b)]
  rw [calc_cross u.conjugate v.conjugate, calc_cross (u.dual a) (v.dual b),
    ← Irr.conjugate_ofRep u, ← Irr.conjugate_ofRep v, ← Irr.dual_ofRep u, ← Irr.dual_ofRep v,
    oft, oft, HopfTheory.cross_comm]
  simp [Irr.dual_nu,Irr.conjugate_nu,Irr.dual_eq_conjugate _ x.unitary]

private lemma unitary (h : ∀ t, (series P t).Irred) (t : ℝ) :
    (series P t).Unitarizable := by
  have e : (twist P 0).IsIso P :=
    (Irr.ofRep_eq_ofRep_iff (itw x 0) x.toIrr.irred).mp (by simp [oft])
  have u := e.unitarizable_iff.mpr x.unitary
  have f : Family (series P) :=
    ⟨h,fun t => herm x t (h t),0,by rw [series, neg_zero]; exact unitarizable_prod u u⟩
  apply f.unitary t
  intro y z
  obtain ⟨J,c,j⟩ := (series P t).exists_isCO_fixed_all (Set.toFinite {y,z})
  obtain ⟨L,e⟩ := level P (BasicTheory.admissible x.toIrr.irred)
    (J ⊓ maxK _ _) (c.inf ⟨isCompact_maxK ..,isOpen_maxK ..⟩) inf_le_right
  refine ⟨L, ?_⟩
  rw [e]
  exact ⟨fun g hg => j y (by simp) g hg.1, fun g hg => j z (by simp) g hg.1⟩

private lemma bound {y z w : Irr K} (hp : 0 < y.rank) (c : (y,z) ∈ w.cuts)
    (u : w.rep.Unitarizable) : - (z.rank : ℝ)/2 ≤ y.slope := by
  have h := eigenvalue_bound_unitary _ _ _ u w.admissible (norm_uniformizer_lt_one K).le
    (Irr.eigenvalue_cut c (uniformizer K))
  rw [LocalChar.norm_apply, ← Irr.rank_mul_slope] at h
  by_contra! n
  refine h.not_gt (Real.rpow_lt_rpow_of_exponent_gt (LocalChar.modulus_pos ..) ?_ ?_)
  · rw [modulus_uniformizer, NNReal.coe_inv, NNReal.coe_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast one_lt_resCard K)
  · linarith [mul_lt_mul_of_pos_left n (show 0 < (y.rank : ℝ) by exact_mod_cast hp)]

private lemma calc_series (t : ℝ) :
    constituents (series P t) = (x.toIrr.nu ((-t:ℝ):ℂ)).cross (x.toIrr.nu t) := by
  rw [series,calc_cross (itw x _) (itw x _),oft,oft]

private lemma some_reducible : ∃ t, ¬(series P t).Irred := by
  by_contra! h
  let t : ℝ := x.toIrr.rank / 2 + 1
  have u := (Irr.isIso_ofRep (h t)).unitarizable_iff.mpr (unitary x h t)
  have d := constituents_irred (h t)
  rw [calc_series, ← packet_pair] at d
  have b := bound (c := (Irr.lies_of_packet_eq d).cut_pair) (by exact x.pos) (u := u)
  rw [Irr.slope_nu _ x.pos, UPCusp.slope_toIrr, Complex.ofReal_re] at b
  change - (x.toIrr.rank : ℝ)/2 ≤ 0 + - (x.toIrr.rank / 2 + 1 : ℝ) at b
  linarith

private lemma shift_defect {y z : Letter K}
    (d : (y.toIrr.cross z.toIrr).card ≠ 1) (r : ℝ) :
    ((y.shift r).toIrr.cross (z.shift r).toIrr).card ≠ 1 := by
  let χ := LocalChar.normPow K r
  change ¬(constituents (prod y.toIrr.rep z.toIrr.rep)).card = 1 at d
  rw [← irred_iff_card_constituents, ← SmRep.irred_detTwist_iff χ,
    (twist_prodAt rfl _ _ χ).irred_iff, irred_iff_card_constituents,
    calc_cross (y.toIrr.irred.detTwist χ) (z.toIrr.irred.detTwist χ),
    ← Irr.twist_ofRep y.toIrr.irred, ← Irr.twist_ofRep z.toIrr.irred,
    Irr.ofRep_rep, Irr.ofRep_rep] at d
  rw [Letter.toIrr_shift, Letter.toIrr_shift]
  exact d

private lemma exists_shift :
    ∃ y : Letter K, y.base = x ∧ (y.toIrr.cross (y.shift 1).toIrr).card ≠ 1 := by
  obtain ⟨t,d⟩ := some_reducible x
  rw [irred_iff_card_constituents, calc_series] at d
  let y : Letter K := ⟨x,-t⟩
  let z : Letter K := ⟨x,t⟩
  change ¬ (y.toIrr.cross z.toIrr).card = 1 at d
  by_cases h : y.shift 1 = z
  · exact ⟨y,rfl,by rw [h]; exact d⟩
  have k : z.shift 1 = y := not_not.mp (fun k => d (Letter.cross_card_one h k))
  exact ⟨z,rfl,by rw [k, HopfTheory.cross_comm]; exact d⟩

theorem stringTheory_of (K : Type) [NontriviallyNormedField K] [PacketTheory K] :
    StringTheory K where
  defect z := by
    obtain ⟨y,h,d⟩ := exists_shift z.base
    let r := z.exp - y.exp
    have d' := shift_defect d r
    have e : y.shift r = z := Letter.ext h (by simp [r])
    have e' : (y.shift 1).shift r = z.shift 1 := Letter.ext h (by
      simp only [Letter.exp_shift,r]
      ring)
    rwa [e,e'] at d'

end OAI.NumberTheory.Langlands.BZ

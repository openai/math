module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round.Unram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame

/-!
# Drowning tame ramification

Pair a cocycle with a local Kummer class measuring ramification
modulo n. Their joint image on inertia is cyclic generated at a
tame generator. Hence the Kummer kernel knows both.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
open CategoryTheory Common CRep


variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    [LocalFld F] [LocalFld E] [NormedAlgebra F E]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
    {M N : CRep ℤ (GalAbs F)}

abbrev orderVal (π : Additive Fˣ) := (LocalFld.ord F π.toMul).toAdd

lemma orderVal_nsmul (π : Additive Fˣ) (n : ℕ) :
    orderVal (n • π) = n * orderVal π := by
  simp [orderVal]

lemma orderVal_surjective : Function.Surjective (orderVal (F := F)) := by
  intro a
  obtain ⟨π,h⟩ := LocalFld.ord_surjective F (Multiplicative.ofAdd a)
  exact ⟨Additive.ofMul π, congrArg Multiplicative.toAdd h⟩

lemma orderVal_cmp (π x : Additive Fˣ) (n : ℕ) :
    orderVal π = n * orderVal x ↔ ‖(π.toMul : F)‖ = ‖(x.toMul : F)‖ ^ n := by
  rw [← orderVal_nsmul]
  unfold orderVal
  rw [Multiplicative.toAdd.injective.eq_iff, LocalFld.ord_eq]
  simp

lemma ur_mu (π : Additive Fˣ) {n : ℕ} [NeZero n] (hn : ‖(n : F)‖ = 1) :
    UR (muRep.kummer F n π) ↔ (n : ℤ) ∣ orderVal π := by
  rw [UR, muRep.unram_kummer hn]
  constructor
  · rintro ⟨x,hx⟩
    have : x ≠ 0 := by rintro rfl; simp [NeZero.ne n] at hx
    exact ⟨_, (orderVal_cmp π (Additive.ofMul (Units.mk0 x this)) n).mpr hx⟩
  · rintro ⟨i,hi⟩
    obtain ⟨x,rfl⟩ := orderVal_surjective (F := F) i
    exact ⟨_, (orderVal_cmp ..).mp hi⟩

lemma ur_mu_multiple (π : Additive Fˣ) (hπ : orderVal π = 1)
    {n : ℕ} [NeZero n] (hn : ‖(n : F)‖ = 1) (k : ℕ) :
    UR (k • muRep.kummer F n π) ↔ n ∣ k := by
  rw [← map_nsmul, ur_mu _ hn, orderVal_nsmul, hπ, mul_one, Int.natCast_dvd_natCast]

lemma ur_mu_pull (π : Additive Fˣ) (hπ : orderVal π = 1)
    {n : ℕ} [NeZero n] (hn : ‖(n : F)‖ = 1) :
    UR (pull i _ (muRep.kummer F n π)) ↔ n ∣ localRam F E := by
  have hne : ‖(n : E)‖ = 1 := by rw [← map_natCast (algebraMap F E), norm_algebraMap', hn]
  have he : orderVal (mapAddUnits F E π) = localRam F E := by
    change (LocalFld.ord E (Units.map _ π.toMul)).toAdd = _
    rw [LocalFld.ord_algebraMap, toAdd_pow, nsmul_eq_mul, show (LocalFld.ord F _).toAdd = _ from hπ,
      mul_one]
  rw [← Int.natCast_dvd_natCast, ← he, ← ur_mu _ hne, ← muRep.alongH1_kummer i,
    muRep.alongH1, mapH1_eq, LinearMap.comp_apply]
  unfold UR
  rw [← ker_h1Congr (asIso (muRep.along n i)) (pull i _ _)]
  rfl

variable (p : Nat.Primes) (t : ℕ)

private lemma wild_vanish (hp : ‖(p.val : F)‖ = 1)
    [DiscreteTopology M] (hM : Mild M) (hn : KilledBy (p.val ^ t) M)
    (z : M.Z1) (σ : GalAbs F) (hσ : σ ∈ localInertia F) (hw : σ ∈ localWild F) :
    z σ = 0 := by
  have hp' : (p.val : LocalRes F) ≠ 0 := by
    rw [← map_natCast (IsLocalRing.residue (LocalInt F))]
    refine ((LocalInt.isUnit_iff.mpr ?_).map _).ne_zero
    simpa using hp
  obtain ⟨m,hm,he⟩ := exists_pow_wild hp' hw (S := {σ | z σ = 0})
    ((z.continuous.tendsto 1).eventually (p := fun x => x = 0) (by simp [nhds_discrete]))
  have h (k : ℕ) : z (σ ^ k) = k • z σ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Z1.mul, show M.ρ σ = 1 from hM hσ, ih, succ_nsmul', Module.End.one_apply]
  have he' : addOrderOf (z σ) ∣ m :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((h m).symm.trans he)
  have hc := (Padic.norm_natCast_eq_one_iff.mp hm).pow_left t
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hn (z σ))) he'
  rwa [hc.gcd_eq_one, addOrderOf_dvd_iff_nsmul_eq_zero, one_smul] at hd

private lemma cyclic_pair (hp : ‖(p.val : F)‖ = 1)
    [DiscreteTopology M] (hM : Mild M) (hm : KilledBy (p.val ^ t) M)
    [DiscreteTopology N] (hN : Mild N) (hn : KilledBy (p.val ^ t) N)
    (x : M.Z1) (y : N.Z1) :
    ∃ τ ∈ localInertia F, ∀ σ ∈ localInertia F,
      ∃ k : ℤ, x σ = k • x τ ∧ y σ = k • y τ := by
  obtain ⟨τ,hτ,ht⟩ := exists_tame_generator (localInertia F) le_rfl (isClosed_localInertia F)
  refine ⟨τ,hτ,?_⟩
  let f (σ : GalAbs F) := (x σ,y σ)
  have e {σ} (hσ : σ ∈ localInertia F) (s) : f (σ * s) = f σ + f s := by
    unfold f
    rw [Z1.mul,Z1.mul,show M.ρ σ = 1 from hM hσ, show N.ρ σ = 1 from hN hσ]; rfl
  have e0 : f 1 = 0 := Prod.ext x.one y.one
  let C := AddSubgroup.zmultiples (f τ)
  let S : Subgroup (GalAbs F) := {
    carrier := (localInertia F : Set (GalAbs F)) ∩ f ⁻¹' C
    one_mem' := ⟨(localInertia F).one_mem,show f 1 ∈ C from e0.symm ▸ C.zero_mem⟩
    mul_mem' := fun {σ s} h k =>
      ⟨(localInertia F).mul_mem h.1 k.1, show f (σ*s) ∈ C by rw [e h.1]; exact C.add_mem h.2 k.2⟩
    inv_mem' := by
      intro σ h
      refine ⟨(localInertia F).inv_mem h.1, show f σ⁻¹ ∈ C from ?_⟩
      rw [← neg_add_cancel_left (f σ) (f σ⁻¹), ← e h.1, mul_inv_cancel,e0,add_zero]
      exact C.neg_mem h.2
  }
  have hs : localInertia F ≤ S := by
    apply ht
    · exact (isClosed_localInertia F).inter
        ((isClosed_discrete _).preimage (x.continuous.prodMk y.continuous))
    · exact ⟨hτ, AddSubgroup.mem_zmultiples _⟩
    · intro σ h
      refine ⟨h.1,show f σ ∈ C from ?_⟩
      have hz : f σ = 0 := Prod.ext (wild_vanish p t hp hM hm x σ h.1 h.2)
        (wild_vanish p t hp hN hn y σ h.1 h.2)
      exact hz.symm ▸ C.zero_mem
  intro σ hσ
  obtain ⟨k,hk⟩ := show f σ ∈ C from (hs hσ).2
  exact ⟨k, congrArg Prod.fst hk.symm, congrArg Prod.snd hk.symm⟩

lemma Mild.drown (hp : ‖(p.val : F)‖ = 1) [DiscreteTopology M]
    (hM : Mild M) (hm : KilledBy (p.val ^ t) M)
    (he : p.val ^ t ∣ localRam F E) (x : M.H1) :
    UR (pull i M x) := by
  obtain ⟨x,rfl⟩ := H1.mk_surjective x
  let n := p.val ^ t
  have : NeZero n := inferInstanceAs (NeZero (p.val ^ t))
  have hn : ‖(n : F)‖ = 1 := by simp [n,hp]
  obtain ⟨π,hπ⟩ := orderVal_surjective (F := F) 1
  obtain ⟨y,hy⟩ := H1.mk_surjective (muRep.kummer F n π)
  have hN : Mild (muRep F n) := by
    intro σ hσ
    obtain ⟨h, _⟩ := (H1.mem_ker ..).mp
      (((ur_mu_multiple π hπ hn n).mpr dvd_rfl) hσ)
    exact h
  obtain ⟨τ,hτ,h⟩ := cyclic_pair p t hp hM hm hN (muRep.killedBy F n) x y
  have hdr : n ∣ addOrderOf (y τ) := by
    rw [← ur_mu_multiple π hπ hn, ← hy, ← map_nsmul, UR, H1.ker_mk]
    intro σ hσ
    obtain ⟨k,_,e⟩ := h σ hσ
    refine ⟨hN hσ,?_⟩
    rw [Z1.nsmul_apply, e, smul_comm, addOrderOf_nsmul_eq_zero, zsmul_zero]
  have hy' := (ur_mu_pull i π hπ hn).mpr he
  rw [← hy, UR,pull,ker_restH1,H1.ker_mk] at hy'
  rw [UR,pull,ker_restH1,H1.ker_mk]
  intro σ hσ
  have hs := (restrict_mem_localInertia i σ).mpr hσ
  obtain ⟨k,kx,ky⟩ := h _ hs
  refine ⟨hM hs,kx.trans (addOrderOf_dvd_iff_zsmul_eq_zero.mp ?_)⟩
  exact (Int.natCast_dvd_natCast.mpr
    ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hm _)).trans hdr)).trans
    (addOrderOf_dvd_iff_zsmul_eq_zero.mpr (ky.symm.trans (hy' hσ).2))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round

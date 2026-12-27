module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round.Focus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter

/-!
# Frobenius values under corestriction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
open CategoryTheory Common CRep


section
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {M N : CRep ℤ G}

/-- Value of a class, when coefficients trivial. -/
abbrev Plain.atσ (h : Plain M) (σ) := M.evalH1 σ (h σ)

lemma Plain.at_nat (h : Plain M) (k : Plain N) (f : M ⟶ N) (x : M.H1) (σ) :
    k.atσ σ (f.H1 x) = f (h.atσ σ x) := by cases x; rfl

lemma Plain.at_rest (h : Plain M) (φ : H →ₜ* G) (x : M.H1) (σ) :
    (h.res φ).atσ σ (M.restH1 φ x) = h.atσ (φ σ) x := by cases x; rfl

end

variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    [LocalFld F] [LocalFld E] [NormedAlgebra F E]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
    {M N : CRep ℤ (GalAbs F)}

/-- Unramified coefficients. -/
def Mild (M : CRep ℤ (GalAbs F)) : Prop := localInertia F ≤ M.ρ.ker

/-- Unramified class (and coefficients). -/
def UR (x : M.H1) : Prop := localInertia F ≤ x.ker

lemma Plain.mild (h : Plain M) : Mild M := fun σ _ => h σ

lemma UR.pull {x : M.H1} (hx : UR x) : UR (pull i M x) := by
  rw [UR, Round.pull, ker_restH1]
  intro σ hσ
  change GalAbs.restrict i σ ∈ x.ker
  exact hx (localDegreeMap_eq_one_iff.mp (by
    rw [localDegreeMap_restrict, localDegreeMap_eq_one_iff.mpr hσ, one_pow]))

lemma Plain.at_inertia (h : Plain M) {x : M.H1} (hx : UR x)
    {σ} (hσ : σ ∈ localInertia F) : h.atσ σ x = 0 :=
  ((x.mem_ker σ).mp (hx hσ)).choose_spec

lemma UR.map {x : M.H1} (hx : UR x) (f : M ⟶ N) (h : Mild N) : UR (f.H1 x) := by
  cases x with
  | mk z =>
    rw [UR, H1.ker_mk] at hx
    rw [Hom.H1_mk, UR, H1.ker_mk]
    intro σ hσ
    rw [Z1.mem_ker, Hom.Z1_apply, ((z.mem_ker _).mp (hx hσ)).2, map_zero]
    exact ⟨h hσ,rfl⟩

lemma Plain.exists_ur (h : Plain M) (m : M) {n : ℕ} [NeZero n] (hm : n • m = 0) :
    ∃ x : M.H1, UR x ∧ ∀ σ k, localDegreeMap F σ = ZHat.gen ^ (k : ℕ) →
      h.atσ σ x = k • m := by
  let a : ℤ →+ M := AddMonoidHom.mk' (· • m) (fun i j => add_zsmul m i j)
  let b := ZMod.lift n ⟨a, (natCast_zsmul ..).trans hm⟩
  let d := ZHat.evalMul ⟨n, NeZero.pos n⟩
  let d' := d.comp (localDegreeMap F)
  let z : M.Z1 := .mk (fun σ => b (d' σ).toAdd)
    ((continuous_of_discreteTopology (f := fun t : Multiplicative (ZMod n) =>
      b t.toAdd)).comp d'.continuous)
    (fun σ τ => by rw [map_mul, h.ap]; exact map_add b _ _)
  have e (σ) (k : ℕ) (hk : localDegreeMap F σ = ZHat.gen ^ k) :
      z σ = k • m := by
    change b (d (localDegreeMap F σ)).toAdd = _
    rw [hk, map_pow]
    have : (d ZHat.gen).toAdd = 1 := rfl
    rw [toAdd_pow, this, nsmul_one, ← Int.cast_natCast]
    exact (ZMod.lift_coe ..).trans (natCast_zsmul ..)
  refine ⟨H1.mk z, ?_, e⟩
  rw [UR,H1.ker_mk]
  intro σ hσ
  exact ⟨h σ, (e _ 0 (by rw [localDegreeMap_eq_one_iff.mpr hσ, pow_zero])).trans (zero_smul ..)⟩

lemma Plain.ext_frob [T2Space M] (h : Plain M) {x y : M.H1}
    (hx : UR x) (hy : UR y)
    (he : h.atσ (localFrob F) x = h.atσ (localFrob F) y) : x = y := by
  obtain ⟨x,rfl⟩ := H1.mk_surjective x
  obtain ⟨y,rfl⟩ := H1.mk_surjective y
  apply congrArg H1.mk
  ext σ
  exact σ.local_induction (P := fun τ => x τ = y τ)
    (fun _ hσ => (h.at_inertia hx hσ).trans (h.at_inertia hy hσ).symm) he
    (fun τ υ hτ hυ => by rw [Z1.mul,Z1.mul,hτ,hυ])
    (isClosed_eq x.continuous y.continuous)

variable [FiniteDimensional F E]

private lemma eval_core [T2Space M] (h : Plain M) (x : (over i M).H1)
    (hx : UR x) (b : M)
    (hb : (h.res _).atσ (localFrob E) x = localDeg F E • b)
    {n : ℕ} [NeZero n] (hn : n • b = 0) :
    h.atσ (localFrob F) (tr i M x) =
      localRam F E • ((h.res _).atσ (localFrob E) x : M) := by
  obtain ⟨y,hy,e⟩ := h.exists_ur b hn
  have : x = pull i M y :=
    (h.res _).ext_frob hx (hy.pull i) (hb.trans ((h.at_rest _ _ _).trans
      (e _ _ (by rw [localDegreeMap_restrict, localDegreeMap_frob]))).symm)
  rw [hb, this, tr_pull, map_nsmul, ← mul_smul, localRam_mul_localDeg,
    e _ 1 (by rw [localDegreeMap_frob, pow_one]), one_smul]

lemma Plain.at_tr [Finite M] [DiscreteTopology M] (h : Plain M)
    {x : (over i M).H1} (hx : UR x) :
    h.atσ (localFrob F) (tr i M x) =
      localRam F E • ((h.res _).atσ (localFrob E) x : M) := by
  -- Test by Q/Z so we can divide by the residue degree.
  let a : M := (h.res _).atσ (localFrob E) x
  apply sub_eq_zero.mp
  apply QModZ.eq_zero
  intro χ
  rw [map_sub, map_nsmul, sub_eq_zero]
  let b := DivisibleBy.div (χ a) (localDeg F E : ℤ)
  have hb : χ a = localDeg F E • b :=
    (DivisibleBy.div_cancel (χ a) (Int.natCast_ne_zero.mpr (NeZero.ne _))).symm.trans
      (natCast_zsmul ..)
  have hn : (Nat.card M * localDeg F E) • b = 0 := by
    rw [mul_smul, ← hb, ← map_nsmul, card_nsmul_eq_zero', map_zero]
  let W : CRep ℤ (GalAbs F) := .discrete
    (Representation.trivial _ _ QModZ) (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
  have hw : Plain W := fun _ => rfl
  let f := h.hom hw χ
  change f _ = localRam F E • (f.res (GalAbs.restrict i) ((h.res _).atσ (localFrob E) x) : W)
  rw [← h.at_nat hw f, tr_nat, ← (h.res _).at_nat (hw.res _) (f.res _)]
  refine eval_core i hw _ (hx.map _ (hw.res _).mild) b ?_ hn
  exact ((h.res _).at_nat (hw.res _) (f.res _) _ _).trans hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round

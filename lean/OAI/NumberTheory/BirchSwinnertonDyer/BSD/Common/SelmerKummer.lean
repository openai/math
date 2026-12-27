module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.H1Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Completion

/-!
# Kummer theory, integral

With coefficients in the Tate module.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS
open CategoryTheory CRep

variable {K : Type} [Field K] (G : GS K) (p : Nat.Primes)

section LFT
variable [G.LocallyFiniteType]

lemma galProj_natural_H1 {H : GS K} [H.LocallyFiniteType] (u : G ⟶ H)
    (n : ℕ) (c : (G.TpRep p).H1) :
    (H.galProj p n).H1 ((u.onTpRep p).H1 c) =
      (u.onGalPts.ctorsP p n).H1 ((G.galProj p n).H1 c) := by
  cases c; rfl


lemma galProj_lower_H1 {m n : ℕ} (h : m ≤ n) (c : (G.TpRep p).H1) :
    (G.galPts.ctorsLower p h).H1 ((G.galProj p n).H1 c) =
      (G.galProj p m).H1 c :=
  G.galPts.ctorsLower_H1_tateProj p h c

end LFT

variable [CharZero K] [G.FiniteType] [G.IsSmooth]

lemma galProj_H1_jointly_injective (c c' : (G.TpRep p).H1)
    (h : ∀ n, (G.galProj p n).H1 c = (G.galProj p n).H1 c') :
    c = c' :=
  G.galPts.tateProj_H1_jointly_injective p c c' h

lemma galProj_H1_lift (c : ∀ n, (G.torsGalP p n).H1)
    (h : ∀ n, (G.galPts.ctorsLower p (Nat.le_succ n)).H1 (c (n + 1)) = c n) :
    ∃ x, ∀ n, (G.galProj p n).H1 x = c n :=
  G.galPts.tateProj_H1_lift p c h

variable [G.GeomConnected]

lemma exists_kummerCompletion :
    ∃ f : PadicCompletion p (G.pts K) →ₗ[ℤ_[p]] (G.TpRep p).H1,
      ∀ n x, (G.galProj p n).H1 (f x) = G.kummerPow p n (PadicCompletion.eval n x) := by
  choose f hf using fun x => G.galProj_H1_lift p
    (fun n => G.kummerPow p n (PadicCompletion.eval n x))
    (fun n => by rw [kummerPow_lower, PadicCompletion.desc_eval])
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, fun n x => hf x n⟩
  · intro x y
    exact G.galProj_H1_jointly_injective p _ _ fun n => by simp [hf]
  · intro a x
    exact G.galProj_H1_jointly_injective p _ _ fun n => by simp [hf]

/-- Completed Kummer map. -/
def kummerCompletion :
    PadicCompletion p (G.pts K) →ₗ[ℤ_[p]] (G.TpRep p).H1 :=
  (G.exists_kummerCompletion p).choose

lemma kummerCompletion_proj (n : ℕ) (x : PadicCompletion p (G.pts K)) :
    (G.galProj p n).H1 (G.kummerCompletion p x) =
      G.kummerPow p n (PadicCompletion.eval n x) :=
  (G.exists_kummerCompletion p).choose_spec n x

lemma kummerCompletion_injective : Function.Injective (G.kummerCompletion p) := by
  intro x y h
  apply PadicCompletion.ext
  intro n
  apply G.kummerPow_injective p n
  rw [← kummerCompletion_proj, ← kummerCompletion_proj, h]

lemma mem_range_kummerCompletion (c : (G.TpRep p).H1) :
    c ∈ (G.kummerCompletion p).range ↔ ∀ n, (G.galProj p n).H1 c ∈ (G.kummerPow p n).range := by
  constructor
  · rintro ⟨x, rfl⟩ n
    exact ⟨_, (G.kummerCompletion_proj p n x).symm⟩
  · intro h
    choose x hx using h
    have hx' {m n : ℕ} (e : m ≤ n) : ModPow.desc e (x n) = x m := by
      apply G.kummerPow_injective p m
      rw [← kummerPow_lower, hx, galProj_lower_H1, hx]
    refine ⟨.mk x @hx', G.galProj_H1_jointly_injective p _ _ fun n => ?_⟩
    rw [kummerCompletion_proj, PadicCompletion.eval_mk, hx]

/-- Kummer map at p. -/
def kummer : G.pts K →+ (G.TpRep p).H1 :=
  (G.kummerCompletion p).toAddMonoidHom.comp (PadicCompletion.of p)

lemma kummerCompletion_of (x : G.pts K) :
    G.kummerCompletion p (PadicCompletion.of p x) = G.kummer p x := rfl

lemma kummer_proj (n : ℕ) (x : G.pts K) :
    (G.galProj p n).H1 (G.kummer p x) = G.kummerPow p n (ModPow.mk p n x) := by
  rw [← kummerCompletion_of, kummerCompletion_proj, PadicCompletion.eval_of]

section Natural
variable {H : GS K} [H.FiniteType] [H.IsSmooth] [H.GeomConnected]

lemma kummerCompletion_natural (u : G ⟶ H) (x : PadicCompletion p (G.pts K)) :
    (u.onTpRep p).H1 (G.kummerCompletion p x) =
      H.kummerCompletion p (PadicCompletion.map p (u.onPts _) x) := by
  apply H.galProj_H1_jointly_injective p
  intro n
  rw [galProj_natural_H1, kummerCompletion_proj, kummerCompletion_proj,
    PadicCompletion.eval_map, kummerPow_natural]

lemma kummer_natural (u : G ⟶ H) (x : G.pts K) :
    (u.onTpRep p).H1 (G.kummer p x) = H.kummer p (u.onPts _ x) := by
  rw [← kummerCompletion_of, kummerCompletion_natural,
    PadicCompletion.map_of, kummerCompletion_of]

end Natural

lemma exists_kummer_cocycle (x : G.pts K) (t : ℕ → G.pts (AlgebraicClosure K))
    (h0 : t 0 = G.extend K (AlgebraicClosure K) x)
    (hp : ∀ n, (p : ℕ) • t (n + 1) = t n) :
    ∃ z : (G.TpRep p).Z1, ∀ σ n, z σ n = σ • t n - t n := by
  have hex (n : ℕ) : ∃ z : (G.torsGalP p n).Z1, ∀ σ,
      G.galPtsEquiv (z σ) = σ • t n - t n := by
    exact G.exists_kummerMod_cocycle _ x (t n) (by
      induction n with
      | zero => rw [pow_zero, one_smul, h0]
      | succ n ih => rw [pow_succ, mul_smul, hp, ih])
  choose z hz using hex
  have hz' (n : ℕ) : (G.galPts.ctorsLower p (Nat.le_succ n)).Z1 (z (n + 1)) = z n := by
    refine Z1.ext fun σ => Subtype.ext (G.galPtsEquiv.injective ?_)
    rw [Hom.Z1_apply, ctorsLower_val, show n.succ - n = 1 by omega,
      pow_one, map_nsmul, hz, smul_sub, smul_comm (p : ℕ), hp, hz]
  obtain ⟨y, hy⟩ := G.galPts.tateProj_Z1_lift p z hz'
  exact ⟨y, fun σ n => by
    have h := hz n σ
    rw [← hy] at h
    exact h⟩

lemma kummer_eq_mk (x : G.pts K) (z : (G.TpRep p).Z1) (hz : G.IsKummer p x z) :
    G.kummer p x = H1.mk z :=
  G.galProj_H1_jointly_injective p _ _ fun n => by
    rw [kummer_proj, Hom.H1_mk]
    exact (G.kummerPow_mk_eq_iff ..).mpr (hz.proj n)

lemma exists_isKummer (x : G.pts K) :
    ∃ z : (G.TpRep p).Z1, G.IsKummer p x z := by
  obtain ⟨t, h0, hp⟩ := Tate.division_sequence (G.surjective_nsmul_ac p)
    (G.extend K (AlgebraicClosure K) x)
  obtain ⟨z, hz⟩ := G.exists_kummer_cocycle p x t h0 hp
  exact ⟨z, t, h0, hp, hz⟩

lemma kummer_eq_mk_iff (x : G.pts K) (z : (G.TpRep p).Z1) :
    G.kummer p x = H1.mk z ↔ G.IsKummer p x z := by
  refine ⟨fun h => ?_, G.kummer_eq_mk p x z⟩
  obtain ⟨z', hz'⟩ := G.exists_isKummer p x
  obtain ⟨a, ha⟩ := (H1.mk_eq_mk_iff _ _).mp (h.symm.trans (G.kummer_eq_mk p x z' hz'))
  rw [← sub_add_cancel z z', ← ha]
  have h := (isKummer_coboundary a).add hz'
  rw [zero_add] at h
  exact h

lemma isKummer_iff (x : G.pts K) (z : GalAbs K → G.Tp p) :
    G.IsKummer p x z ↔
      ∃ z' : (G.TpRep p).Z1, (∀ σ, z' σ = z σ) ∧ G.kummer p x = H1.mk z' := by
  constructor
  · rintro ⟨t, h0, hp, hz⟩
    obtain ⟨z', hz'⟩ := G.exists_kummer_cocycle p x t h0 hp
    exact ⟨z', fun σ => Tate.ext fun n => (hz' σ n).trans (hz σ n).symm,
      G.kummer_eq_mk p x z' ⟨t, h0, hp, hz'⟩⟩
  · rintro ⟨z', hz, hx⟩
    rw [← funext hz]
    exact (G.kummer_eq_mk_iff p x z').mp hx

end BSD.Common.GS

namespace BSD.Common.CRep
variable {G : Type} [Group G] [TopologicalSpace G] (M : CRep ℤ G) (p : Nat.Primes)

lemma nsmul_ctorsP_H1 (n : ℕ) (c : (M.ctorsP p n).H1) :
    (p : ℕ) ^ n • c = 0 := by
  cases c with
  | mk z =>
    rw [← map_nsmul]
    have h : (p : ℕ) ^ n • z = 0 := Z1.ext fun _ => ntors.smul _
    rw [h, map_zero]

variable [DiscreteTopology M]

/-- The natural map H¹(T(M)) → T(H¹(M)). -/
def tateObs : (M.tate p).H1 →ₗ[ℤ_[p]] Tate p M.H1 := by
  let f : (M.tate p).H1 →+ Tate p M.H1 := {
    toFun := fun c => {
      seq n := M.ctorsObs p n ((M.tateProj p n).H1 c)
      zero' := by
        have h := M.nsmul_ctorsP_H1 p 0 ((M.tateProj p 0).H1 c)
        rw [pow_zero, one_smul] at h
        rw [h, map_zero]
      step' n := by
        rw [← ctorsLower_H1_tateProj M p (Nat.le_succ n), ctorsObs_lower]
        simp
    }
    map_zero' := Tate.ext fun n => by
      change M.ctorsObs p n ((M.tateProj p n).H1 0) = 0
      simp
    map_add' := fun x y => Tate.ext fun n => by
      change M.ctorsObs p n ((M.tateProj p n).H1 (x+y)) = _
      rw [map_add, map_add]
      rfl
  }
  refine { __ := f, map_smul' := fun a x => Tate.ext fun n => ?_ }
  exact congrArg Subtype.val
    (ModPow.map_smul_of_torsion ((Tate.proj n).comp f) n (fun _ => ntors.smul _) a x)

lemma tateObs_apply (c : (M.tate p).H1) (n : ℕ) :
    M.tateObs p c n = M.ctorsObs p n ((M.tateProj p n).H1 c) := rfl

end BSD.Common.CRep

namespace BSD.Common.GS
open CRep

variable {K : Type} [Field K] (G : GS K) (p : Nat.Primes)

/-- Obstruction map to the Tate module of H¹-of-points. -/
def kummerObs [G.LocallyFiniteType] :
    (G.TpRep p).H1 →ₗ[ℤ_[p]] Tate p G.galPts.H1 :=
  G.galPts.tateObs p

lemma kummerObs_apply [G.LocallyFiniteType] (c : (G.TpRep p).H1) (n : ℕ) :
    G.kummerObs p c n = G.galPts.ctorsObs p n ((G.galProj p n).H1 c) := rfl

variable [CharZero K] [G.FiniteType] [G.IsSmooth] [G.GeomConnected]

lemma kummerCompletion_exact : Function.Exact (G.kummerCompletion p) (G.kummerObs p) := by
  intro c
  change _ ↔ _ ∈ (G.kummerCompletion p).range
  rw [mem_range_kummerCompletion]
  constructor
  · intro h n
    exact (G.kummerPow_exact p n _).mp (DFunLike.congr_fun h n)
  · intro h
    exact Tate.ext fun n => (G.kummerPow_exact p n _).mpr (h n)

/-- The image of the completed Kummer map is saturated. -/
lemma smul_mem_range_kummerCompletion {a : ℤ_[p]} (ha : a ≠ 0) (c : (G.TpRep p).H1) :
    a • c ∈ (G.kummerCompletion p).range ↔ c ∈ (G.kummerCompletion p).range := by
  change a • c ∈ Set.range (G.kummerCompletion p) ↔ c ∈ Set.range (G.kummerCompletion p)
  rw [← G.kummerCompletion_exact, ← G.kummerCompletion_exact, map_smul,
    smul_eq_zero, or_iff_right ha]

lemma kummerObs_surjective : Function.Surjective (G.kummerObs p) := by
  intro t
  let X (n : ℕ) := {c : (G.torsGalP p n).H1 // G.galPts.ctorsObs p n c = t n}
  have hex (n : ℕ) : Nonempty (X n) := by
    obtain ⟨c, hc⟩ := (G.kummerPow_obs_exact p n _).mp (t.pow_smul n)
    exact ⟨⟨c, hc⟩⟩
  have step (n : ℕ) (c : X n) : ∃ d : X (n + 1),
      (G.galPts.ctorsLower p (Nat.le_succ n)).H1 d = c := by
    obtain ⟨d⟩ := hex (n + 1)
    obtain ⟨x, hx⟩ := (G.kummerPow_exact p n
      (c.val - (G.galPts.ctorsLower p (Nat.le_succ n)).H1 d)).mp (by
        rw [map_sub, ctorsObs_lower, d.prop, c.prop]
        simp)
    obtain ⟨x, rfl⟩ := ModPow.desc_surjective (Nat.le_succ n) x
    exact ⟨⟨G.kummerPow p (n + 1) x + d, by
      rw [map_add, (G.kummerPow_exact p _).apply_apply_eq_zero, zero_add, d.prop]⟩, by
        simp only [map_add, kummerPow_lower, hx, sub_add_cancel]⟩
  choose f hf using step
  let c : ∀ n, X n := Nat.rec (hex 0).some f
  obtain ⟨y, hy⟩ := G.galProj_H1_lift p (fun n => (c n).val) (fun n => hf n (c n))
  exact ⟨y, Tate.ext fun n => by rw [kummerObs_apply, hy]; exact (c n).prop⟩

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer

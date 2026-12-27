module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog

/-!
# Two-Selmer classes

Here it is convenient simply to use the inverse image of Sha, together with
the local iff. This way the square class test needs no integral-limit or
ramification-constrained Selmer formulations. Finiteness is known at this
level.

Also here: counts Kummer images over number fields and over p-adic
completions of the rationals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two
open Common CRep
open CategoryTheory Function

variable {K : Type} [Field K] (A : AV K)

/-- Galois H¹ of geometric two-torsion. -/
abbrev Classes :=
  (A.torsGal 2).H1

namespace Classes

def obs : Classes A →+ A.galPts.H1 :=
  (A.galPts.ctorsIncl 2).H1.toAddMonoidHom

section Restriction

variable {L : Type} [Field L] [Algebra K L]
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

def restrict : Classes A →+ Classes (A.bc (algebraMap K L)) :=
  (mapH1 (GalAbs.restrict i) ((A.galPtsRes i).ctors 2)).toAddMonoidHom

lemma obs_restrict (c : Classes A) :
    obs _ (restrict A i c) = A.galResH1 i (obs A c) := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective c
  rfl

end Restriction

section Kummer

variable [CharZero K]

lemma obs_eq_zero (c : Classes A) :
    obs A c = 0 ↔ c ∈ (A.kummerMod 2).range :=
  A.kummerMod_exact 2 c

/-- In particular to move points over local fields away from
two-torsion when testing Selmer conditions. -/
lemma off_two [Infinite (A.pts K)] (c : Classes A) (hc : obs A c = 0) :
    ∃ P : A.pts K, 2 • P ≠ 0 ∧ A.kummerMod 2 P = c := by
  obtain ⟨P, rfl⟩ := (obs_eq_zero A c).mp hc
  by_cases h : 2 • P = 0
  · obtain ⟨Q, hQ⟩ : ∃ Q : A.pts K, (4 : ℕ) • Q ≠ 0 := by
      by_contra! hx
      have := A.finite_ntors (algebraMap K K) 4
      exact @not_finite (A.pts K) _ (Finite.of_surjective
        (Subtype.val : ntors (A.pts K) 4 → _) (fun x => ⟨⟨x, hx x⟩, rfl⟩))
    refine ⟨P + 2 • Q, ?_, ?_⟩
    · rw [smul_add, h, zero_add, ← mul_smul]
      exact hQ
    · rw [map_add, (A.kummerMod_eq_zero_iff ..).mpr ⟨Q, rfl⟩, add_zero]
  · exact ⟨P, h, rfl⟩

end Kummer

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

lemma card_range {D G : Type} [AddCommGroup D] [AddCommGroup G] (f : D →+ G)
    (h : ∀ x, f x = 0 ↔ ∃ y, 2 • y = x) :
    Nat.card f.range = Nat.card (ModPow two 1 D) := by
  rw [← AddSubgroup.index_ker,
    show f.ker = (ModPow.mk two 1).ker by
      ext x
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, h, ModPow.mk_eq_zero]; rfl]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
    (ModPow.mk_surjective _ _)).toEquiv

variable [NumberField K]

lemma card_range_global {G : Type} [AddCommGroup G] (f : A.pts K →+ G)
    (h : ∀ x, f x = 0 ↔ ∃ y, 2 • y = x) :
    Nat.card f.range = 2 ^ A.rank * Nat.card (ntors (A.pts K) 2) := by
  have := A.mordellWeil K
  rw [card_range _ h]
  exact P3.Spanning.card_ModPow two 1 _

lemma card_kummer :
    Nat.card (A.kummerMod 2).range = 2 ^ A.rank * Nat.card (ntors (A.pts K) 2) :=
  card_range_global A _ (A.kummerMod_eq_zero_iff 2)

variable [Places K]

/-- Two-Selmer group. -/
def sel : AddSubgroup (Classes A) :=
  A.sha.comap (obs A)

lemma mem_sel (c : Classes A) :
    c ∈ sel A ↔ ∀ v : Place K, restrict A v.prolong c ∈
      ((A.bc (algebraMap K v.Completion)).kummerMod 2).range := by
  rw [sel, AddSubgroup.mem_comap, A.mem_sha_iff]
  simp_rw [← obs_eq_zero, obs_restrict]

lemma kummer_mem_sel (P : A.pts K) : A.kummerMod 2 P ∈ sel A := by
  rw [sel, AddSubgroup.mem_comap, (obs_eq_zero ..).mpr ⟨P, rfl⟩]
  exact AddSubgroup.zero_mem _

def obstruction : sel A →+ ntors A.Sha 2 := by
  let f : sel A →+ A.Sha :=
    ((obs A).comp (sel A).subtype).codRestrict _ (fun c => c.2)
  refine f.codRestrict _ (fun c => ntors.mem_iff.mpr (Subtype.ext ?_))
  exact (A.kummerMod_ctors_exact 2 _).mpr ⟨_, rfl⟩

lemma obstruction_eq_zero (c) :
    obstruction A c = 0 ↔ c.val ∈ (A.kummerMod 2).range := by
  rw [← Subtype.coe_inj, ← Subtype.coe_inj]
  exact obs_eq_zero A c.val

lemma obstruction_surjective : Surjective (obstruction A) := by
  intro x
  obtain ⟨c, hc⟩ := (A.kummerMod_ctors_exact 2 x.val.val).mp
    (congrArg Subtype.val (ntors.mem_iff.mp x.2))
  change obs A c = _ at hc
  exact ⟨⟨c, show obs A c ∈ A.sha by rw [hc]; exact x.val.2⟩, Subtype.ext (Subtype.ext hc)⟩

lemma card_sel :
    Nat.card (sel A) = Nat.card (A.kummerMod 2).range * Nat.card (ntors A.Sha 2) := by
  let f : A.pts K →+ sel A := (A.kummerMod 2).codRestrict _ (kummer_mem_sel A)
  have he : Exact f (obstruction A) := by
    intro c
    rw [obstruction_eq_zero]
    exact ⟨fun ⟨x, h⟩ => ⟨x, Subtype.ext h⟩, by rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩
  have hk : f.ker = (A.kummerMod 2).ker := by
    ext
    rw [AddMonoidHom.mem_ker, ← Subtype.coe_inj]; rfl
  rw [P3.Spanning.card_range _ _ he (obstruction_surjective A), ← AddSubgroup.index_ker, hk,
    AddSubgroup.index_ker, mul_comm]

lemma finite_sel : Finite (sel A) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_sel, card_kummer]
  have := A.finite_ntors (algebraMap K K) 2
  have : Finite (ntors A.Sha 2) := A.finite_sha_ntors two 1
  exact mul_ne_zero (mul_ne_zero (by positivity) Nat.card_pos.ne') Nat.card_pos.ne'

end Classes

namespace Classes

open AlgebraicGeometry
open scoped Analytic

theorem infinite_points {F : Type} [NontriviallyNormedField F] [CompleteSpace F]
    (B : AV F) (h : B.dim = 1) :
    Infinite (B.pts F) := by
  have hd := B.toGS.smooth_dim
  rw [h] at hd
  obtain ⟨e, he, -⟩ := B.space.exists_chart_one (0 : B.pts F)
  have : Infinite e.target := Set.infinite_coe_iff.mpr <|
    infinite_of_mem_nhds _ (e.open_target.mem_nhds <| e.map_source he)
  exact Infinite.of_injective (fun x : e.target => e.symm x) e.symm.injOn.injective

/-! For abelian varieties of dimension one over ℚ_[p], count local Kummer classes:
work modulo doubles on the group, on the log-kernel and on the
log-image. Crucial (as for the global count): quotient has no
torsion, so the short exact sequence is still exact after taking
mod 2, and the two-torsion lies in the subgroup. -/

section Padic
variable (p : Nat.Primes)

private theorem two_card_modPow {G : Type} [AddCommGroup G]
    (e : G ≃+ ℤ_[p]) :
    Nat.card (ModPow two 1 G) = if p.val = 2 then 2 else 1 := by
  have h2 (x : G) : (∃ y, 2 • y = x) ↔ (2 : ℤ_[p]) ∣ e x := by
    rw [dvd_def, e.surjective.exists]
    apply exists_congr
    intro y
    rw [← e.injective.eq_iff, map_nsmul, two_smul, two_mul, eq_comm]
  split
  next h =>
    let f : G →+ ZMod p := PadicInt.toZMod.toAddMonoidHom.comp e.toAddMonoidHom
    have he (x : G) : f x = 0 ↔ ∃ y, 2 • y = x := by
      rw [h2]
      change PadicInt.toZMod (e x) = 0 ↔ _
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton, show (p.val : ℤ_[p]) = 2 by exact_mod_cast h]
    have surj : Surjective f := (ZMod.ringHom_surjective PadicInt.toZMod).comp e.surjective
    rw [← card_range f he, AddMonoidHom.range_eq_top.mpr surj]
    simpa using h
  next h =>
    have hu : IsUnit (2 : ℤ_[p]) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
        map_ofNat, show (2 : ZMod p) = (↑(2:ℕ)) by simp, ZMod.natCast_eq_zero_iff]
      exact fun hd => h ((Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp hd)
    rw [← card_range (0 : G →+ G) (fun x => by rw [h2]; exact iff_of_true rfl hu.dvd)]
    simp

open P3.Spanning in
private theorem log_card {G : Type} [AddCommGroup G] (f : G →+ ℤ_[p])
    (hs : Surjective f) (hk : Finite f.ker) :
    Nat.card (ModPow two 1 G) =
      (if p.val = 2 then 2 else 1) * Nat.card (ntors G 2) := by
  let P := f.toIntLinearMap.ker
  let e : (G ⧸ P) ≃ₗ[ℤ] ℤ_[p] :=
    f.toIntLinearMap.quotKerEquivOfSurjective hs
  have : Module.IsTorsionFree ℤ (G ⧸ P) :=
    ⟨fun _ h _ _ hx => e.injective (smul_right_injective _ h.ne_zero (by
      simp only [← map_smul]
      exact congrArg e hx))⟩
  have h : ∀ x : ntors G 2, x.val ∈ P := by
    intro x
    have hx := congrArg f (ntors.mem_iff.mp x.property)
    rw [map_nsmul, two_smul, ← two_mul, map_zero, mul_eq_zero] at hx
    exact hx.resolve_left (by norm_num)
  have k : ntors P 2 ≃ ntors G 2 := {
    toFun := ntors.map 2 P.subtype.toAddMonoidHom
    invFun := fun x => ⟨⟨_, h x⟩, ntors.mem_iff.mpr (Subtype.ext x.property)⟩
  }
  have : Finite P := hk
  rw [factor _ _ P, two_card_modPow p e.toAddEquiv, ← Nat.card_congr
    (AddMonoidHom.ofInjective (left_inj _ _ P)).toEquiv, card_ker_pow, ← Nat.card_congr k]
  rfl

private theorem log_card' {G : Type} [AddCommGroup G] [Infinite G] (f : G →+ ℚ_[p])
    (hc : IsCompact (Set.range f)) (hk : Finite f.ker) :
    Nat.card (ModPow two 1 G) =
      (if p.val = 2 then 2 else 1) * Nat.card (ntors G 2) := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ :=
    hc.exists_isMaxOn (Set.range_nonempty _) continuous_norm.continuousOn
  have bound (y : G) : ‖f y‖ ≤ ‖f x‖ := hx ⟨y, rfl⟩
  have h0 : f x ≠ 0 := by
    intro h
    have all (y) : f y = 0 := by simpa [h] using bound y
    have : Finite G := Finite.of_surjective (Subtype.val : f.ker → G)
      (fun y => ⟨⟨y, all y⟩, rfl⟩)
    exact not_finite G
  let g : G →+ ℤ_[p] :=
    { toFun := fun y => ⟨f y / f x, by rw [norm_div]; exact div_le_one_of_le₀ (bound y) (norm_nonneg _)⟩
      map_zero' := Subtype.ext (by change f 0 / _ = 0; simp)
      map_add' := fun a b => Subtype.ext (by
        change f (a+b) / _ = f a / _ + f b / _
        rw [map_add, add_div]) }
  refine log_card p g ?_ ?_
  · intro z
    obtain ⟨y, hy⟩ : (z : ℚ_[p]) * f x ∈ Set.range f := by
      induction z using PadicInt.denseRange_natCast.induction_on
      · exact hc.isClosed.preimage (continuous_subtype_val.mul_const _)
      · rename_i n
        exact ⟨n • x, by simp [nsmul_eq_mul]⟩
    refine ⟨y, Subtype.ext ?_⟩
    exact (div_eq_iff h0).mpr hy
  · have e : g.ker = f.ker := by
      ext y
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
      refine (show _ ↔ ((g y : ℤ_[p]) : ℚ_[p]) = 0 from
        ⟨fun hy => by rw [hy]; rfl, fun h => Subtype.ext h⟩).trans ?_
      change f y / f x = 0 ↔ _
      rw [div_eq_zero_iff, or_iff_left h0]
    exact e ▸ hk

theorem card_kummer_padic (B : AV ℚ_[p]) (h : B.dim = 1) :
    Nat.card (B.kummerMod 2).range =
      (if p.val = 2 then 2 else 1) * Nat.card (ntors (B.pts ℚ_[p]) 2) := by
  rw [card_range _ (B.kummerMod_eq_zero_iff 2)]
  let e : B.Lie ≃ₗ[ℚ_[p]] ℚ_[p] :=
    LinearEquiv.ofFinrankEq _ _ (by rw [B.finrank_lie, h, Module.finrank_self])
  let i : B.pts ℚ_[p] →+ B.bounded := (AddMonoidHom.id _).codRestrict _ (fun x => by
    rw [B.bounded_eq_top_of_isAV]; trivial)
  have := infinite_points B h
  refine log_card' p ((e.toLinearMap.toAddMonoidHom.comp B.padicLog).comp i) ?_ ?_
  · have : Surjective i := fun x => ⟨x, rfl⟩
    rw [AddMonoidHom.coe_comp, this.range_comp]
    exact isCompact_range (e.toLinearMap.continuous_of_finiteDimensional.comp B.continuous_padicLog)
  · refine Finite.of_injective (fun x => (⟨i x.val, ?_⟩ : B.padicLog.ker))
      (fun x y h => Subtype.ext (congrArg (fun z : B.padicLog.ker => z.val.val) h))
    rw [AddMonoidHom.mem_ker, ← e.injective.eq_iff, map_zero]
    exact x.2

end Padic
end Classes
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two

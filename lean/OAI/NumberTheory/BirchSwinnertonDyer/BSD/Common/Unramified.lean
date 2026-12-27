module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lang
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LocalCompletion

/-!
# The unramified condition equals bounded Kummer

At a finite place where p is a unit and the Tate module is unramified.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Common.CRep
open CategoryTheory

variable {R : Type} [CommRing R]

section General
variable {G : Type} [Group G] [TopologicalSpace G] {M N : CRep R G}

lemma H1.ker_le_of_surjective (c : M.H1) (u : M ⟶ N) (h : Function.Surjective u) :
    c.ker ≤ (u.H1 c).ker := by
  cases c with | mk z =>
  rw [H1.ker_mk, Hom.H1_mk, H1.ker_mk]
  rintro σ ⟨hσ, hz⟩
  refine ⟨LinearMap.ext fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := h y
    rw [← u.comm, hσ]
    rfl
  · rw [Hom.Z1_apply, hz, map_zero]

lemma H1.ker_eq_of_nsmul [IsDomain R] [CharZero R] [Module.IsTorsionFree R M]
    (c : M.H1) (n : ℕ) (hn : n ≠ 0) (hc : n • c = 0) :
    c.ker = M.ρ.ker := by
  ext σ
  rw [H1.mem_ker]
  refine ⟨fun h => h.choose, fun h => ⟨h, ?_⟩⟩
  refine ((smul_eq_zero (r := (n:R))).mp ?_).resolve_left (by exact_mod_cast hn)
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hc, map_zero]

lemma H1.isOpen_ker [Finite M] [DiscreteTopology M] (c : M.H1) :
    IsOpen (c.ker : Set G) := by
  cases c with | mk z =>
  rw [H1.ker_mk]
  have : (z.ker : Set G) = {g | ∀ x, M.ρ g x = x} ∩ z ⁻¹' {0} := by
    ext g
    rw [SetLike.mem_coe, z.mem_ker, LinearMap.ext_iff]
    rfl
  rw [this, _root_.Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun x =>
    (isOpen_discrete {x}).preimage (continuous_ρ continuous_id' continuous_const)).inter
      ((isOpen_discrete _).preimage z.continuous)

end General

end BSD.Common.CRep

end

public section

namespace BSD.Common.GS
open CategoryTheory Function CRep

variable {K : Type} [Field K] [CharZero K]
    {F : Type} [NontriviallyNormedField F] [LocalFld F] [Algebra K F]
    (G : GS K) [G.IsSemiAV] (p : Nat.Primes) (n : ℕ)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)

/-- The integral bounded condition
is detected at all finite levels. -/
lemma mem_range_kummerBounded_iff
    (c : ((G.TpRep p).res (GalAbs.restrict i)).H1) :
    c ∈ (G.kummerBounded p i).range ↔
      ∀ n, ((G.galProj p n).res (GalAbs.restrict i)).H1 c ∈
        (G.kummerPowBounded p n i).range := by
  constructor
  · rintro ⟨x, rfl⟩ n
    exact ⟨_, (G.kummerBounded_proj p n i x).symm⟩
  · intro h
    choose x hx using h
    have hx' (m n : ℕ) (hm : m ≤ n) : ModPow.desc hm (x n) = x m := by
      obtain ⟨y, hy⟩ := PadicCompletion.eval_surjective p n (x n)
      have e (d : ((G.TpRep p).res (GalAbs.restrict i)).H1) :
          ((G.galPts.ctorsLower p hm).res (GalAbs.restrict i)).H1
            (((G.galProj p n).res (GalAbs.restrict i)).H1 d) =
          ((G.galProj p m).res (GalAbs.restrict i)).H1 d :=
        (G.galPts.res (GalAbs.restrict i)).ctorsLower_H1_tateProj p hm d
      apply G.kummerPowBounded_injective p m i
      rw [← hy, PadicCompletion.desc_eval, ← kummerBounded_proj,
        ← e, kummerBounded_proj, hy, hx, e, hx]
    refine ⟨PadicCompletion.mk x hx', G.res_galProj_H1_jointly_injective p i _ _ fun m => ?_⟩
    rw [kummerBounded_proj, PadicCompletion.eval_mk, hx]

variable (hp : ‖(p.val : F)‖ = 1)
    (h : localInertia F ≤ ((G.TpRep p).res (GalAbs.restrict i)).ρ.ker)

include hp h

lemma inertia_le_kummerBounded_ker (x : PadicCompletion p (G.boundedOver F)) :
    localInertia F ≤ (G.kummerBounded p i x).ker := by
  obtain ⟨m, hm⟩ := G.exists_p_pow_smul_zero_of_away p hp x
  rwa [H1.ker_eq_of_nsmul _ (p.val ^ m) (pow_ne_zero m p.prop.ne_zero)
    (by rw [← map_nsmul, hm, map_zero])]

/-- At finite level, bounded Kummer is precisely unramified. -/
lemma mem_range_kummerPowBounded_iff_unram
    (c : ((G.torsGalP p n).res (GalAbs.restrict i)).H1) :
    c ∈ (G.kummerPowBounded p n i).range ↔ localInertia F ≤ c.ker := by
  rw [← G.lang_pow_loc i p n hp h]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨b,rfl⟩ := ModPow.mk_surjective p n x
    exact ⟨b,rfl⟩
  · rintro ⟨_,rfl⟩
    exact ⟨_,rfl⟩

/-- Integrally, bounded Kummer is precisely unramified. -/
lemma mem_range_kummerBounded_iff_unram
    (c : ((G.TpRep p).res (GalAbs.restrict i)).H1) :
    c ∈ (G.kummerBounded p i).range ↔ localInertia F ≤ c.ker := by
  constructor
  · rintro ⟨x, rfl⟩
    exact G.inertia_le_kummerBounded_ker p i hp h x
  · intro hc
    rw [mem_range_kummerBounded_iff]
    intro m
    rw [G.mem_range_kummerPowBounded_iff_unram p m i hp h]
    exact hc.trans (H1.ker_le_of_surjective _ _ (G.galProj_surjective p m))

end BSD.Common.GS

namespace BSD.Common.CRep
open CategoryTheory

variable {K : Type} [Field K] [NumberField K] [Places K]
    {G : GS K} [G.IsSemiAV] {s : Set Nat.Primes} {p : Nat.Primes} {n : ℕ}
    (M : CRep ℤ_[p] (GalRam K s))

private lemma norm_eq_one (hp : p ∈ s) (v : FPlace K) (hv : v.p ∉ s) :
    ‖(p.val : v.Completion)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[v.p] v.Completion), norm_algebraMap]
  rw [norm_one, mul_one, Padic.norm_natCast_eq_one_iff, v.p.prop.coprime_iff_not_dvd,
    Nat.prime_dvd_prime_iff_eq v.p.prop p.prop]
  exact fun h => hv ((Subtype.ext h : v.p = p) ▸ hp)

lemma locPowBounded_iff_of_notMem (r : Ref K) (hp : p ∈ s)
    (hu : (G.TpRep p).UnramOutside s)
    (v : FPlace K) (hv : v.p ∉ s) (c : (G.torsGalP p n).H1) :
    (G.torsGalP p n).restH1 (GalAbs.restrict (r (.finite v))) c ∈
      (G.kummerPowBounded p n (r (.finite v))).range ↔ v.inertia ≤ c.ker :=
  (G.mem_range_kummerPowBounded_iff_unram p n _ (norm_eq_one hp v hv)
    (((G.TpRep p).descend hu).loc_unram_inflate (Iso.refl (G.TpRep p)) r v hv) _).trans
      (inertia_le_ker_iff r v c).symm

lemma locBounded_iff_of_notMem (r : Ref K) (hp : p ∈ s)
    (hu : (G.TpRep p).UnramOutside s)
    (v : FPlace K) (hv : v.p ∉ s) (c : (G.TpRep p).H1) :
    (G.TpRep p).restH1 (GalAbs.restrict (r (.finite v))) c ∈
      (G.kummerBounded p (r (.finite v))).range ↔ v.inertia ≤ c.ker :=
  (G.mem_range_kummerBounded_iff_unram p _ (norm_eq_one hp v hv)
    (((G.TpRep p).descend hu).loc_unram_inflate (Iso.refl (G.TpRep p)) r v hv) _).trans
      (inertia_le_ker_iff r v c).symm

private lemma range_iff {R A B C : Type} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    {f : A →ₗ[R] B} {g : A →ₗ[R] C} (e : B ≃ₗ[R] C)
    (h : ∀ x, e (f x) = g x) {b : B} {c : C} (hc : c = e b) :
    c ∈ g.range ↔ b ∈ f.range :=
  exists_congr fun x => by rw [← h, hc, e.injective.eq_iff]

lemma inflate_kummerPowBounded_iff (e : M.absGal ≅ G.torsGalP p n) (r : Ref K)
    (v : FPlace K) (c : M.H1) :
    (G.torsGalP p n).restH1 (GalAbs.restrict (r (.finite v))) (M.inflateH1 e c) ∈
      (G.kummerPowBounded p n (r (.finite v))).range ↔
    M.locH1 r (.finite v) c ∈ (M.kummerPowBounded e r v).range :=
  range_iff _ (M.kummerPowBounded_inflate e r v) (M.inflateH1_loc e r (.finite v) c)

lemma inflate_kummerBounded_iff (e : M.absGal ≅ G.TpRep p) (r : Ref K)
    (v : FPlace K) (c : M.H1) :
    (G.TpRep p).restH1 (GalAbs.restrict (r (.finite v))) (M.inflateH1 e c) ∈
      (G.kummerBounded p (r (.finite v))).range ↔
    M.locH1 r (.finite v) c ∈ (M.kummerBounded e r v).range :=
  range_iff _ (M.kummerBounded_inflate e r v) (M.inflateH1_loc e r (.finite v) c)

lemma inflate_kummerPowLoc_iff (e : M.absGal ≅ G.torsGalP p n) (r : Ref K)
    (v : Place K) (c : M.H1) :
    (G.torsGalP p n).restH1 (GalAbs.restrict (r v)) (M.inflateH1 e c) ∈
      (G.kummerPowLoc p n (r v)).range ↔
    M.locH1 r v c ∈ (M.kummerPowLoc e r v).range :=
  range_iff _ (M.kummerPowLoc_inflate e r v) (M.inflateH1_loc e r v c)

lemma inflate_kummerLoc_iff (e : M.absGal ≅ G.TpRep p) (r : Ref K)
    (v : Place K) (c : M.H1) :
    (G.TpRep p).restH1 (GalAbs.restrict (r v)) (M.inflateH1 e c) ∈
      (G.kummerLocCompletion p (r v)).range ↔
    M.locH1 r v c ∈ (M.kummerLoc e r v).range :=
  range_iff _ (M.kummerLoc_inflate e r v) (M.inflateH1_loc e r v c)

section Pow
variable (e : M.absGal ≅ G.torsGalP p n) (r : Ref K)
    (hp : p ∈ s) (hu : (G.TpRep p).UnramOutside s)
include hp hu

lemma inflate_mem_selmerPowAbs (c : M.H1) :
    M.inflateH1 e c ∈ G.selmerPowAbs p n r ↔ c ∈ M.selmerPow e r := by
  rw [GS.mem_selmerPowAbs, mem_selmerPow]
  refine and_congr (forall_congr' fun v => ?_)
    (forall_congr' fun v => M.inflate_kummerPowLoc_iff e r (.infinite v) c)
  by_cases hv : v.p ∈ s
  · rw [M.inflate_kummerPowBounded_iff]
    simp [hv]
  · rw [locPowBounded_iff_of_notMem r hp hu v hv]
    exact iff_of_true (M.inertia_le_inflateH1_ker e c v hv) (fun h => (hv h).elim)

/-- The absolute Selmer group is exactly the restricted-ramification
Selmer group via inflation. -/
theorem selmerPow_map :
    (M.selmerPow e r).map (M.inflateH1 e) = G.selmerPowAbs p n r := by
  apply le_antisymm
  · rintro _ ⟨c,hc,rfl⟩
    exact (M.inflate_mem_selmerPowAbs e r hp hu c).mpr hc
  · intro c hc
    obtain ⟨d,rfl⟩ := (M.mem_range_inflateH1 e c).mpr fun v hv =>
      (locPowBounded_iff_of_notMem r hp hu v hv c).mp (((G.mem_selmerPowAbs ..).mp hc).1 v)
    exact ⟨d, (M.inflate_mem_selmerPowAbs e r hp hu d).mp hc, rfl⟩

end Pow

section Integral
variable (e : M.absGal ≅ G.TpRep p) (r : Ref K) (hp : p ∈ s)
include hp

lemma inflate_mem_selmerAbs (c : M.H1) :
    M.inflateH1 e c ∈ G.selmerAbs p r ↔ c ∈ M.selmer e r := by
  rw [GS.mem_selmerAbs, mem_selmer]
  refine forall_congr' fun v => ?_
  by_cases hv : v.p ∈ s
  · rw [M.inflate_kummerBounded_iff]
    simp [hv]
  · rw [locBounded_iff_of_notMem r hp (M.unram_inflate e) v hv]
    exact iff_of_true (M.inertia_le_inflateH1_ker e c v hv) (fun h => (hv h).elim)

theorem selmer_map :
    (M.selmer e r).map (M.inflateH1 e) = G.selmerAbs p r := by
  apply le_antisymm
  · rintro _ ⟨c,hc,rfl⟩
    exact (M.inflate_mem_selmerAbs e r hp c).mpr hc
  · intro c hc
    obtain ⟨d,rfl⟩ := (M.mem_range_inflateH1 e c).mpr fun v hv =>
      (locBounded_iff_of_notMem r hp (M.unram_inflate e) v hv c).mp
        (((G.mem_selmerAbs ..).mp hc) v)
    exact ⟨d, (M.inflate_mem_selmerAbs e r hp d).mp hc, rfl⟩

end Integral

end BSD.Common.CRep

/-! ## For abelian varieties these are the classical conditions. -/

namespace BSD.Common.AV

open CategoryTheory
variable {K : Type} [Field K] [NumberField K] [Places K]
    (A : AV K) (p : Nat.Primes) (n : ℕ) (r : Ref K)

lemma range_kummerPowBounded (v : FPlace K) :
    (A.kummerPowBounded p n (r (.finite v))).range =
      (A.kummerPowLoc p n (r (.finite v))).range := by
  refine le_antisymm (A.range_kummerPowBounded_le ..) ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨x, rfl⟩ := ModPow.mk_surjective p n x
  let G := A.toGS.bc (algebraMap K v.Completion)
  have hx : x ∈ G.bounded := by
    rw [G.bounded_eq_top_of_isAV]
    trivial
  exact ⟨_, A.kummerPowBounded_mk p n _ ⟨x, hx⟩⟩

lemma mem_selmerPowAbs_av (c : (A.torsGalP p n).H1) :
    c ∈ A.selmerPowAbs p n r ↔ ∀ v : Place K,
      (A.torsGalP p n).restH1 (GalAbs.restrict (r v)) c ∈ (A.kummerPowLoc p n (r v)).range := by
  rw [GS.mem_selmerPowAbs]
  constructor
  · rintro ⟨h,h'⟩ (v|v)
    · rw [← A.range_kummerPowBounded p n r v]
      exact h v
    · exact h' v
  · intro h
    refine ⟨fun v => ?_, fun v => h _⟩
    rw [A.range_kummerPowBounded p n r v]
    exact h _

lemma mem_selmerPow_av {s : Set Nat.Primes} (M : CRep ℤ_[p] (GalRam K s))
    (e : M.absGal ≅ A.torsGalP p n) (c : M.H1) :
    c ∈ M.selmerPow e r ↔
      (∀ v : FPlace K, v.p ∈ s →
        M.locH1 r (.finite v) c ∈ (M.kummerPowLoc e r (.finite v)).range) ∧
      (∀ v : IPlace K,
        M.locH1 r (.infinite v) c ∈ (M.kummerPowLoc e r (.infinite v)).range) := by
  rw [M.mem_selmerPow]
  refine and_congr (forall_congr' fun v => imp_congr_right fun _ => ?_) Iff.rfl
  rw [← M.inflate_kummerPowBounded_iff, ← M.inflate_kummerPowLoc_iff,
    A.range_kummerPowBounded p n r v]

end BSD.Common.AV

end
end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Selmer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeakMWImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GalRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Infinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Unramified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompletionExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Selmer exact sequence for bounded points

As in the classical Kummer sequence for abelian varieties, but also works
for semiabelian varieties over ℚ under a condition of approximation
modulo bounded points, and with Selmer conditions defined by those points.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS

open CategoryTheory Function CRep Filter

section Obstruction

variable {K : Type} [Field K] [NumberField K] [Places K]
    (G : GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
    (p : Nat.Primes) (n : ℕ) (r : Ref K)

lemma mem_sha_obs_iff (c : (G.torsGalP p n).H1) :
    G.galPts.ctorsObs p n c ∈ G.sha ↔ ∀ v : Place K,
      (G.torsGalP p n).restH1 (GalAbs.restrict (r v)) c ∈ (G.kummerPowLoc p n (r v)).range := by
  rw [mem_sha_iff]
  refine forall_congr' fun v => ?_
  let H := G.bc (algebraMap K v.Completion)
  let e := h1Congr (G.resCtorsP p n (r v))
  set d := (G.torsGalP p n).restH1 (GalAbs.restrict (r v)) c
  have h :
      G.galResH1 (r v) (G.galPts.ctorsObs p n c) =
      H.galPts.ctorsObs p n (e d) := by
    unfold d
    cases c
    rfl
  rw [galLocH1, galResH1_indep G _ (r v), h, H.kummerPow_exact]
  change (∃ x, _ = e d) ↔ (∃ x, _ = d)
  refine exists_congr fun x => ?_
  have hx : e (G.kummerPowLoc p n (r v) x) = H.kummerPow p n x :=
    G.kummerPowLoc_res p n (r v) x
  rw [← hx, e.injective.eq_iff]

lemma mem_sha_obs (c : (G.torsGalP p n).H1) (hc : c ∈ G.selmerPowAbs p n r) :
    G.galPts.ctorsObs p n c ∈ G.sha := by
  obtain ⟨h,h'⟩ := (G.mem_selmerPowAbs ..).mp hc
  rw [G.mem_sha_obs_iff p n r]
  rintro (v|v)
  · exact G.range_kummerPowBounded_le _ _ _ (h v)
  · exact h' v

/-- Obstruction to global points. -/
def selmerPowObs :
    G.selmerPowAbs p n r →+ ntors G.Sha (p.val ^ n) :=
  (((G.galPts.ctorsObs p n).comp (G.selmerPowAbs p n r).subtype.toAddMonoidHom).codRestrict
    G.sha (fun c => G.mem_sha_obs p n r c c.prop)).codRestrict _
      (fun c => ntors.mem_iff.mpr (Subtype.ext ((G.kummerPow_obs_exact ..).mpr ⟨c.val, rfl⟩)))

lemma selmerPowObs_val (x : G.selmerPowAbs p n r) :
    (G.selmerPowObs p n r x).val.val = G.galPts.ctorsObs p n x.val := by rfl

lemma kummerObs_zero [Finite (G.ShaPrimary p)] (c : (G.TpRep p).H1) (hc : c ∈ G.selmerAbs p r) :
    G.kummerObs p c = 0 := by
  let U := (PPrimary.part G.Sha p).map G.sha.subtype
  have : Finite U := Set.finite_coe_iff.mpr
    ((Set.finite_coe_iff.mp (inferInstanceAs (Finite (G.ShaPrimary p)))).image _)
  refine Tate.eq_zero_of_mem_finite _ U fun m =>
    ⟨⟨G.kummerObs p c m, ?_⟩, ⟨m,Subtype.ext ((G.kummerObs p c).pow_smul m)⟩, rfl⟩
  rw [kummerObs_apply]
  exact G.mem_sha_obs p m r _ (G.galProj_mem_selmerPowAbs p r c hc m)

end Obstruction

variable (G : GS ℚ)

/-- Every finitely supported tuple of local points modulo bounded points
is realized by a global point. -/
@[expose] def DivApproximation : Prop :=
  ∀ x : (q : Nat.Primes) → G.pts ℚ_[q],
    (∀ᶠ q : Nat.Primes in cofinite, x q ∈ G.boundedOver ℚ_[q]) →
    ∃ y : G.pts ℚ, ∀ q : Nat.Primes, x q - G.extend ℚ ℚ_[q] y ∈ G.boundedOver ℚ_[q]

variable [G.IsSemiAV] (p : Nat.Primes) (n : ℕ) (r : Ref ℚ)

lemma mem_allBounded_of_smul {m : ℕ} (hm : m ≠ 0) (x : G.pts ℚ)
    (hx : m • x ∈ G.allBounded) : x ∈ G.allBounded := by
  refine (G.mem_allBounded x).mpr fun q => ?_
  rw [mem_boundedAt]
  have h := G.allBounded_le q hx
  rw [mem_boundedAt, map_nsmul] at h
  exact (G.bc (algebraMap ℚ ℚ_[q])).mem_bounded_of_nsmul_mem m hm _ h

private lemma finite_loc_iff (x : G.pts ℚ) (q : Nat.Primes) :
    let i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q] := r (.finite (ratPlace q))
    (G.torsGalP p n).restH1 (GalAbs.restrict i) (G.kummerPow p n (ModPow.mk p n x))
        ∈ (G.kummerPowBounded p n i).range ↔
      ∃ y, G.extend ℚ ℚ_[q] x - p.val ^ n • y ∈ G.boundedOver ℚ_[q] := by
  intro i
  rw [kummerPow_rest, ModPow.map_mk]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := ModPow.mk_surjective p n b
    rw [kummerPowBounded_mk] at hb
    obtain ⟨y, hy⟩ := (ModPow.mk_eq_mk ..).mp (G.kummerPowLoc_injective p n i hb.symm)
    change p.val ^ n • y = G.extend ℚ ℚ_[q] x - b.val at hy
    exact ⟨y, by rw [hy, sub_sub_cancel]; exact b.prop⟩
  · rintro ⟨y,hy⟩
    refine ⟨ModPow.mk p n ⟨_, hy⟩, ?_⟩
    rw [kummerPowBounded_mk]
    refine congrArg _ (((ModPow.mk_eq_mk ..).mpr ⟨y, ?_⟩).symm)
    exact (sub_sub_cancel _ _).symm

lemma kummerPow_mem_selmerPowAbs_iff (x : G.pts ℚ) :
    G.kummerPow p n (ModPow.mk p n x) ∈ G.selmerPowAbs p n r ↔
      ∀ q : Nat.Primes, ∃ y, G.extend ℚ ℚ_[q] x - p.val ^ n • y ∈ G.boundedOver ℚ_[q] := by
  rw [mem_selmerPowAbs]
  constructor
  · intro h q
    exact (G.finite_loc_iff p n r x q).mp (h.1 (ratPlace q))
  · intro h
    constructor
    · intro v
      exact (G.finite_loc_iff p n r x v).mpr (h v)
    · intro v
      let i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℝ := r (.infinite v)
      exact ⟨_, (G.kummerPow_rest p n i _).symm⟩

private lemma kummerPow_allBounded_mem (x : ModPow p n G.allBounded) :
    G.kummerPow p n (ModPow.map p n G.allBounded.subtype x) ∈ G.selmerPowAbs p n r := by
  obtain ⟨x,rfl⟩ := ModPow.mk_surjective p n x
  rw [ModPow.map_mk, kummerPow_mem_selmerPowAbs_iff]
  intro q
  exact ⟨0, by rw [smul_zero, sub_zero]; exact G.allBounded_le q x.prop⟩

/-- Selmer classes of points bounded everywhere. -/
def selmerPowPoints :
    ModPow p n G.allBounded →ₗ[ℤ_[p]] G.selmerPowAbs p n r :=
  ((G.kummerPow p n).comp (ModPow.map p n G.allBounded.subtype)).codRestrict _
    (G.kummerPow_allBounded_mem p n r)

lemma selmerPowPoints_val (x : ModPow p n G.allBounded) :
    (G.selmerPowPoints p n r x).val =
      G.kummerPow p n (ModPow.map p n G.allBounded.subtype x) := by rfl

lemma selmerPowPoints_injective : Injective (G.selmerPowPoints p n r) := by
  intro x y h
  have h' := G.kummerPow_injective p n (congrArg Subtype.val h)
  refine ModPow.map_injective_of_sat p n _ G.allBounded.subtype_injective ?_ h'
  rw [AddSubgroup.range_subtype]
  exact G.mem_allBounded_of_smul (pow_ne_zero n p.prop.ne_zero)

private lemma clear_local_div (ha : G.DivApproximation) (x : G.pts ℚ)
    (hx : ∀ q : Nat.Primes, ∃ y, G.extend ℚ ℚ_[q] x - p.val ^ n • y ∈ G.boundedOver ℚ_[q]) :
    ∃ y, x - p.val ^ n • y ∈ G.allBounded := by
  choose y hy using hx
  have he : ∀ᶠ q : Nat.Primes in cofinite, y q ∈ G.boundedOver ℚ_[q] := by
    have hex : ∀ᶠ q : Nat.Primes in cofinite, G.extend ℚ ℚ_[q] x ∈ G.boundedOver ℚ_[q] :=
      G.eventually_mem_bounded x
    filter_upwards [hex] with q hq
    have h := (G.boundedOver ℚ_[q]).sub_mem hq (hy q)
    rw [sub_sub_cancel] at h
    exact (G.bc (algebraMap ℚ ℚ_[q])).mem_bounded_of_nsmul_mem _
      (pow_ne_zero n p.prop.ne_zero) _ h
  obtain ⟨z,hz⟩ := ha y he
  refine ⟨z, (G.mem_allBounded _).mpr fun q => ?_⟩
  rw [mem_boundedAt, map_sub, map_nsmul]
  have h := (G.boundedOver ℚ_[q]).add_mem (hy q)
    ((G.boundedOver ℚ_[q]).nsmul_mem (hz q) (p.val ^ n))
  rwa [smul_sub, sub_add_sub_cancel] at h

theorem selmerPow_exact (ha : G.DivApproximation) :
    Exact (G.selmerPowPoints p n r) (G.selmerPowObs p n r) := by
  intro c
  constructor
  · intro hc
    obtain ⟨x, hx⟩ := (G.kummerPow_exact p n c.val).mp
      (congrArg (fun y => y.val.val) hc)
    obtain ⟨x, rfl⟩ := ModPow.mk_surjective p n x
    obtain ⟨y, hy⟩ := G.clear_local_div p n ha x
      ((G.kummerPow_mem_selmerPowAbs_iff ..).mp (by rw [hx]; exact c.prop))
    refine ⟨ModPow.mk p n ⟨_, hy⟩, Subtype.ext ?_⟩
    rw [selmerPowPoints_val, ModPow.map_mk, ← hx]
    exact congrArg _ (((ModPow.mk_eq_mk ..).mpr ⟨y, (sub_sub_cancel _ _).symm⟩).symm)
  · rintro ⟨x,rfl⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [selmerPowObs_val, selmerPowPoints_val]
    exact (G.kummerPow_exact p n _).mpr ⟨_,rfl⟩

section Surjectivity

private abbrev ratProlong (r : Ref ℚ) (q : Nat.Primes) :
    AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q] :=
  r (.finite (ratPlace q))

private lemma exists_rep (c : (G.torsGalP p n).H1)
    (hc : G.galPts.ctorsObs p n c ∈ G.sha) (q : Nat.Primes) :
    let i := ratProlong r q
    let d := (G.torsGalP p n).restH1 (GalAbs.restrict i) c
    ∃ y : G.pts ℚ_[q],
      G.kummerPowLoc p n i (ModPow.mk p n y) = d ∧
      (d ∈ (G.kummerPowBounded p n i).range → y ∈ G.boundedOver ℚ_[q]) := by
  intro i d
  by_cases h : d ∈ (G.kummerPowBounded p n i).range
  · obtain ⟨x,hx⟩ := h
    obtain ⟨x,rfl⟩ := ModPow.mk_surjective p n x
    rw [kummerPowBounded_mk] at hx
    exact ⟨x, hx, fun _ => x.prop⟩
  · have hm : d ∈ (G.kummerPowLoc p n i).range :=
      (G.mem_sha_obs_iff p n r c).mp hc (.finite (ratPlace q))
    obtain ⟨x,hx⟩ := hm
    obtain ⟨x,rfl⟩ := ModPow.mk_surjective p n x
    exact ⟨x, hx, fun hh => (h hh).elim⟩

theorem selmerPowObs_surjective (ha : G.DivApproximation)
    {S : Finset Nat.Primes} (hp : p ∈ S) (hu : (G.TpRep p).UnramOutside S) :
    Surjective (G.selmerPowObs p n r) := by
  intro b
  obtain ⟨c,hc⟩ := (G.kummerPow_obs_exact p n b.val.val).mp
    (congrArg Subtype.val (ntors.mem_iff.mp b.prop))
  have hsha : G.galPts.ctorsObs p n c ∈ G.sha := hc.symm ▸ b.val.prop
  choose y hy hb using fun q => G.exists_rep p n r c hsha q
  have he : ∀ᶠ q : Nat.Primes in cofinite, y q ∈ G.boundedOver ℚ_[q] := by
    have hS : ∀ᶠ q in cofinite, q ∉ S := S.finite_toSet.compl_mem_cofinite
    have he' : ∀ᶠ q in cofinite, (ratPlace q).inertia ≤ c.ker :=
      FPlace.eventually_inertia_le c.isOpen_ker
    filter_upwards [hS, he'] with q hq hq'
    exact hb q ((locPowBounded_iff_of_notMem r hp hu (ratPlace q) hq c).mpr hq')
  obtain ⟨x,hx⟩ := ha y he
  let d := c - G.kummerPow p n (ModPow.mk p n x)
  have hd : G.galPts.ctorsObs p n d = b.val.val := by
    unfold d
    rw [map_sub, (G.kummerPow_exact p n _).mpr ⟨_,rfl⟩, sub_zero, hc]
  suffices h : d ∈ G.selmerPowAbs p n r by
    refine ⟨⟨d,h⟩, Subtype.ext (Subtype.ext ?_)⟩
    rw [selmerPowObs_val]
    exact hd
  rw [mem_selmerPowAbs]
  refine ⟨?_, fun v => (G.mem_sha_obs_iff p n r d).mp
    (by rw [hd]; exact b.val.prop) (.infinite v)⟩
  suffices h : ∀ q : Nat.Primes,
      (G.torsGalP p n).restH1 (GalAbs.restrict (ratProlong r q)) d ∈
        (G.kummerPowBounded p n (ratProlong r q)).range from
    fun v => h v
  intro q
  unfold d
  rw [map_sub, kummerPow_rest, ModPow.map_mk, ← hy q]
  refine ⟨ModPow.mk p n ⟨_, hx q⟩, ?_⟩
  rw [kummerPowBounded_mk, ← map_sub, ← map_sub]
  rfl

end Surjectivity

private lemma mem_selmerAbs_iff (c : (G.TpRep p).H1) :
    c ∈ G.selmerAbs p r ↔ ∀ n, (G.galProj p n).H1 c ∈ G.selmerPowAbs p n r := by
  refine ⟨G.galProj_mem_selmerPowAbs p r c, fun h => ?_⟩
  rw [mem_selmerAbs]
  suffices h' : ∀ q : Nat.Primes,
      (G.TpRep p).restH1 (GalAbs.restrict (ratProlong r q)) c ∈
        (G.kummerBounded p (ratProlong r q)).range from
    fun v => h' v
  intro q
  rw [mem_range_kummerBounded_iff]
  intro m
  rw [← LinearMap.comp_apply, ← restH1_naturality]
  exact ((G.mem_selmerPowAbs ..).mp (h m)).1 (ratPlace q)

/-- Integral Selmer classes of completed bounded points. -/
def selmerPoints :
    PadicCompletion p G.allBounded →ₗ[ℤ_[p]] G.selmerAbs p r :=
  ((G.kummerCompletion p).comp (PadicCompletion.map p G.allBounded.subtype)).codRestrict _
    fun x => (G.mem_selmerAbs_iff ..).mpr (fun n => by
      rw [LinearMap.comp_apply, kummerCompletion_proj, PadicCompletion.eval_map]
      exact G.kummerPow_allBounded_mem ..)

lemma selmerPoints_val (x : PadicCompletion p G.allBounded) :
    (G.selmerPoints p r x).val =
      G.kummerCompletion p (PadicCompletion.map p G.allBounded.subtype x) := by rfl

lemma selmerPoints_proj (x : PadicCompletion p G.allBounded) :
    (G.galProj p n).H1 (G.selmerPoints p r x).val =
      (G.selmerPowPoints p n r (PadicCompletion.eval n x)).val := by
  rw [selmerPoints_val, kummerCompletion_proj, PadicCompletion.eval_map, selmerPowPoints_val]

lemma selmerPoints_of (x : G.allBounded) :
    (G.selmerPoints p r (PadicCompletion.of p x)).val = G.kummer p x.val := by
  rw [selmerPoints_val, PadicCompletion.map_of, kummerCompletion_of]
  rfl

lemma selmerPoints_injective : Injective (G.selmerPoints p r) := by
  intro x y h
  ext m
  apply G.selmerPowPoints_injective p m r
  apply Subtype.ext
  rw [← selmerPoints_proj, ← selmerPoints_proj, h]

theorem selmerPoints_bijective [Finite (G.ShaPrimary p)] (ha : G.DivApproximation) :
    Bijective (G.selmerPoints p r) := by
  refine ⟨G.selmerPoints_injective .., fun c => ?_⟩
  have ho := G.kummerObs_zero p r c c.prop
  have hex (m : ℕ) : ∃ x,
      (G.selmerPowPoints p m r x).val = (G.galProj p m).H1 c.val := by
    let d : G.selmerPowAbs p m r := ⟨_, G.galProj_mem_selmerPowAbs p r c c.prop m⟩
    have hd : G.selmerPowObs p m r d = 0 :=
      Subtype.ext (Subtype.ext (DFunLike.congr_fun ho m))
    obtain ⟨x,hx⟩ := (G.selmerPow_exact p m r ha d).mp hd
    exact ⟨x, congrArg Subtype.val hx⟩
  choose x hx using hex
  have ht (m k : ℕ) (h : m ≤ k) : ModPow.desc h (x k) = x m := by
    apply G.selmerPowPoints_injective p m r
    apply Subtype.ext
    rw [hx m, ← G.galProj_lower_H1 p h, ← hx k, selmerPowPoints_val,
      selmerPowPoints_val, kummerPow_lower, ModPow.desc_map]
  refine ⟨PadicCompletion.mk x ht, Subtype.ext (G.galProj_H1_jointly_injective p _ _ ?_)⟩
  intro m
  rw [selmerPoints_proj, PadicCompletion.eval_mk, hx]


/-- If some order does not occur, and bounded-order torsion is finite, then the
primary subgroup is finite. -/
theorem finite_part_of_missing (A : Type) [AddCommGroup A]
    (hf : ∀ m : ℕ, Finite (ntors A (p.val^m)))
    (hm : ¬ ∃ x : A, addOrderOf x = p.val^n) :
    Finite (PPrimary.part A p) := by
  obtain _|n := n
  · exact (hm ⟨0,by simp⟩).elim
  have step (x : A) (h : p.val^(n+1) • x = 0) : p.val^n • x = 0 :=
    by_contra fun hn => hm ⟨x,addOrderOf_eq_prime_pow hn h⟩
  rw [show PPrimary.part A p = ntors A (p.val^n) from ?_]
  · exact hf n
  refine le_antisymm ?_ (PPrimary.le_part ..)
  rintro x ⟨m,hm⟩
  change p.val^n • x = 0
  induction m generalizing x with
  | zero => rw [pow_zero,one_smul] at hm; rw [hm,smul_zero]
  | succ m ih =>
    rw [pow_succ,mul_smul] at hm
    apply step
    rw [pow_succ,mul_smul]
    exact ih hm

end BSD.Common.GS

namespace BSD.Common
variable {K : Type} [Field K] [NumberField K] [Places K]
lemma AV.finite_sha_ntors (A : AV K) (p : Nat.Primes) (n : ℕ) :
    Finite (ntors A.Sha (p.val^n)) := by
  let r : Ref K := fun _ => IsAlgClosed.lift
  have := A.finite_selmerPowAbs p n r
  refine Finite.of_surjective (A.selmerPowObs p n r) (fun x => ?_)
  obtain ⟨c,hc⟩ := (A.kummerPow_obs_exact p n x.val.val).mp
    (congrArg Subtype.val (ntors.mem_iff.mp x.prop))
  refine ⟨⟨c,(A.mem_selmerPowAbs_av ..).mpr ((A.mem_sha_obs_iff p n r c).mp ?_)⟩, ?_⟩
  · rw [hc]; exact x.val.prop
  · refine Subtype.ext (Subtype.ext ?_)
    rw [GS.selmerPowObs_val]; exact hc

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

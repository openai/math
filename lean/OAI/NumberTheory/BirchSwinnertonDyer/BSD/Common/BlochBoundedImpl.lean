module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BoundedAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddFamilies
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochLogContinuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormExistsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BarsottiWeil

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace Biext

variable {K : Type} [Field K] {A B : GS K} [A.IsAV] [B.IsAV]
  {ι : Type} [Finite ι] (P : Biext A B) (q : ι → B.pts K)

section

open scoped Analytic

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] (f : K →+* F)

private lemma log_zero {x : (P.bloch q).pt f} (h : x ∈ ((P.bloch q).bc f).bounded) :
    P.blochLog q f x = 0 := by
  funext i
  let G := (P.bloch q).bc f
  let u : G.pts F →+ ℝ := (Pi.evalAddMonoidHom _ i).comp (P.blochLog q f)
  have cont : Continuous u := (continuous_apply i).comp (P.continuous_blochLog q f)
  obtain ⟨c,hc⟩ := (G.isCompact_bounded.image cont).bddAbove
  have le (y) (hy : y ∈ G.bounded) : u y ≤ 0 := by
    by_contra! hh
    obtain ⟨n,hn⟩ := exists_lt_nsmul hh c
    exact hn.not_ge (hc ⟨n • y,G.bounded.nsmul_mem hy n,map_nsmul _ _ _⟩)
  exact (le _ h).antisymm (by simpa using le _ (G.bounded.neg_mem h))

/-- Modulo the valuation lattice the logs have finite order (uniformly);
and the compact subgroup is precisely the kernel. -/
private lemma log_local :
    ∃ n : ℕ, 0 < n ∧ ∀ x,
      (x ∈ ((P.bloch q).bc f).bounded ↔ P.blochLog q f x = 0) ∧
        ∀ i, ∃ u : Fˣ, Real.log ‖(u : F)‖ = n • P.blochLog q f x i := by
  let T := GS.splitTorus F ι
  let G := (P.bloch q).bc f
  let j : T ⟶ G := (P.blochIncl q).bc f
  have h : GS.SmoothExact j ((P.blochProj q).bc f) := (P.smoothExact q).bc f
  obtain ⟨n,hn,he⟩ := h.exists_nsmul_sub_mem_bounded
  refine ⟨_, Nat.pos_of_ne_zero hn, fun x => ?_⟩
  obtain ⟨t,ht⟩ := he x
  have k : P.blochLog q f ((P.blochIncl q).app f t) = n • P.blochLog q f x := by
    rw [← map_nsmul, eq_comm, ← sub_eq_zero, ← map_sub]
    exact P.log_zero q f ht
  have log (i) : Real.log ‖(Additive.toMul (t i) : Fˣ).val‖ = n • P.blochLog q f x i :=
    (P.blochLog_incl q f t i).symm.trans (congrFun k i)
  refine ⟨⟨P.log_zero q f,fun hx => G.mem_bounded_of_nsmul_mem n hn x ?_⟩,
    fun i => ⟨_,log i⟩⟩
  have b : t ∈ T.bounded := by
    refine (GS.splitTorus_mem_bounded_iff _).mpr fun i => ?_
    rw [← Real.exp_log (norm_pos_iff.mpr (Additive.toMul (t i) : Fˣ).ne_zero),
      log, hx,Pi.zero_apply,smul_zero, Real.exp_zero]
  simpa only [sub_add_cancel] using G.bounded.add_mem ht ((h.mem_bounded_iff _).mpr b)

theorem mem_boundedOver_iff_impl [Algebra K F] (x) :
    x ∈ (P.bloch q).boundedOver F ↔ P.blochLog q (algebraMap K F) x = 0 := by
  obtain ⟨_,_,h⟩ := P.log_local q (algebraMap K F)
  exact (h x).1

end

end Biext

namespace AV

open Filter

private def primes : Album ℚ where
  V := Nat.Primes
  I := Nat.Primes
  v := id
  F p := ℚ_[p]
  embed p := algebraMap ℚ ℚ_[p]
  add_bound := ⟨0,fun _ _ _ => by simpa using Padic.nonarchimedean _ _⟩
  const_bound a := by
    by_cases ha : a = 0
    · exact ⟨0,by simp [ha]⟩
    have e : ∀ᶠ p : Nat.Primes in cofinite, ‖algebraMap ℚ ℚ_[p] a‖ = 1 :=
      FPlace.eventually_norm_eq_one ha
    refine ⟨Finsupp.ofSupportFinite (fun p => Real.log ‖algebraMap ℚ ℚ_[p] a‖)
      (show ∀ᶠ p : Nat.Primes in cofinite, _ = 0 from e.mono fun p hp =>
        by rw [hp,Real.log_one]), fun p => ?_⟩
    exact (Real.exp_log (norm_pos_iff.mpr ((map_ne_zero _).mpr ha))).symm.le

private lemma common {I : Type} (P : ℕ → I → Prop) (h : ∀ i, ∃ n, 0 < n ∧ P n i)
    (e : ∀ᶠ i in cofinite, P 1 i) (mul : ∀ i m n, P n i → P (n*m) i) :
    ∃ d, 0 < d ∧ ∀ i, P d i := by
  choose n hn H using h
  have fs : {i | ¬ P 1 i}.Finite := e
  let d := ∏ i ∈ fs.toFinset, n i
  refine ⟨d,Finset.prod_pos fun i _ => hn i, fun i => ?_⟩
  by_cases u : P 1 i
  · simpa using mul i d 1 u
  · obtain ⟨m,hm⟩ : n i ∣ d := Finset.dvd_prod_of_mem _ (fs.mem_toFinset.mpr u)
    rw [hm]
    exact mul _ _ _ (H i)

theorem exists_blochLog_denom_impl (A : AV ℚ) {ι : Type} [Finite ι] (q : ι → A.dual.pts ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ (p : Nat.Primes) (x : (A.bloch q).pts ℚ_[p]) (i : ι),
      ∃ u : ℚ_[p]ˣ, Real.log ‖(u : ℚ_[p])‖ = d • A.blochLog q (algebraMap ℚ ℚ_[p]) x i := by
  apply common
  · intro p
    obtain ⟨n,hn,h⟩ := A.poincare.log_local q (algebraMap ℚ ℚ_[p])
    exact ⟨_,hn,fun x => (h x).2⟩
  · refine (A.poincare.eventually_logNorm primes).mono fun p hp x i => ?_
    simp only [one_smul]
    exact hp p rfl (x.frame i)
  · intro p m n h x i
    obtain ⟨u,hu⟩ := h x i
    refine ⟨u^m,?_⟩
    rw [Units.val_pow_eq_pow_val,norm_pow,Real.log_pow,hu,mul_comm n m,mul_smul,
      ← nsmul_eq_mul]

end AV

namespace Biext

variable {K : Type} [Field K] {A B : GS K} [A.IsAV] [B.IsAV]
  {ι : Type} [Finite ι] (P : Biext A B) (q : ι → B.pts K)

/-- Lift Bloch arrays when toric logs are bounded. -/
private lemma lift_album_bloch (M : Album K) (x : ∀ i, (P.bloch q).pt (M.embed i))
    (h : ∀ j, M.Tame (fun i => P.blochLog q _ (x i) j)) :
    ∃ y, ∀ i, (P.bloch q).map (M.ev i) (M.comm i) y = x i := by
  obtain ⟨a,ha⟩ := A.lift_album M (fun i => (x i).base)
  choose z hf hs e using fun j =>
    P.lift_album M (fun i => (x i).frame j) (h j) a (B.map M.base rfl (q j))
      (fun i => (ha i).trans ((x i).fst j).symm)
      (fun i => ((B.map_map ..).trans ((x i).snd j).symm))
  exact ⟨⟨a,z,hf,hs⟩,fun i => P.bloch_ext q (ha i) fun j => e j i⟩

/-- Over a normed field, bounded arrays in the Bloch extension are detected
precisely by boundedness of the components of the toric log. -/
theorem mem_bddFamilies_bloch {F J : Type} [NormedField F] (f : K →+* F)
    (x : J → (P.bloch q).pt f) :
    x ∈ (P.bloch q).bddFamilies f J ↔
      ∀ j, ∃ c, ∀ i, |P.blochLog q f (x i) j| ≤ c := by
  rw [GS.mem_bddFamilies]
  constructor
  · rintro ⟨y,e⟩ j
    simp_rw [← e]
    exact P.logNorm_bdd f (y.frame j)
  · intro h
    obtain ⟨y,e⟩ := P.lift_album_bloch q (Album.single f J) x
      (fun j => (Album.tame_single f _).mpr (h j))
    refine ⟨(P.bloch q).map (g:=(bddArrays.const J F).comp f) (Album.toBdd f J) rfl y, fun i => ?_⟩
    rw [GS.map_map]
    exact e i

end Biext

namespace GS

variable {K F ι : Type} [Field K] [NormedField F]

theorem bddFamilies_torsion_impl (G : GS K) [G.IsSplitSemiAV]
    (f : K →+* F) (x : ι → G.pt f) (hx : ∀ i, IsOfFinAddOrder (x i)) :
    x ∈ G.bddFamilies f ι := by
  obtain ⟨A,n,q,⟨e⟩⟩ := G.exists_iso_bloch
  have b : (fun i => e.hom.app f (x i)) ∈ (A.bloch q).bddFamilies f ι := by
    refine (A.poincare.mem_bddFamilies_bloch ..).mpr fun j => ⟨0, fun i => ?_⟩
    let u := (A.blochLog q f).comp (e.hom.app f)
    change |u (x i) j| ≤ 0
    obtain ⟨N,hN,h⟩ := (hx i).exists_nsmul_eq_zero
    have z : N • u (x i) = 0 := by rw [← map_nsmul,h,map_zero]
    simp [(smul_eq_zero.mp z).resolve_left hN.ne']
  have eq : x = (fun i => e.inv.app f (e.hom.app f (x i))) :=
    funext fun i => ((isoPt e f).symm_apply_apply _).symm
  exact eq.symm ▸ e.inv.app_mem_bddFamilies b

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

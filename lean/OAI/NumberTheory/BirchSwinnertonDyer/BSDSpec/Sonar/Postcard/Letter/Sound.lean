module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Str.Impl
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Quiet
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Letter

open Trace Trace.Schur Abelian BSD BSD.Common

section
open Polynomial

public theorem monic_eq_of_roots {P Q : ℂ[X]} (mp : P.Monic) (mq : Q.Monic)
    (h : P.roots = Q.roots) : P = Q := by
  calc
    P = _ := (IsAlgClosed.splits _).eq_prod_roots_of_monic mp
    _ = Q := by rw [h]; exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic mq).symm

variable {G : Type} [Group G] (U V : Rho G) (f a b : G)

public theorem constant_ne_zero : (U.ρ f).charpoly.coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]
  exact fun h => U.zero_notMem_roots f
    ((mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr h)

private theorem recurrence :
    let P := (U.ρ f).charpoly
    P.coeff 0 * U.char a =
     -(∑ j ∈ Finset.range P.natDegree, P.coeff (j+1) * U.char (f^(j+1)*a)) := by
  intro P
  have h := LinearMap.aeval_self_charpoly (U.ρ f)
  rw [aeval_eq_sum_range, Finset.sum_range_succ'] at h
  have t := congrArg (LinearMap.trace ℂ U) (congrArg (· * U.ρ a) h)
  simp only [add_mul, Finset.sum_mul, smul_mul_assoc, ← map_pow, ← map_mul, pow_zero, one_mul,
    zero_mul, map_add, map_sum, map_smul, smul_eq_mul, map_zero] at t
  exact eq_neg_of_add_eq_zero_right t

/-- Recover a missing trace, by Cayley–Hamilton in the geometric
Frobenius variable (`f`). -/
public theorem trace_eq_missing
    (same : U.roots f = V.roots f)
    (powers : ∀ j : ℕ, 0 < j → j ≤ U.dim → U.roots (f^j*a) = V.roots (f^j*b)) :
    U.char a = V.char b := by
  have char : (U.ρ f).charpoly = (V.ρ f).charpoly :=
    monic_eq_of_roots (LinearMap.charpoly_monic _) (LinearMap.charpoly_monic _) same
  apply mul_left_cancel₀ (constant_ne_zero U f)
  rw [recurrence]
  conv => rhs; rw [char, recurrence, ← char]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range, LinearMap.charpoly_natDegree] at hj
  rw [← U.sum_roots, powers (j+1) (Nat.succ_pos _) hj, V.sum_roots]

private theorem unipotent (h : ∀ j : ℕ, U.char (a^j) = U.char 1) :
    IsNilpotent (U.ρ a - 1) := by
  have e : U.roots a = U.roots 1 := eq_of_power_sums
    (fun i => by rw [U.sum_roots_pow, U.sum_roots_pow, one_pow, h])
  rw [U.roots_one] at e
  have fac : (U.ρ a).charpoly = (X - 1)^U.dim := by
    refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic _)).trans ?_
    unfold Rho.roots at e
    simp [e]
  have ch := LinearMap.aeval_self_charpoly (U.ρ a)
  rw [fac, map_pow, map_sub, aeval_X, map_one] at ch
  exact ⟨_, ch⟩

private theorem finite_unipotent {R : Type*} [Ring R] [Module ℂ R] (c : R)
    (nil : IsNilpotent (c - 1)) {n : ℕ} (pos : 0 < n) (hc : c^n = 1) : c = 1 := by
  obtain ⟨m,hm⟩ := nil
  suffices (c-1)^1 = 0 by simpa only [pow_one, sub_eq_zero] using this
  apply Nat.decreasingInduction' (P := fun i => (c-1)^i = 0) _
    (show 1 ≤ m+1 by omega) (by rw [pow_succ, hm, zero_mul])
  rintro (_|k) _ hk ih
  · omega
  rw [pow_succ', sub_mul, one_mul, sub_eq_zero] at ih
  have e (i : ℕ) : c^i * (c-1)^(k+1) = (c-1)^(k+1) := by
    induction i with
    | zero => simp
    | succ i d => rw [pow_succ, mul_assoc, ih, d]
  have eq : (∑ i ∈ Finset.range n, c^i) * (c-1)^(k+1) = 0 := by
    rw [pow_succ', ← mul_assoc, geom_sum_mul, hc, sub_self, zero_mul]
  simp only [Finset.sum_mul, e, Finset.sum_const, Finset.card_range] at eq
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at eq
  exact eq.resolve_left (by exact_mod_cast pos.ne')

end

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Any realization of H¹ at ℓ different from residue
characteristic. -/
public structure Pack (v : FPlace K) (A : Points K) where
  ℓ : Nat.Primes
  ne : ℓ ≠ v.p
  [alg : Algebra ℚ_[ℓ] ℂ]
  H : H1 A ℓ

variable {v : FPlace K} {A : Points K} (av : A.IsAV) (x y : Pack v A)

public abbrev Pack.U (x : Pack v A) : Rho (GalAbs v.Completion) :=
  letI := x.alg
  (Rho.of x.H.ρ).pull v.loc.toMonoidHom

private abbrev cχ (x : Pack v A) :
    GalAbs v.Completion →* ℂ :=
  letI := x.alg
  invMonoidHom.comp (cyclo v.Completion x.ℓ)

private abbrev B (v : FPlace K) (av : A.IsAV) : Unit → AV v.Completion :=
  fun _ => av.av.bc (algebraMap _ _)

private abbrev game (av : A.IsAV) (x : Pack v A) : Rho (GalAbs v.Completion) :=
  letI := x.alg
  letter x.ℓ (cχ x) (B v av ())

private def single : Recipe Unit where
  trace t := t () 1
  equivariant _ _ := rfl

private theorem mirror : x.U.Iso (game av x) := by
  let := x.alg
  refine ((x.H.iso_dual_tateRep av.av.toGS x.ℓ).pull v.loc.toMonoidHom).trans ?_
  rw [Rho.pull_dual]
  have bc : ((av.av.tateRep x.ℓ).pull v.loc.toMonoidHom).Iso ((B v av ()).tateRep x.ℓ) :=
    ⟨av.av.resVpC x.ℓ v.prolong⟩
  exact bc.dual.trans (polar x.ℓ (B v av ())).symm

private theorem scene :
    letI := x.alg
    Scene x.ℓ (B v av) single 1 (cχ x) (game av x) := by
  let := x.alg
  have cyc (g) : cyclo v.Completion x.ℓ g = cyclo K x.ℓ (v.loc g) :=
    (cyclo_restrict x.ℓ v.prolong _).symm
  refine ⟨?_, ?_, ?_, fun i => polar x.ℓ (B v av i), ?_, ?_⟩
  · have := v.charP_localRes
    rw [Ne, CharP.cast_eq_zero_iff _ v.p.val, Nat.prime_dvd_prime_iff_eq v.p.2 x.ℓ.2]
    exact fun h => x.ne (Subtype.ext h.symm)
  · intro g hg
    change (cyclo _ x.ℓ g)⁻¹ = 1
    rw [cyc, cyclo_inertia v x.ne.symm (show v.loc g ∈ v.inertia from ⟨g,hg,rfl⟩), inv_one]
  · change (cyclo _ x.ℓ _)⁻¹ = (qsize v.Completion : ℂ)
    rw [Schur.geo, map_inv, inv_inv, cyc, qsize, v.card_localRes]
    exact cyclo_frob v x.ne.symm
  · intro i
    have s : Soft x.ℓ ((B v av i).tateRep x.ℓ) := (B v av i).soft_tateRep x.ℓ
    exact s.dual.congr (polar x.ℓ (B v av i)).symm
  · exact ⟨.letter (), fun g => by simp [game, single]⟩

private abbrev calm (av : A.IsAV) (x : Pack v A) (J : Subgroup (GalAbs v.Completion)) : Prop :=
  letI := x.alg
  Quiet x.ℓ (B v av) (cχ x) J

private theorem strings
    (J : Subgroup (GalAbs v.Completion)) [J.Normal]
    (hc : IsClosed (J : Set (GalAbs v.Completion)))
    (hs : J ≤ localInertia v.Completion) (hi : J.relIndex (localInertia v.Completion) ≠ 0)
    {j : ℕ} (hj : 0 < j)
    (g : GalAbs v.Completion) (hg : g ∈ localInertia v.Completion) :
    let w := (Schur.geo v.Completion)^j * g
    ∃ t Λ, ∀ x : Pack v A, calm av x J →
      (fixed J x.U).roots w = Λ ∧
      Nonempty (Str.Letter (v.q^j) w t (game av x) Λ) := by
  rw [← v.card_localRes]
  have : Fact (1 < qsize v.Completion ^ j) :=
    ⟨one_lt_pow₀ (qsize_gt v.Completion) hj.ne'⟩
  intro w
  have hw : localDegreeMap v.Completion w = (ZHat.gen ^ j)⁻¹ := by
    unfold w Schur.geo
    rw [map_mul, localDegreeMap_eq_one_iff.mpr hg, mul_one, map_pow,
      map_inv, localDegreeMap_frob, inv_pow]
  obtain ⟨Λ, kw, km, ke⟩ := letter_inertia (B v av ()) hj J hc hs hi w hw
  obtain ⟨t,ht⟩ : ∃ t, Generator J t := exists_tame_generator J hs hc
  refine ⟨t, Λ, ?_⟩
  intro x q
  let := x.alg
  have s := scene av x
  obtain ⟨symm,fix⟩ := s.letter_roots j g hg J hs ()
  have e : (fixed J (game av x)).roots w = Λ := fix.trans (ke x.ℓ s.res)
  refine ⟨by rw [(fixed_iso J (mirror av x)).roots_eq, e], ?_⟩
  refine Str.mk_letter ?_ kw km ((q ()).1 t ht.1)
    (tame_relation J hs _ (q ()).2 j g hg t ht.1) symm
  rw [← e]
  exact ⟨inertiaSpace _ J, (fun x' hx => ((fixed J _).ρ w ⟨x',hx⟩).property),
    ht.inv (game av x) (s.soft ()) (q ()).2, rfl⟩

private theorem of_string {G : Type} [Group G] {U : Rho G} {w t : G} {q : ℕ}
    [hq : Fact (1 < q)] {Λ : Multiset ℂ} (l : Str.Letter q w t U Λ) :
    (U.roots w).filter (fun z => ‖z‖ < q) = Λ ∧
      ∀ z ∈ U.roots w, IsIntegral ℤ z ∧ ‖z‖ ≤ q := by
  have gt : (1 : ℝ) < q := by exact_mod_cast hq.out
  have high (z : ℂ) (hz : z ∈ U.roots w) (h : 1 < Str.wt q z) : ‖z‖ = q := by
    obtain ⟨-,n,f⟩ := l.good z hz
    have hz' := f (RingHom.id ℂ)
    rw [RingHom.id_apply] at hz'
    have e := (Str.wt_of_norm hz').symm.trans (l.two h hz)
    rw [hz', e]; norm_num
  have low (z : ℂ) (hz : z ∈ Λ) : ‖z‖ < q := by
    obtain ⟨-,n,hn,f⟩ := l.weight z hz
    have hz' := f (RingHom.id ℂ)
    rw [RingHom.id_apply] at hz'
    rw [hz']
    nth_rw 2 [← Real.rpow_one (q:ℝ)]
    apply Real.rpow_lt_rpow_of_exponent_lt gt
    have : (n:ℝ) ≤ 1 := by exact_mod_cast hn
    linarith
  constructor
  · ext z
    rw [Multiset.count_filter]
    split_ifs with h
    · rcases le_or_gt (Str.wt q z) 1 with k|k
      · exact l.low k
      · rw [Multiset.count_eq_zero.mpr (fun hz => h.ne (high z hz k)),
          Multiset.count_eq_zero.mpr (l.not_K k)]
    · exact (Multiset.count_eq_zero.mpr (fun hz => h (low z hz))).symm
  · intro z hz
    refine ⟨(l.good z hz).1, ?_⟩
    rcases le_or_gt (Str.wt q z) 1 with k|k
    · exact (low z (l.in_K k hz)).le
    · exact (high z hz k).le

public theorem rel_inter {G : Type} [Group G] (I S : Subgroup G)
    [S.Normal] [Finite (G ⧸ S)] : (S ⊓ I).relIndex I ≠ 0 :=
  Subgroup.relIndex_inf_ne_zero
    (ne_zero_of_dvd_ne_zero (show S.index ≠ 0 from
      (Nat.card_pos (α := G ⧸ S)).ne') (S.relIndex_dvd_index_of_normal I)) (by simp)

/-- A geometric Frobenius lift. -/
public abbrev phi (v : FPlace K) : GalAbs v.Completion := (localFrob _)⁻¹

include av

/-- Compatibility and weight bounds for the **full** spectrum. -/
public theorem full {j : ℕ} (hj : 0 < j)
    (g : GalAbs v.Completion) (hg : g ∈ localInertia v.Completion) :
    let w := phi v ^ j * g
    x.U.roots w = y.U.roots w ∧
      (∀ σ : ℂ →+* ℂ, (x.U.roots w).map σ = x.U.roots w) ∧
      (∀ z ∈ x.U.roots w, IsIntegral ℤ z ∧ ‖z‖ ≤ (v.q^j : ℕ)) := by
  let := x.alg
  let := y.alg
  obtain ⟨S,ho,_,h⟩ := (scene av x).quiet
  obtain ⟨S',ho',_,h'⟩ := (scene av y).quiet
  have op : IsOpen ((S ⊓ S' : Subgroup _) : Set (GalAbs v.Completion)) := ho.inter ho'
  have := (S ⊓ S').quotient_finite_of_isOpen op
  let I := localInertia v.Completion
  let J := (S ⊓ S') ⊓ I
  obtain ⟨t,Λ,a⟩ := strings av J
    (((S ⊓ S').isClosed_of_isOpen op).inter (isClosed_localInertia _))
    inf_le_right (rel_inter I (S ⊓ S')) hj g hg
  obtain ⟨-, ⟨l⟩⟩ := a x (h J (inf_le_inf_right I inf_le_left))
  obtain ⟨-, ⟨l'⟩⟩ := a y (h' J (inf_le_inf_right I inf_le_right))
  have : Fact (1 < v.q^j) := ⟨one_lt_pow₀ v.one_lt_q hj.ne'⟩
  intro w
  rw [(mirror av x).roots_eq, (mirror av y).roots_eq]
  exact ⟨l.unique l', l.rational, (of_string l).2⟩

/-- At a quiet subgroup (certified by traces), the low roots are
exactly the spectrum on invariants; also its wild part acts trivially. -/
public theorem slice
    (J : Subgroup (GalAbs v.Completion)) [J.Normal]
    (hc : IsClosed (J : Set (GalAbs v.Completion)))
    (hs : J ≤ localInertia v.Completion) (hi : J.relIndex (localInertia v.Completion) ≠ 0)
    (trace : ∀ g ∈ J, x.U.char g = x.U.char 1) :
    J ⊓ localWild v.Completion ≤ x.U.ρ.ker ∧
      ∀ j : ℕ, 0 < j → ∀ g ∈ localInertia v.Completion,
        let w := phi v ^ j * g
        (x.U.roots w).filter (fun z => ‖z‖ < (v.q^j : ℕ)) = (fixed J x.U).roots w := by
  let := x.alg
  obtain ⟨S,ho,_,h⟩ := (scene av x).quiet
  have := S.quotient_finite_of_isOpen ho
  have q0 := h _ le_rfl ()
  rw [(mirror av x).char_eq] at trace
  have nil (g) (hg : g ∈ J) : IsNilpotent ((game av x).ρ g - 1) :=
    unipotent _ g (fun n => trace _ (J.pow_mem hg _))
  have wild : J ⊓ localWild v.Completion ≤ (game av x).ρ.ker := by
    rintro g ⟨hj, hw⟩
    apply finite_unipotent _ (nil g hj) (Nat.card_pos (α := GalAbs v.Completion ⧸ S))
    rw [← map_pow]
    exact q0.2 ⟨⟨S.pow_index_mem g,
      (localInertia _).pow_mem (hs hj) _⟩, (localWild _).pow_mem hw _⟩
  refine ⟨by rw [(mirror av x).ker_eq]; exact wild, ?_⟩
  intro j hj g hg w
  obtain ⟨t,Λ,a⟩ := strings av J hc hs hi hj g hg
  obtain ⟨e, ⟨l⟩⟩ := a x (fun _ => ⟨nil, wild⟩)
  rw [(mirror av x).roots_eq]
  have : Fact (1 < v.q^j) := ⟨one_lt_pow₀ v.one_lt_q hj.ne'⟩
  exact (of_string l).1.trans e.symm

public theorem trace_indep (g : GalAbs v.Completion) (hg : g ∈ localInertia v.Completion) :
    x.U.char g = y.U.char g :=
  trace_eq_missing _ _ (phi v) _ _
    (by simpa using
        (full av x y Nat.zero_lt_one 1 (localInertia _).one_mem).1)
    (fun _ hj _ => (full av x y hj g hg).1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Letter

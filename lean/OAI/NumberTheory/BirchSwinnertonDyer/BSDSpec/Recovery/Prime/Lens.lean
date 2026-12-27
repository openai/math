module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TracePlusTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal

/-!
# The 2-adic lens

An integral representation realizing a Target's traces
at the nonexcluded primes; purity there too.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime

open BSD

public abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℤ_[2]

public abbrev Frame (T : Target) := Mat (2*T.g)

public abbrev fro (p : Nat.Primes) := (ratPlace p).arithFrob

public abbrev Good (M : ℕ) (p : Nat.Primes) := ¬ p.val ∣ M

/-- Application takes M a multiple of 2. -/
public structure Lens (M : ℕ) (T : Target) where
  rep : GalAbs ℚ →* Frame T
  cont : Continuous rep
  ram {p} : Good M p → (ratPlace p).inertia ≤ rep.ker
  tr {p} (hp : Good M p) (k : ℕ) :
    (rep (fro p ^ k)).trace = (T.t p k : ℤ_[2])
  spectrum {p} (hp : Good M p) :
    ∃ s : Multiset ℂ, (∀ z ∈ s, 1 < ‖z‖) ∧
      ∀ k : ℕ, (T.t p k : ℂ) = (s.map (· ^ k)).sum

open Common

private def two : Nat.Primes := ⟨2,Nat.prime_two⟩

variable (T : Target)

private abbrev av := T.av.av

private def basis : Module.Basis (Fin (2*T.g)) ℤ_[two] ((av T).Tp two) :=
  Module.finBasisOfFinrankEq _ _ ((av T).finrank_Tp two |>.trans (by rw [T.g_av]))

private def aware : GalAbs ℚ →* Frame T :=
  (LinearMap.toMatrixAlgEquiv (basis T)).toMonoidHom.comp ((av T).ρT two)

private lemma cont_mat {R V : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [AddCommGroup V] [TopologicalSpace V] [Module R V] [IsModuleTopology R V]
    {n : ℕ} (b : Module.Basis (Fin n) R V)
    (ρ : GalAbs ℚ →* Module.End R V)
    (h : Continuous (fun z : GalAbs ℚ × V => ρ z.1 z.2)) :
    Continuous ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun g => (LinearMap.toMatrixAlgEquiv b (ρ g)) i j)
  simp only [LinearMap.toMatrixAlgEquiv_apply]
  have he : Continuous (fun g => ρ g (b j)) :=
    h.comp (continuous_id.prodMk continuous_const)
  exact (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp he

private lemma continuous_aware : Continuous (aware T) := by
  have hc : Continuous (fun z : GalAbs ℚ × (av T).Tp two => (av T).ρT two z.1 z.2) :=
    ((av T).TpRep two).cont
  exact cont_mat (basis T) _ hc

private lemma goodAV {N : ℕ} (h : T.Bound N) {p : Nat.Primes} (hp : Good (2*N) p) :
    (av T).GoodAt (ratPlace p) := by
  rw [AV.goodAt_iff_degree,← T.degree_av, ← T.g_av]
  exact h.2 p p.2 (fun d => hp (dvd_mul_of_dvd_right d _))

private lemma odd {N : ℕ} {p : Nat.Primes} (hp : Good (2*N) p) :
    two ≠ (ratPlace p).p := by
  change two ≠ p
  rintro rfl
  exact hp (dvd_mul_right 2 N)

private lemma ram {N : ℕ} (h : T.Bound N) {p : Nat.Primes} (hp : Good (2*N) p) :
    (ratPlace p).inertia ≤ (aware T).ker := by
  intro g hg
  have e : (av T).ρT two g = 1 := (av T).unram_ρT _ (goodAV T h hp) two (odd hp) hg
  change LinearMap.toMatrixAlgEquiv (basis T) ((av T).ρT two g) = 1
  rw [e,map_one]

section
local instance : Algebra ℚ_[two] ℂ := padicComplex two

private abbrev spectrum (p : Nat.Primes) := ((av T).tateRep two).roots (fro p)

variable {N : ℕ} (h : T.Bound N) {p : Nat.Primes} (hp : Good (2*N) p)

include h hp

private lemma powers (k : ℕ) :
    ((spectrum T p).map (· ^ k)).sum = (T.t p k : ℂ) := by
  rw [spectrum,fro,(av T).roots_tateRep two (ratPlace p) (goodAV T h hp) (odd hp),T.t_eq]
  have e : (ratPlace p).q = p.val := by rfl
  simp only [e, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left]
  rfl

private lemma large (z : ℂ) (hz : z ∈ spectrum T p) : 1 < ‖z‖ := by
  have e := ((av T).pureAt_tateRep two (ratPlace p) (goodAV T h hp) (odd hp)).norm z hz (RingHom.id ℂ)
  rw [RingHom.id_apply] at e
  rw [e]
  exact Real.one_lt_rpow (by exact_mod_cast (ratPlace p).one_lt_q) (by norm_num)

private lemma tr (k : ℕ) :
    ((aware T) (fro p ^ k)).trace = (T.t p k : ℤ_[2]) := by
  have u := powers T h hp k
  rw [spectrum,Trace.Rho.sum_roots_pow] at u
  let x := (av T).ρT two (fro p ^ k)
  change LinearMap.trace ℂ _ ((x.baseChange ℚ_[two]).baseChange ℂ) = _ at u
  rw [LinearMap.trace_baseChange,LinearMap.trace_baseChange,LinearMap.trace_eq_matrix_trace _ (basis T)] at u
  change ((LinearMap.toMatrix (basis T) (basis T)) x).trace = (T.t p k : ℤ_[two])
  apply FaithfulSMul.algebraMap_injective ℤ_[two] ℚ_[two]
  apply (algebraMap ℚ_[two] ℂ).injective
  rw [u,map_intCast,map_intCast]
end

public lemma lens {N : ℕ} (h : T.Bound N) : Nonempty (Lens (2*N) T) :=
  ⟨⟨aware T,continuous_aware T,ram T h,tr T h,
    fun hp => ⟨_,large T h hp,fun k => (powers T h hp k).symm⟩⟩⟩

public lemma lenses (U : Target) :
    ∃ M : ℕ, 0 < M ∧ Nonempty (Lens M T) ∧ Nonempty (Lens M U) := by
  obtain ⟨m,hm,h⟩ := T.bound
  obtain ⟨n,hn,h'⟩ := U.bound
  have e := Nat.mul_pos hm hn
  exact ⟨2*(m*n),Nat.mul_pos (by decide) e,
    lens T ⟨e, fun p hp hp' => h p hp (fun d => hp' (dvd_mul_of_dvd_left d n))⟩,
    lens U ⟨e, fun p hp hp' => h' p hp (fun d => hp' (dvd_mul_of_dvd_right d m))⟩⟩

variable {T} {U : Target}

/-- Newton's identities to get equality of Euler polynomials outside M;
then Faltings criterion (even just eventual first traces suffice for it). -/
public lemma close_iso {M : ℕ} (hM : 0 < M)
    (h : ∀ p, Good M p → ∀ k, T.t p k = U.t p k) : T.A.Isogenous U.A := by
  have e (p) (hp : Good M p) := T.P_eq_of_t_eq U p (fun k _ _ => h p hp k)
  apply T.isogenous_of_powers
  filter_upwards [Filter.eventually_gt_atTop M] with p hp hp'
  rw [show T.P p = U.P p from e ⟨p,hp'⟩ (fun d => hp.not_ge (Nat.le_of_dvd hM d))]

private def lively : Submodule ℂ (Multiplicative ℕ → ℂ) :=
  Submodule.span ℂ ((fun f : Multiplicative ℕ →* ℂ => (f : Multiplicative ℕ → ℂ)) '' {1}ᶜ)

private lemma lively_const {z : ℂ} (h : (fun _ => z) ∈ lively) : z = 0 := by
  by_contra hz
  apply (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).notMem_span 1
  change (fun _ => 1) ∈ lively
  simpa only [Pi.smul_def,smul_eq_mul,inv_mul_cancel₀ hz] using lively.smul_mem z⁻¹ h

private lemma lively_powers (k : ℕ) {m : ℕ} (hm : 0 < m) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, 1 < ‖z‖) :
    (fun i => (s.map (· ^ (k+m*i.toAdd))).sum) ∈ lively := by
  induction s using Multiset.induction_on with
  | empty => simp; exact lively.zero_mem
  | @cons z s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
    have : powersHom ℂ (z^m) ≠ 1 := by
      intro e
      have hz : z^m = 1 := by simpa using DFunLike.congr_fun e (Multiplicative.ofAdd 1)
      exact (one_lt_pow₀ hs.1 hm.ne').ne' (by rw [← norm_pow,hz,norm_one])
    simp only [Multiset.map_cons,Multiset.sum_cons]
    refine lively.add_mem ?_ (ih hs.2)
    simp only [pow_add,pow_mul]
    exact lively.smul_mem (z^k)
      (Submodule.subset_span ⟨powersHom ℂ (z^m),this,rfl⟩)

/-- The difference of power traces can't be periodic without vanishing. -/
public lemma quiet {M : ℕ} (l : Lens M T) (u : Lens M U) {p} (hp : Good M p)
    {m : ℕ} (hm : 0 < m)
    (h : ∀ k, T.t p (m+k) - U.t p (m+k) = T.t p k - U.t p k)
    (k : ℕ) :
    T.t p k = U.t p k := by
  apply Int.cast_injective (α := ℂ)
  rw [← sub_eq_zero]
  have per (n) : T.t p (k+m*n) - U.t p (k+m*n) = T.t p k - U.t p k := by
    induction n with
    | zero => simp
    | succ n ih => rw [show k+m*(n+1) = m+(k+m*n) by ring,h,ih]
  obtain ⟨s,hs,ts⟩ := l.spectrum hp
  obtain ⟨t,ht,ut⟩ := u.spectrum hp
  have hc := lively.sub_mem (lively_powers k hm s hs) (lively_powers k hm t ht)
  simp only [← ts,← ut, Pi.sub_def, ← Int.cast_sub,per] at hc
  rw [← Int.cast_sub]
  exact lively_const hc

public lemma iso_t (h : T.A.Isogenous U.A) : T.t = U.t := T.t_congr U h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime
